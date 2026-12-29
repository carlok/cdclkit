# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
"""Turning things that are not CNF into CNF.

Almost nothing anyone wants to solve is naturally a conjunction of clauses.
This module is the bridge: boolean circuits via Tseitin, "at most k of these",
weighted sums, parity.  The choice of encoding matters more than almost any
solver tuning, so each one here documents its size and, crucially, its
*propagation strength*.

Propagation strength, precisely
-------------------------------
An encoding of a constraint ``C`` is **arc consistent under unit propagation**
(often "generalised arc consistent", GAC) when, for every partial assignment
to the constrained variables, unit propagation on the encoding fixes every
literal that ``C`` itself would fix.  Example: with ``x1+...+x5 <= 2`` and
``x1=x2=1`` already set, a GAC encoding propagates ``x3=x4=x5=0`` immediately.
A non-GAC encoding may need the solver to *search* and hit a conflict first.
That difference is worth orders of magnitude on constraint-heavy instances.

Summary of what is here
-----------------------

======================  ==========  ================  =========================
encoding                aux vars    clauses           propagation
======================  ==========  ================  =========================
pairwise AMO            0           n(n-1)/2          GAC
binary (bimander) AMO   log n       n log n           GAC on inputs, aux vars
commander AMO           ~n/2        ~3.5 n            GAC
sequential AMK (Sinz)   n*k         ~2nk              GAC
totalizer AMK           ~n log n    O(n^2) (O(nk) cut) GAC, and incremental
BDD PB                  |BDD|       4*|BDD|           GAC
XOR chain               n-2         4(n-2)            GAC on the chain
======================  ==========  ================  =========================

"Incremental" for the totalizer means the bound can be *tightened* later by
adding one unit clause, without re-encoding anything -- which is what makes it
the right structure for MaxSAT-style optimisation loops.  :func:`optimise` in
this module uses exactly that.
"""

from __future__ import annotations

from itertools import product
from operator import is_
from types import MethodType
from typing import Iterable, Sequence

from dratify.cnf import CNF
from dratify.lits import mk_lit, neg
from .solver import LAST_TAKEN, Lit, Solver

__all__ = [
    "Encoder",
    "SolverSink",
    "at_most_one",
    "at_least_one",
    "exactly_one",
    "at_most_k",
    "at_least_k",
    "exactly_k",
    "Totalizer",
    "Optimiser",
    "optimise",
]


class SolverSink:
    """Adapts a :class:`~cdclkit.solver.Solver` to the encoder's sink protocol."""

    __slots__ = ("solver",)

    def __init__(self, solver) -> None:
        self.solver = solver

    def new_var(self, name: str | None = None) -> int:
        return self.solver.new_var()

    def add(self, lits) -> bool:
        return self.solver.add_clause(lits)

    @property
    def nvars(self) -> int:
        return self.solver.nvars


def _as_sink(target):
    if hasattr(target, "add_clause"):
        return SolverSink(target)
    return target


def _taken_in(target) -> dict:
    """The record that a formula or a solver keeps of the variables encoders took in it.

    It is kept there because `at_most_k(f, ...)` builds a new Encoder every time. The
    entry of variable ``v`` is under ``~v``, since a CNF has room for it only among its
    names, and those start at 0 and are the caller's. It is the set of the variables that
    the encoder which took ``v`` has handed to a caller. A copy of the formula has the
    same set, and so does a solver that loads it. What is handed out later is then handed
    out there too, and two sets for one number mean two variables, which cannot be in one
    solver (see :meth:`Solver.add_cnf`). In a formula one more entry, `LAST_TAKEN`, has the
    key of the newest of them.
    """
    if isinstance(target, CNF):
        return target._names
    return getattr(target, "__dict__", {}).setdefault("_taken", {})  # or for this encoder only


class _Given(set[int]):
    """The variables that one encoder has handed out, as `_taken_in` keeps them.

    A deep copy of a formula or of a solver is about the same variables, so it has the same
    set. A pickle has a plain one, for a reader that has dratify and no cdclkit. So what is
    read back counts as another build, and so does each deep copy of that.
    """

    __slots__ = ()

    def __deepcopy__(self, memo):
        return self

    def __reduce__(self):
        return set, (list(self),)


class _Mine:
    """The `_Given` of an encoder, as the encoder itself keeps it.

    A copy of the encoder goes on with a formula of its own, and what it takes there is its
    own too. So it gets a new one, also when a subclass says how it is copied.
    """

    __slots__ = ("given",)

    def __init__(self) -> None:
        self.given = _Given()

    def __reduce__(self):
        return _Mine, ()


def _literal(x) -> int:
    """A literal from what is not a plain int: a BoolVar of the model."""
    if isinstance(x, bool):
        raise TypeError(f"expected a literal, got {x}, which is the int {int(x)} and so "
                        f"would be a literal of variable 0")
    return getattr(x, "lit", x)


def _unchanged(lits, own: list[int]) -> bool:
    """Whether a subclass's `add` passes on what it got.  A BoolVar has no `==` for that."""
    return type(lits) is list and len(lits) == len(own) and all(map(is_, lits, own))


# --------------------------------------------------------------------------
# the encoder
# --------------------------------------------------------------------------


class Encoder:
    """Builds CNF into a sink (a :class:`CNF` or a :class:`Solver`).

    All gate constructors return a *literal* standing for the gate output and
    assert the full equivalence (both implication directions).  Polarity-aware
    Tseitin -- emitting only the direction that the surrounding formula needs --
    halves the clause count, and :meth:`tseitin` does apply it when you tell it
    the polarity; the individual ``*_gate`` helpers stay complete because they
    are also used to *define* variables the caller may reference either way.

    A constraint may name variables the sink has not seen, as ``from_dimacs``
    makes easy: anything that needs an auxiliary variable first grows the sink to
    cover its own inputs. It cannot know about inputs of a *later* constraint, and
    raises ``ValueError`` when one names a variable that was taken. That is a safety
    net with holes. A clause added straight to the formula is not checked, nor is an
    assumption. The variable behind a literal that a gate returned is the caller's,
    however the caller came by its number. A formula read back from a file does not say
    what was taken in it. A program that numbers its own variables should declare them
    before the first constraint.

    A literal can also be a ``BoolVar`` of :mod:`cdclkit.model`.

    A subclass can override :meth:`add`, which every clause of every encoding goes
    through, and :meth:`new_lit`, which every variable it takes comes from, but for the
    one that is always true. A gate is defined once and then used again, so what ``add``
    puts on a clause has to stay the same for as long as the encoder is used: two guards
    need two encoders. If ``add`` keeps clauses for later, they go to ``self.sink.add``
    and not through ``add`` again.

    For whoever adds an encoding here: a public method passes its literals through
    ``_inputs``, before anything else, and what it returns through ``_give``. In
    between, ``_aux`` takes a variable and ``_add`` emits a clause, or ``_adder`` many.
    """

    #: Cap on direct XOR expansion, which emits 2^(k-1) clauses.  16 inputs is
    #: 32768 clauses -- large but survivable, and the point of the direct form
    #: is to cross-check the chain on small arities, not to replace it.
    MAX_DIRECT_XOR_ARITY = 16

    #: Cap on expanded truth-table assertion, which enumerates 2^v rows over the
    #: v variables an expression mentions.  12 is 4096 rows per conjunct.
    MAX_EXPAND_ARITY = 12

    def __init__(self, target=None) -> None:
        self.sink = _as_sink(target if target is not None else CNF())
        self._taken = _taken_in(self.formula)
        self._mine = _Mine()  # those that this encoder took and handed out
        #: the clause that an encoding is adding, and its literals once `_inputs` needs them
        self._own: tuple[list[int], set[int]] | None = None
        self._true: int | None = None
        self._cache: dict[tuple, int] = {}
        self.n_clauses_emitted = 0
        self.n_aux = 0

    # -- plumbing -----------------------------------------------------------

    @property
    def formula(self):
        return self.sink.solver if isinstance(self.sink, SolverSink) else self.sink

    def new_var(self, name: str | None = None) -> int:
        self.n_aux += 1
        try:
            return self.sink.new_var(name)
        except TypeError:
            return self.sink.new_var()

    def new_lit(self, name: str | None = None) -> int:
        return mk_lit(self.new_var(name))

    def _aux(self, name: str | None = None) -> int:
        """A literal over a new variable of the encoding's own.

        Only the constant has a name. It does not come from `new_lit`, because that of a
        subclass can be without the parameter.
        """
        lit = self.new_lit() if name is None else mk_lit(self.new_var(name))
        taken, key = self._taken, ~(lit >> 1)
        if key in taken:
            # The formula was cut back by hand, and this is another variable than before. So
            # its record is a new one, and comes after the others: see `Solver._merge_taken`.
            del taken[key]
            self._mine = _Mine()
        taken[key] = self._mine.given
        taken[LAST_TAKEN] = key
        return lit

    def _give(self, lit: int | None) -> int | None:
        """Hand a literal to the caller, who may name its variable from now on."""
        if lit is not None and ~(lit >> 1) in self._taken:
            self._taken[~(lit >> 1)].add(lit >> 1)
        return lit

    def _inputs(self, lits: Iterable[Lit]) -> list[int]:
        """The caller's literals, whose variables are the caller's from now on.

        Even when the constraint then has nothing to say about them, so this comes
        first. The sink grows to cover them, because its next variable is whatever
        it has not seen, which may be one of these: the binary encoding of two
        undeclared inputs read `x1 -> ~x1`. One that is already taken is refused,
        and so is a signed literal, before `neg` makes -2 of -1.

        A subclass whose `add` was shown a clause may name what is in it, or the
        opposite. But a clause with both is about a gate that took the number of a
        guard, which nobody declared.
        """
        lits = [l if type(l) is int else _literal(l) for l in lits]
        taken, n, own, here = self._taken, self.sink.nvars, None, None
        for l in lits:
            if l < 0:
                raise ValueError(
                    f"internal literals are non-negative; got {l} "
                    "(use from_dimacs for signed input)")
            v = l >> 1
            if ~v in taken and v not in taken[~v]:
                if own is None:
                    clause, own = self._own or ((), set())
                    if not own:
                        own.update(clause)
                if l not in own:
                    if here is None:
                        here = set(lits)
                    if neg(l) not in own or neg(l) in here:
                        raise ValueError(
                            f"variable {v} (DIMACS {v + 1}) was taken by an earlier constraint for "
                            f"its own use. Create your variables with new_var() before the first "
                            f"constraint, and use the numbers it returns. A clause that is about "
                            f"this one on purpose, as when it blocks a whole model, can go "
                            f"straight to the formula. To undo a constraint, go back to a copy() "
                            f"made before it.")
            while n <= v:
                self.sink.new_var()
                n += 1
        return lits

    def _output(self, out: Lit | None) -> int | None:
        return None if out is None else self._inputs((out,))[0]

    #: The operators of a tree, with the number of operands of those that have one.
    _OPERANDS = {"and": None, "or": None, "not": 1, "imp": 2, "iff": 2, "xor": 2, "ite": 3}

    def _expression(self, expr):
        """The same for the leaves of a tree, which has to make sense first."""
        leaves, stack = [], [expr]
        while stack:
            e = stack.pop()
            if isinstance(e, tuple):
                op = e[0] if len(e) else None
                if op not in self._OPERANDS:
                    raise ValueError(f"unknown operator {op!r}")
                if self._OPERANDS[op] not in (None, len(e) - 1):
                    raise ValueError(
                        f"{op!r} takes {self._OPERANDS[op]} operands; got {len(e) - 1}")
                stack.extend(e[1:])
            elif not isinstance(e, bool):
                leaves.append(e)
        self._inputs(leaves)
        return expr

    def add(self, lits: Iterable[Lit]) -> None:
        """Add a clause.  The encodings add theirs here too, for a subclass to see."""
        if self._own is None or not _unchanged(lits, self._own[0]):
            lits = self._inputs(lits)
        self.n_clauses_emitted += 1
        self.sink.add(lits)

    def _add(self, lits: list[int]) -> None:
        """Add one clause of an encoding, which may name the variables it took."""
        self._adder()(lits)

    def _adder(self):
        """What adds a clause of an encoding.  A loop asks once, and nobody keeps the answer.

        For a subclass can have another `add` than the one above, and so can this encoder
        alone, from any time on. That one then gets every clause, through `_shown`.
        """
        return self._straight if self.add == MethodType(_ADD, self) else self._shown

    def _straight(self, lits: list[int]) -> None:
        self.n_clauses_emitted += 1
        self.sink.add(lits)

    def _shown(self, lits: list[int]) -> None:
        was, self._own = self._own, (lits, set())
        try:
            self.add(lits[:])  # which may append to it
        finally:
            self._own = was

    def add_all(self, clauses: Iterable[Iterable[Lit]]) -> None:
        for c in clauses:
            self.add(c)

    @property
    def true_lit(self) -> int:
        """A literal that is forced true, created on first use."""
        return self._give(self._constant(True))

    @property
    def false_lit(self) -> int:
        return neg(self.true_lit)

    def _constant(self, value: bool) -> int:
        if self._true is None:
            self._true = self._aux("__true")
            self._add([self._true])
        return self._true if value else neg(self._true)

    # -- gates --------------------------------------------------------------

    def and_gate(self, lits: Iterable[Lit], out: Lit | None = None) -> int:
        """``out <-> AND(lits)``.  Returns ``out``."""
        return self._give(self._and(self._inputs(lits), self._output(out)))

    def _and(self, lits: Sequence[int], out: int | None = None) -> int:
        lits = self._simplify_and(lits)
        if out is None:
            if lits is None:
                return self._constant(False)
            if not lits:
                return self._constant(True)
            if len(lits) == 1:
                return lits[0]
            key = ("and", tuple(sorted(lits)))
            if key in self._cache:
                return self._cache[key]
            out = self._cache[key] = self._aux()
        elif lits is None:
            self._add([neg(out)])
            return out
        add = self._adder()
        for l in lits:  # out -> l
            add([neg(out), l])
        add([out] + [neg(l) for l in lits])  # AND(lits) -> out
        return out

    def or_gate(self, lits: Iterable[Lit], out: Lit | None = None) -> int:
        """``out <-> OR(lits)``."""
        lits, out = self._inputs(lits), self._output(out)
        inner = self._and([neg(l) for l in lits], None if out is None else neg(out))
        return self._give(neg(inner))

    def xor_gate(self, a: Lit, b: Lit, out: Lit | None = None) -> int:
        """``out <-> a XOR b``."""
        return self._give(self._xor(*self._inputs((a, b)), self._output(out)))

    def _xor(self, a: int, b: int, out: int | None = None) -> int:
        key = ("xor", min(a, b), max(a, b))
        if out is None and key in self._cache:
            return self._cache[key]
        if out is None:
            out = self._aux()
            self._cache[key] = out
        add = self._adder()
        add([neg(out), a, b])
        add([neg(out), neg(a), neg(b)])
        add([out, neg(a), b])
        add([out, a, neg(b)])
        return out

    def xor_chain(self, lits: Iterable[Lit], value: bool = True) -> None:
        """Assert ``XOR(lits) == value`` with a chain of 3-variable XOR gates.

        A direct CNF encoding of a k-way XOR needs 2^(k-1) clauses; the chain
        needs 4(k-2) clauses and k-2 auxiliary variables, and unit propagation
        on the chain is as strong as on the direct form as long as literals are
        fixed from the ends inwards.
        """
        lits = self._inputs(lits)
        if not lits:
            if value:
                self._add([])  # empty XOR is false; asserting true is a contradiction
            return
        if len(lits) == 1:
            self._add([lits[0] if value else neg(lits[0])])
            return
        acc = lits[0]
        for l in lits[1:-1]:
            acc = self._xor(acc, l)
        a, b = acc, lits[-1]
        if value:
            self._add([a, b])
            self._add([neg(a), neg(b)])
        else:
            self._add([a, neg(b)])
            self._add([neg(a), b])

    def ite(self, c: Lit, t: Lit, e: Lit, out: Lit | None = None) -> int:
        """``out <-> (c ? t : e)``, the primitive every BDD encoding needs."""
        return self._give(self._ite(*self._inputs((c, t, e)), self._output(out)))

    def _ite(self, c: int, t: int, e: int, out: int | None = None) -> int:
        if t == e:
            if out is None:
                return t
            self._add([neg(out), t])
            self._add([out, neg(t)])
            return out
        key = ("ite", c, t, e)
        if out is None and key in self._cache:
            return self._cache[key]
        if out is None:
            out = self._aux()
            self._cache[key] = out
        add = self._adder()
        add([neg(out), neg(c), t])
        add([neg(out), c, e])
        add([out, neg(c), neg(t)])
        add([out, c, neg(e)])
        # redundant but propagation-strengthening: t & e -> out, ~t & ~e -> ~out
        add([neg(t), neg(e), out])
        add([t, e, neg(out)])
        return out

    def implies(self, a: Lit, b: Lit) -> None:
        a, b = self._inputs((a, b))
        self._add([neg(a), b])

    def equiv(self, a: Lit, b: Lit) -> None:
        a, b = self._inputs((a, b))
        self._add([neg(a), b])
        self._add([a, neg(b)])

    def _simplify_and(self, lits: Sequence[int]) -> list[int] | None:
        """Deduplicate; return None when the conjunction is trivially false."""
        seen: set[int] = set()
        out: list[int] = []
        for l in lits:
            if l == self._true:
                continue
            if self._true is not None and l == neg(self._true):
                return None
            if l in seen:
                continue
            if neg(l) in seen:
                return None
            seen.add(l)
            out.append(l)
        return out

    # -- expression trees ---------------------------------------------------

    def tseitin(self, expr, polarity: int = 0) -> int:
        """Encode a nested expression tree, returning its output literal.

        The tree is built from plain tuples::

            ("and", e1, e2, ...)   ("or", ...)   ("xor", e1, e2)
            ("not", e)             ("ite", c, t, e)      ("imp", a, b)
            ("iff", a, b)          <int literal>      True      False

        ``polarity`` is +1 when the expression only ever needs to be *forced
        true* (so only the ``inputs -> out`` direction is required), -1 for the
        mirror case, 0 for both.  Using the polarity halves the clauses on
        large monotone circuits; it is safe exactly because a variable that
        occurs with one polarity can always be set to the value its definition
        prescribes.
        """
        return self._give(self._tseitin(self._expression(expr), polarity))

    def _tseitin(self, expr, polarity: int) -> int:
        # before the int test, because True is the int 1 and 1 is a literal
        if isinstance(expr, bool):
            return self._constant(expr)
        if isinstance(expr, int):
            return expr
        if not isinstance(expr, tuple):
            return _literal(expr)
        op = expr[0]
        if op == "not":
            return neg(self._tseitin(expr[1], -polarity))
        if op == "and":
            kids = [self._tseitin(e, polarity) for e in expr[1:]]
            return self._and_pol(kids, polarity)
        if op == "or":
            kids = [self._tseitin(e, polarity) for e in expr[1:]]
            return neg(self._and_pol([neg(k) for k in kids], -polarity))
        if op == "imp":
            a = self._tseitin(expr[1], -polarity)
            b = self._tseitin(expr[2], polarity)
            return neg(self._and_pol([a, neg(b)], -polarity))
        if op == "iff":
            a = self._tseitin(expr[1], 0)
            b = self._tseitin(expr[2], 0)
            return neg(self._xor(a, b))
        if op == "xor":
            a = self._tseitin(expr[1], 0)
            b = self._tseitin(expr[2], 0)
            return self._xor(a, b)
        # "ite": `_expression` has refused anything else
        c = self._tseitin(expr[1], 0)
        t = self._tseitin(expr[2], polarity)
        e = self._tseitin(expr[3], polarity)
        return self._ite(c, t, e)

    def _and_pol(self, lits: Sequence[int], polarity: int) -> int:
        lits = self._simplify_and(lits)
        if lits is None:
            return self._constant(False)
        if not lits:
            return self._constant(True)
        if len(lits) == 1:
            return lits[0]
        if polarity == 0:
            return self._and(lits)
        out = self._aux()
        if polarity > 0:  # out -> AND(lits)
            add = self._adder()
            for l in lits:
                add([neg(out), l])
        else:  # AND(lits) -> out
            self._add([out] + [neg(l) for l in lits])
        return out

    def assert_expr(self, expr) -> None:
        """Force an expression tree to be true, with polarity optimisation."""
        self._assert_expr(self._expression(expr))

    def _assert_expr(self, expr) -> None:
        if isinstance(expr, tuple) and expr[0] == "and":
            for e in expr[1:]:
                self._assert_expr(e)
            return
        if isinstance(expr, tuple) and expr[0] == "or":
            self._add([self._tseitin(e, +1) for e in expr[1:]])
            return
        self._add([self._tseitin(expr, +1)])

    # ------------------------------------------------------------ at-most-one

    def amo_pairwise(self, lits: Iterable[Lit]) -> None:
        """n(n-1)/2 clauses, no auxiliary variables.  Best for n <= 6."""
        self._pairwise(self._inputs(lits))

    def _pairwise(self, lits: Sequence[int]) -> None:
        n, add = len(lits), self._adder()
        for i in range(n):
            li = neg(lits[i])
            for j in range(i + 1, n):
                add([li, neg(lits[j])])

    def amo_binary(self, lits: Iterable[Lit]) -> None:
        """Bimander/binary encoding: ceil(log2 n) aux vars, n*log n clauses.

        Each input is assigned a distinct bit pattern and forced to agree with
        it; two inputs cannot both be true because their patterns differ in
        some bit.  Fixing one input true fixes every code bit, and every other
        input then has a clause with a false code literal, so propagation is as
        strong as pairwise on the inputs themselves.  What you pay for the size
        reduction is structural: log2(n) auxiliary variables enter the decision
        heuristic, and the encoding is silent until some input is set true.
        """
        lits = self._inputs(lits)
        n = len(lits)
        if n <= 1:
            return
        bits = max(1, (n - 1).bit_length())
        code, add = [self._aux() for _ in range(bits)], self._adder()
        for i, x in enumerate(lits):
            nx = neg(x)
            for b in range(bits):
                add([nx, code[b] if (i >> b) & 1 else neg(code[b])])

    def amo_commander(self, lits: Iterable[Lit], group: int = 3) -> None:
        """Klieber-Kwon commander encoding: linear size *and* arc consistent.

        Split the inputs into groups.  Each group gets a commander variable
        equivalent to the disjunction of the group, the group itself gets a
        pairwise at-most-one, and the commanders are recursively constrained by
        the same encoding.  Roughly 3.5n clauses and n/2 variables, with unit
        propagation as strong as pairwise.
        """
        self._commander(self._inputs(lits), group)

    def _commander(self, lits: Sequence[int], group: int) -> None:
        if len(lits) <= group:
            self._pairwise(lits)
            return
        commanders: list[int] = []
        add = self._adder()
        for i in range(0, len(lits), group):
            g = lits[i : i + group]
            if len(g) == 1:
                commanders.append(g[0])
                continue
            c = self._aux()
            self._pairwise(g)
            for x in g:  # x -> c
                add([neg(x), c])
            add([neg(c)] + list(g))  # c -> OR(g)
            commanders.append(c)
        self._commander(commanders, group)

    def at_most_one(self, lits: Iterable[Lit], method: str = "auto") -> None:
        lits = self._inputs(lits)
        if method == "auto":
            method = "pairwise" if len(lits) <= 6 else "commander"
        if method == "pairwise":
            self.amo_pairwise(lits)
        elif method == "binary":
            self.amo_binary(lits)
        elif method == "commander":
            self.amo_commander(lits)
        elif method == "sequential":
            self.amk_sequential(lits, 1)
        elif method == "totalizer":
            self.amk_totalizer(lits, 1)
        else:
            raise ValueError(f"unknown at-most-one method {method!r}")

    def at_least_one(self, lits: Iterable[Lit]) -> None:
        self._add(self._inputs(lits))

    def exactly_one(self, lits: Iterable[Lit], method: str = "auto") -> None:
        lits = self._inputs(lits)
        self.at_least_one(lits)
        self.at_most_one(lits, method)

    # -------------------------------------------------------------- at-most-k

    def amk_sequential(self, lits: Iterable[Lit], k: int) -> None:
        """Sinz's sequential counter: n*k aux vars, ~2nk clauses, arc consistent.

        ``s[i][j]`` means "at least j of the first i inputs are true".  The
        clauses are just the recurrence
        ``s[i][j] <- s[i-1][j] or (x_i and s[i-1][j-1])`` in implication form,
        plus the blocking clause ``~x_i or ~s[i-1][k]``.
        """
        lits = self._inputs(lits)
        n = len(lits)
        if k >= n:
            return
        if k < 0:
            self._add([])
            return
        if k == 0:
            for x in lits:
                self._add([neg(x)])
            return
        s = [[self._aux() for _ in range(k)] for _ in range(n - 1)]
        add = self._adder()
        add([neg(lits[0]), s[0][0]])
        for j in range(1, k):
            add([neg(s[0][j])])
        for i in range(1, n - 1):
            add([neg(lits[i]), s[i][0]])
            add([neg(s[i - 1][0]), s[i][0]])
            for j in range(1, k):
                add([neg(lits[i]), neg(s[i - 1][j - 1]), s[i][j]])
                add([neg(s[i - 1][j]), s[i][j]])
            add([neg(lits[i]), neg(s[i - 1][k - 1])])
        add([neg(lits[n - 1]), neg(s[n - 2][k - 1])])

    def amk_totalizer(self, lits: Sequence[Lit], k: int) -> "Totalizer":
        """Build a totalizer and assert ``sum <= k``.  Returns the totalizer."""
        t = Totalizer(self, lits, max_count=k + 1)
        t.assert_at_most(k)
        return t

    def at_most_k(self, lits: Iterable[Lit], k: int, method: str = "auto") -> None:
        lits = self._inputs(lits)
        n = len(lits)
        if k < 0:  # before `k >= n`, which would call -1 of nothing vacuous
            self.add([])
            return
        if k >= n:
            return
        if k == 0:
            for x in lits:
                self._add([neg(x)])
            return
        if k == 1 and method in ("auto", "commander", "pairwise", "binary"):
            self.at_most_one(lits, "auto" if method == "auto" else method)
            return
        if method == "auto":
            method = "sequential" if k * n <= 20000 else "totalizer"
        if method == "sequential":
            self.amk_sequential(lits, k)
        elif method == "totalizer":
            self.amk_totalizer(lits, k)
        else:
            raise ValueError(f"unknown at-most-k method {method!r}")

    def at_least_k(self, lits: Iterable[Lit], k: int, method: str = "auto") -> None:
        """``sum(lits) >= k``  <=>  ``sum(~lits) <= n - k``."""
        lits = self._inputs(lits)
        n = len(lits)
        if k <= 0:
            return
        if k > n:
            self.add([])
            return
        if k == 1:
            self.at_least_one(lits)
            return
        self.at_most_k([neg(l) for l in lits], n - k, method)

    def exactly_k(self, lits: Iterable[Lit], k: int, method: str = "auto") -> None:
        lits = self._inputs(lits)
        self.at_most_k(lits, k, method)
        self.at_least_k(lits, k, method)

    # ------------------------------------------------------- pseudo-boolean

    def pb_leq(self, weights: Sequence[int], lits: Sequence[Lit], bound: int) -> int:
        """Encode ``sum(w_i * l_i) <= bound`` as a BDD; returns the root literal.

        The BDD is the reduced decision diagram of the constraint under the
        input order given, built top-down with memoisation on
        ``(index, remaining_slack)``.  Each node becomes one ITE gate, so the
        encoding is GAC and its size is the BDD's size -- which for a single PB
        constraint is O(n * bound) nodes in the worst case and usually far
        smaller after reduction.

        Negative weights are handled by the standard transformation
        ``w * l = w - w * ~l``, which is applied automatically.
        """
        return self._give(self._pb_leq(weights, self._inputs(lits), bound))

    def _pb_leq(self, weights: Sequence[int], lits: Sequence[int], bound: int) -> int:
        if len(weights) != len(lits):
            raise ValueError("weights and literals must have equal length")
        ws: list[int] = []
        ls: list[int] = []
        b = bound
        for w, l in zip(weights, lits):
            if w == 0:
                continue
            if w < 0:
                b -= w  # sum += -w * ~l  after moving the constant across
                ws.append(-w)
                ls.append(neg(l))
            else:
                ws.append(w)
                ls.append(l)
        order = sorted(range(len(ws)), key=lambda i: -ws[i])
        ws = [ws[i] for i in order]
        ls = [ls[i] for i in order]
        suffix = [0] * (len(ws) + 1)
        for i in range(len(ws) - 1, -1, -1):
            suffix[i] = suffix[i + 1] + ws[i]
        memo: dict[tuple[int, int], int] = {}

        def build(i: int, slack: int) -> int:
            if slack < 0:
                return self._constant(False)
            if slack >= suffix[i]:
                return self._constant(True)
            key = (i, slack)
            hit = memo.get(key)
            if hit is not None:
                return hit
            hi = build(i + 1, slack - ws[i])
            lo = build(i + 1, slack)
            out = self._ite(ls[i], hi, lo)
            memo[key] = out
            return out

        root = build(0, b)
        return root

    def pb_geq(self, weights: Sequence[int], lits: Sequence[Lit], bound: int) -> int:
        """``sum(w_i l_i) >= bound``, by negating every literal."""
        lits = [neg(l) for l in self._inputs(lits)]
        return self.pb_leq(weights, lits, sum(weights) - bound)

    def assert_pb_leq(self, weights, lits, bound: int) -> None:
        self._add([self._pb_leq(weights, self._inputs(lits), bound)])

    def assert_pb_geq(self, weights, lits, bound: int) -> None:
        lits = [neg(l) for l in self._inputs(lits)]
        self.assert_pb_leq(weights, lits, sum(weights) - bound)

    def assert_pb_eq(self, weights, lits, value: int) -> None:
        lits = self._inputs(lits)
        self.assert_pb_leq(weights, lits, value)
        self.assert_pb_geq(weights, lits, value)


#: For `_adder`, which looks whether there is another in its place.
_ADD = Encoder.add


# --------------------------------------------------------------------------
# totalizer
# --------------------------------------------------------------------------


class Totalizer:
    """Bailleux-Boufkhad totalizer: a unary counter tree over input literals.

    ``out[i]`` (0-based) is true iff **at least i+1** inputs are true.  The
    encoding is arc consistent, and both bounds are enforced by unit clauses on
    the outputs:

    * ``sum <= k``  --  assert ``~out[k]``
    * ``sum >= k``  --  assert ``out[k-1]``

    Because the bound is a *unit clause on an existing variable*, it can be
    tightened at any later point without touching the encoding -- add another
    unit, or pass it as an assumption to keep it retractable.  That is the
    property optimisation loops are built on, and it is why the totalizer is
    the workhorse of modern MaxSAT solvers.

    ``max_count`` truncates the counter: outputs above the cut are never
    created, since a bound of k never needs to distinguish k+2 from k+3.  The
    truncated version is still arc consistent for the bound it was built for,
    and it cannot express anything beyond: ``sum <= k`` for k >= max_count and
    ``sum >= k`` for k > max_count raise ``ValueError``, unless the inputs alone
    decide them.
    """

    def __init__(self, enc: Encoder, lits: Iterable[Lit], max_count: int | None = None):
        self.enc = enc
        self.inputs = enc._inputs(lits)
        self.max_count = len(self.inputs) if max_count is None else min(
            max_count, len(self.inputs)
        )
        self._outputs = self._build(self.inputs)

    @property
    def outputs(self) -> list[int]:
        for l in self._outputs:
            self.enc._give(l)
        return self._outputs

    def _build(self, lits: Sequence[int]) -> list[int]:
        if len(lits) <= 1:
            return list(lits)
        mid = len(lits) // 2
        a = self._build(lits[:mid])
        b = self._build(lits[mid:])
        return self._merge(a, b)

    def _merge(self, a: list[int], b: list[int]) -> list[int]:
        enc = self.enc
        m, n = len(a), len(b)
        size = min(m + n, self.max_count)
        out = [enc._aux() for _ in range(size)]
        add = enc._adder()
        # "at least" direction: alpha from a and beta from b imply alpha+beta
        for alpha in range(m + 1):
            for beta in range(n + 1):
                sigma = alpha + beta
                if sigma < 1 or sigma > size:
                    continue
                clause = [out[sigma - 1]]
                if alpha > 0:
                    clause.append(neg(a[alpha - 1]))
                if beta > 0:
                    clause.append(neg(b[beta - 1]))
                add(clause)
        # "at most" direction: not alpha and not beta imply not alpha+beta+1
        for alpha in range(m + 1):
            for beta in range(n + 1):
                sigma = alpha + beta
                if sigma >= size:
                    continue
                clause = [neg(out[sigma])]
                if alpha < m:
                    clause.append(a[alpha])
                if beta < n:
                    clause.append(b[beta])
                add(clause)
        return out

    # -- bounds -------------------------------------------------------------

    def at_most_lit(self, k: int) -> int | None:
        """Literal asserting ``sum <= k``; None when the bound is vacuous."""
        return self.enc._give(self._at_most(k))

    def at_least_lit(self, k: int) -> int | None:
        return self.enc._give(self._at_least(k))

    def _at_most(self, k: int) -> int | None:
        if k >= len(self.inputs):
            return None
        if k < 0:
            return self.enc._constant(False)
        self._require_output(k)
        return neg(self._outputs[k])

    def _at_least(self, k: int) -> int | None:
        if k <= 0:
            return None
        if k > len(self.inputs):
            return self.enc._constant(False)
        self._require_output(k - 1)
        return self._outputs[k - 1]

    def _require_output(self, i: int) -> None:
        # Missing here means this counter stopped short, and says nothing about
        # the bound. Reading it as "vacuous" dropped a constraint, and as
        # "impossible" made a feasible problem unsatisfiable, with a valid proof.
        if i >= len(self._outputs):
            raise ValueError(
                f"this counter was truncated with max_count={self.max_count}, so "
                f"it cannot count to {i + 1} of its {len(self.inputs)} inputs")

    def assert_at_most(self, k: int) -> None:
        l = self._at_most(k)
        if l is not None:
            self.enc._add([l])

    def assert_at_least(self, k: int) -> None:
        l = self._at_least(k)
        if l is not None:
            self.enc._add([l])


# --------------------------------------------------------------------------
# free functions over a fresh CNF (convenience)
# --------------------------------------------------------------------------


def _wrap(target):
    return target if isinstance(target, Encoder) else Encoder(target)


def at_most_one(target, lits, method="auto"):
    _wrap(target).at_most_one(lits, method)


def at_least_one(target, lits):
    _wrap(target).at_least_one(lits)


def exactly_one(target, lits, method="auto"):
    _wrap(target).exactly_one(lits, method)


def at_most_k(target, lits, k, method="auto"):
    _wrap(target).at_most_k(lits, k, method)


def at_least_k(target, lits, k, method="auto"):
    _wrap(target).at_least_k(lits, k, method)


def exactly_k(target, lits, k, method="auto"):
    _wrap(target).exactly_k(lits, k, method)


# --------------------------------------------------------------------------
# optimisation on top of the totalizer
# --------------------------------------------------------------------------


class Optimiser:
    """Incremental optimisation over a fixed set of soft literals.

    Owns the totalizer, so the bound can be tightened repeatedly without
    re-encoding anything and without the solver losing a single learnt clause.
    That matters: the free function :func:`optimise` builds a totalizer per
    call, so calling it twice on the same solver would encode the counter
    twice.  Use this class when you want to optimise more than once, resume
    after a budget, or drive the search yourself.

    Usage::

        opt = Optimiser(solver, soft_lits)
        best = opt.run()                 # linear SAT-UNSAT search
        ...
        best = opt.run(target=best[0] - 5)   # resume with a stronger demand

    With ``minimise=False`` the search minimises the number of *false* soft
    literals. ``target``, :meth:`solve_with_bound` and :attr:`best` count those,
    while :meth:`run` returns, and ``on_improve`` receives, the number of true ones.
    """

    def __init__(self, solver, soft_lits: Sequence[Lit], minimise: bool = True) -> None:
        assert isinstance(solver, Solver)
        self.solver = solver
        self.minimise = minimise
        self.enc = Encoder(solver)
        self.soft = self.enc._inputs(soft_lits)
        # counting "true among soft" for minimisation, "false among soft" for
        # maximisation, which is the same counter over negated literals
        self.counted = self.soft if minimise else [neg(l) for l in self.soft]
        self.totalizer = Totalizer(self.enc, self.counted) if self.counted else None
        self.best: tuple[int, list[bool]] | None = None
        self.iterations = 0

    # -- one step -----------------------------------------------------------

    def count(self, model: Sequence[bool]) -> int:
        return sum(1 for l in self.counted if model[l >> 1] != bool(l & 1))

    def solve_with_bound(self, bound: int | None, permanent: bool = False):
        """Solve demanding ``count <= bound``.  Returns a model or None."""
        assumptions: list[int] = []
        if bound is not None and bound < 0 and self.totalizer is None:
            return None  # nothing to count, so a count of 0, which is not <= -1
        if bound is not None and self.totalizer is not None:
            lit = self.totalizer._at_most(bound)
            if lit is not None:
                if permanent:
                    self.solver.add_clause([lit])
                else:
                    assumptions = [lit]
        if not self.solver.solve(assumptions):
            return None
        return list(self.solver.model)

    # -- the loop -----------------------------------------------------------

    def run(self, target: int | None = None, max_iterations: int = 0, on_improve=None):
        """Linear SAT-UNSAT search from the current best.

        Every iteration produces a real model, so stopping early still leaves
        :attr:`best` holding the best solution found -- the property that
        matters when there is a time budget. It only ever improves, whatever a
        later call asks for. `max_iterations` applies to this call, so a loop
        can resume with the same budget each time; :attr:`iterations` is the
        total so far.
        """
        bound = target
        if bound is None and self.best is not None:
            bound = self.best[0] - 1
        done = 0
        while True:
            model = self.solve_with_bound(bound)
            if model is None:
                break
            self.iterations += 1
            done += 1
            n = self.count(model)
            if self.best is None or n < self.best[0]:
                self.best = (n, model)
                if on_improve is not None:
                    on_improve(*self.result())
            if n == 0:
                break
            if max_iterations and done >= max_iterations:
                break
            bound = n - 1
        return self.result()

    def result(self):
        if self.best is None:
            return None
        n, model = self.best
        return (n if self.minimise else len(self.soft) - n, model)


def optimise(

    solver,
    soft_lits: Sequence[Lit],
    minimise: bool = True,
    assumption_based: bool = True,
    on_improve=None,
) -> tuple[int, list[bool]] | None:
    """Minimise (or maximise) the number of true literals among ``soft_lits``.

    Linear search from the top (SAT-UNSAT direction): solve, count, then demand
    strictly better, repeat until UNSAT.  Every intermediate result is a real
    model, so the search can be stopped at any point and still return the best
    solution found -- the property that matters when there is a time budget.

    With ``assumption_based`` the bound is imposed as an *assumption* rather
    than a permanent clause, so the totalizer never has to be rebuilt and the
    solver keeps every clause it learned across iterations.

    Returns ``(best_count, best_model)`` or None when the instance is UNSAT.
    ``on_improve`` is called with the same pair each time a better one is found.

    This builds a fresh totalizer, so calling it twice on the same solver
    encodes the counter twice.  Use :class:`Optimiser` when you need more than
    one optimisation run against one solver.
    """
    opt = Optimiser(solver, soft_lits, minimise=minimise)
    if not assumption_based and opt.totalizer is not None:
        # permanent-bound variant: each bound becomes a unit clause
        bound = None
        while True:
            model = opt.solve_with_bound(bound, permanent=True)
            if model is None:
                break
            n = opt.count(model)
            opt.best = (n, model)
            if on_improve is not None:
                on_improve(*opt.result())
            if n == 0:
                break
            bound = n - 1
        return opt.result()
    return opt.run(on_improve=on_improve)
