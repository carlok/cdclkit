# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
"""A small modelling layer: boolean variables with operators, finite-domain
integers, and the global constraints that make combinatorial problems readable.

The point is to write the *problem*, not the CNF::

    m = Model()
    x = m.int_var(range(1, 10), "x")
    y = m.int_var(range(1, 10), "y")
    m.add(x != y)
    m.all_different([x, y])
    sol = m.solve()
    print(sol[x], sol[y])

Integers are **one-hot** (direct) encoded: one boolean per value, exactly one
true.  The alternatives and why they lost here:

* *order encoding* (``x >= v`` booleans) propagates inequalities better and is
  the right choice for scheduling, but makes equality and all-different clumsy;
* *binary encoding* (log bits) is compact but propagates almost nothing --
  fixing one bit rules out half the domain and unit propagation notices very
  little;
* *one-hot* makes equality, membership and all-different into direct
  cardinality constraints with arc-consistent encodings, which is what the
  puzzle-shaped problems in ``examples/`` need.

Order-encoding channelling is provided by :meth:`Model.int_var(order=True)` for
the cases where inequality reasoning dominates: it adds the ``x >= v`` ladder
alongside the one-hot booleans and links them, giving both kinds of
propagation at the cost of n extra variables.
"""

from __future__ import annotations

from typing import Iterable, Sequence

from dratify.cnf import CNF
from .encodings import Encoder
from dratify.lits import mk_lit, neg
from .solver import Config, Solver

__all__ = ["Model", "BoolVar", "IntVar", "Solution"]


def _no_truth_value(self):
    raise TypeError(
        f"{self!r} has no truth value until the model is solved. `a and b`, `not a`, "
        f"`x == y == z` and `a in [b]` are evaluated by Python and never reach the "
        f"model: write `a & b`, `a | b`, `~a` and `(x == y) & (y == z)`.")


def _not_a_number(self, other):
    raise TypeError(
        f"{self!r} is a constraint, not a number: to count constraints use "
        f"Model.at_most_k, exactly_k or sum_leq, and for implication `a >> b`. "
        f"A clause of a CNF or a Solver takes literals: give it `x.lit`.")


class _Constraint:
    """The operators of everything that can be true or false in a model.

    `& | ^ >> ~ == !=` and `iff` build expression trees. Whatever Python would
    answer by itself is refused, because that answer never reaches the model:
    `a and b` is plain `b`, and `add(a == b)` was `add(False)` while `==` was
    Python's identity test. `a == 1` is refused too, as it could mean the literal
    1 or the value True. On the left of an operator only a Python bool is taken:
    `a == 1 & b` is `a == (1 & b)`.
    """

    __slots__ = ()

    __bool__ = _no_truth_value
    __lt__ = __le__ = __gt__ = __ge__ = _not_a_number
    __add__ = __radd__ = __mul__ = __rmul__ = _not_a_number

    def __invert__(self):
        return _tree("not", self)

    def _with(self, op: str, other) -> _Tree:
        """`self op other`, where `other` can be a raw literal, but not 1.

        `neg(l)` is `l ^ 1`, a literal's variable is `l >> 1` and its sign `l & 1`. On
        a constraint each of them would quietly take 1 for the literal "not variable 0".
        """
        if type(other) is int and other == 1:
            raise TypeError(
                f"{self!r} is a constraint, and neg(), `^ 1`, `>> 1`, `& 1` and `| 1` are "
                f"for literals: write `~a` to negate it, and `a.lit` for the literal of a "
                f"BoolVar. The literal 1 itself, \"not\" the first variable of a model, is "
                f"BoolVar(model, 1) here.")
        return _tree(op, self, other)

    def __and__(self, other):
        return self._with("and", other)

    def __rand__(self, other):
        return _tree("and", other, self) if isinstance(other, bool) else NotImplemented

    def __or__(self, other):
        return self._with("or", other)

    def __ror__(self, other):
        return _tree("or", other, self) if isinstance(other, bool) else NotImplemented

    def __xor__(self, other):
        return self._with("xor", other)

    def __rxor__(self, other):
        return _tree("xor", other, self) if isinstance(other, bool) else NotImplemented

    def __rshift__(self, other):  # implication: a >> b
        return self._with("imp", other)

    def __rrshift__(self, other):
        return _tree("imp", other, self) if isinstance(other, bool) else NotImplemented

    def iff(self, other):
        return _tree("iff", self, other)

    def _comparable(self, other):
        if isinstance(other, (_Constraint, bool)):
            return other
        raise TypeError(f"cannot compare {self!r} with {other!r}: use a BoolVar, "
                        f"another constraint, True or False")

    def __eq__(self, other):  # type: ignore[override]
        return _tree("iff", self, self._comparable(other))

    def __ne__(self, other):  # type: ignore[override]
        return _tree("xor", self, self._comparable(other))


class _Tree(_Constraint, tuple):
    """An expression as the encoder takes it: `(operator, operand, ...)`.

    A plain tuple is always truthy, so `p and q` was `q` for any tree `p`. It also
    adds, repeats and compares as a sequence.
    """

    __slots__ = ()

    __hash__ = tuple.__hash__

    def __bool__(self):
        # `a == a`: how a set or a dict finds `x == 3` again, a new BoolVar each time
        if self[0] == "iff" and type(self[1]) is type(self[2]) is int and self[1] == self[2]:
            return True
        return _no_truth_value(self)


def _tree(op: str, *operands) -> _Tree:
    return _Tree((op, *[x.lit if isinstance(x, BoolVar) else x for x in operands]))


class BoolVar(_Constraint):
    """A boolean of the model: a variable, its negation, or `x == 3` on an IntVar.

    `lit` is its literal. An Encoder, `optimise` and an assumption take the BoolVar
    itself, but a clause added straight to a CNF or a Solver needs the literal.
    """

    __slots__ = ("lit", "model", "name")

    def __init__(self, model: "Model", lit: int, name: str = "") -> None:
        self.model = model
        self.lit = lit
        self.name = name

    def __invert__(self):
        return BoolVar(self.model, neg(self.lit), f"~{self.name}")

    def _comparable(self, other):
        if isinstance(other, BoolVar) and other.model is not self.model:
            raise TypeError(f"{self!r} and {other!r} belong to two models")
        return super()._comparable(other)

    def __hash__(self):
        # Its literal's, so that a lookup among literals gets as far as `==`, which
        # refuses, and does not quietly find nothing.
        return hash(self.lit)

    def __repr__(self) -> str:
        return f"BoolVar({self.name or self.lit})"


class IntVar:
    """A finite-domain integer, one-hot encoded over ``domain``.

    The domain is a set, whatever iterable it came in: it is sorted, because the
    order ladder is only an order when it ascends, and repeats are dropped, because
    a value needs exactly one literal for `is_` to find.

    `x == 3`, `x != 3`, `x.is_(3)`, `x.ge(3)` and `x.le(3)` are BoolVars. Against
    another IntVar, `==` and `!=` build an expression tree.
    """

    __slots__ = ("model", "domain", "lits", "name", "ge_lits")

    __bool__ = _no_truth_value

    def __init__(self, model: "Model", domain: Sequence[int], name: str = "") -> None:
        self.model = model
        self.domain = sorted(set(domain))
        self.name = name
        self.lits = [model.new_lit(f"{name}={v}") for v in self.domain]
        self.ge_lits: list[int] | None = None
        model.enc.exactly_one(self.lits)

    def _value_lit(self, value: int) -> int:
        try:
            return self.lits[self.domain.index(value)]
        except ValueError:
            return self.model.enc.false_lit

    def is_(self, value: int) -> BoolVar:
        """``self == value``, which is false for a value out of the domain."""
        return BoolVar(self.model, self._value_lit(value), f"{self.name}=={value}")

    def __eq__(self, other):  # type: ignore[override]
        if isinstance(other, IntVar):
            return _tree("and", *[
                ("iff", self._value_lit(v), other._value_lit(v))
                for v in set(self.domain) | set(other.domain)
            ])
        return self.is_(other)

    def __ne__(self, other):  # type: ignore[override]
        if isinstance(other, IntVar):
            return _tree("and", *[
                ("not", ("and", self._value_lit(v), other._value_lit(v)))
                for v in set(self.domain) & set(other.domain)
            ])
        return ~(self == other)

    def in_(self, values: Iterable[int]) -> _Tree:
        vals = set(values)
        for v in vals:
            if isinstance(v, (IntVar, _Constraint)):
                raise TypeError(f"{v!r} is not a value. For one of several variables "
                                f"write (x == y) | (x == z).")
        return _tree("or", *[l for v, l in zip(self.domain, self.lits) if v in vals])

    # -- order encoding ----------------------------------------------------

    def build_order(self) -> list[int]:
        """Add the ``x >= v`` ladder and channel it to the one-hot booleans."""
        if self.ge_lits is not None:
            return self.ge_lits
        enc = self.model.enc
        ge = [self.model.new_lit(f"{self.name}>={v}") for v in self.domain]
        for i in range(len(ge) - 1):
            enc.add([neg(ge[i + 1]), ge[i]])  # x >= v+1  ->  x >= v
        enc.add([ge[0]])  # always >= min(domain)
        for i, l in enumerate(self.lits):
            enc.add([neg(l), ge[i]])
            if i + 1 < len(ge):
                enc.add([neg(l), neg(ge[i + 1])])
            # channel back: (x >= v) and not (x >= v+1)  ->  x = v
            body = [neg(ge[i]), l]
            if i + 1 < len(ge):
                body.append(ge[i + 1])
            enc.add(body)
        self.ge_lits = ge
        return ge

    def _ge_lit(self, value: int) -> int:
        ge = self.build_order()
        for i, v in enumerate(self.domain):
            if v >= value:
                return ge[i]
        return self.model.enc.false_lit

    def ge(self, value: int) -> BoolVar:
        """``self >= value``."""
        return BoolVar(self.model, self._ge_lit(value), f"{self.name}>={value}")

    def le(self, value: int) -> BoolVar:
        """``self <= value``."""
        lit = (neg(self._ge_lit(value + 1)) if value + 1 <= max(self.domain)
               else self.model.enc.true_lit)
        return BoolVar(self.model, lit, f"{self.name}<={value}")

    def __repr__(self) -> str:
        return f"IntVar({self.name}, {self.domain[0]}..{self.domain[-1]})"

    def __hash__(self):
        return id(self)


class Solution:
    """Read values back out of a model."""

    __slots__ = ("bits",)

    def __init__(self, bits: Sequence[bool]) -> None:
        self.bits = list(bits)

    def _lit(self, l: int) -> bool:
        if l < 0:
            raise ValueError(
                f"internal literals are non-negative; got {l} "
                "(use from_dimacs for signed input)")
        if l >> 1 >= len(self.bits):
            raise KeyError(f"this solution has no variable {l >> 1}: was it made later?")
        return self.bits[l >> 1] != bool(l & 1)

    def __getitem__(self, var):
        if isinstance(var, BoolVar):
            return self._lit(var.lit)
        if isinstance(var, IntVar):
            for v, l in zip(var.domain, var.lits):
                if self._lit(l):
                    return v
            raise KeyError(f"{var} has no value in this solution")
        if isinstance(var, int):
            return self._lit(var)
        raise TypeError(type(var))

    def value(self, var):
        return self[var]


class Model:
    """A problem being built.  Owns the CNF, the encoder and the solver."""

    def __init__(self, config: Config | None = None,
                 encoding_method: str | None = None) -> None:
        self.cnf = CNF()
        self.enc = Encoder(self.cnf)
        self.config = config
        self.solver: Solver | None = None
        #: what `self.solver` was built from: variables, clauses, proof sink
        self._built: tuple = (0, 0, None)
        self._names: dict[int, str] = {}
        #: Overrides the `method` argument of every cardinality constraint.
        #: Set by :func:`differential_solve` to build the same problem twice
        #: with different encodings; None leaves each call's own choice alone.
        self.encoding_method = encoding_method

    #: methods each constraint kind accepts, mirroring cdclkit/encodings.py
    AMO_METHODS = ("pairwise", "binary", "commander", "sequential")
    AMK_METHODS = ("sequential", "totalizer")

    def _method(self, method: str, valid: tuple[str, ...]) -> str:
        """Apply the model-wide override, but only where it means something.

        `pairwise` is an at-most-one encoding and `totalizer` an at-most-k one,
        so a single global override cannot apply to both. Constraints the
        override does not fit keep the caller's choice rather than raising --
        a differential run then varies the constraints the method applies to
        and leaves the rest identical, which is still a valid comparison.
        """
        if self.encoding_method and self.encoding_method in valid:
            return self.encoding_method
        return method

    # -- variables ----------------------------------------------------------

    def new_lit(self, name: str = "") -> int:
        v = self.cnf.new_var(name or None)
        return mk_lit(v)

    def bool_var(self, name: str = "") -> BoolVar:
        return BoolVar(self, self.new_lit(name), name)

    def bool_vars(self, n: int, prefix: str = "b") -> list[BoolVar]:
        return [self.bool_var(f"{prefix}{i}") for i in range(n)]

    def int_var(self, domain: Iterable[int], name: str = "", order: bool = False) -> IntVar:
        iv = IntVar(self, list(domain), name)
        if order:
            iv.build_order()
        return iv

    def int_vars(self, n: int, domain: Iterable[int], prefix: str = "n") -> list[IntVar]:
        dom = list(domain)
        return [self.int_var(dom, f"{prefix}{i}") for i in range(n)]

    # -- constraints --------------------------------------------------------

    def add(self, expr) -> None:
        """Assert an expression (a tree, a literal, or a BoolVar)."""
        self.enc.assert_expr(expr)

    def add_clause(self, lits: Iterable) -> None:
        """Assert that one of ``lits`` holds, each of them anything `add` takes."""
        trees = [self.enc._expression(l) for l in lits]
        self.enc._add([self.enc._tseitin(t, 0) for t in trees])

    def all_different(self, variables: Iterable[IntVar]) -> None:
        """Pairwise-distinct, encoded value by value.

        For each value, at most one variable takes it -- which is exactly an
        at-most-one constraint over the one-hot literals for that value, and so
        inherits the arc consistency of the chosen at-most-one encoding.  This
        is strictly stronger propagation than pairwise ``x != y`` clauses and
        uses fewer clauses once the domain is larger than a handful.
        """
        xs = list(variables)
        values = sorted({v for x in xs for v in x.domain})
        for val in values:
            lits = [x._value_lit(val) for x in xs if val in x.domain]
            if len(lits) > 1:
                self.enc.at_most_one(lits)

    def all_different_permutation(self, variables: Iterable[IntVar]) -> None:
        """All-different where #variables == #values: adds the exactly-one
        constraint in the other direction too, a redundant constraint that
        cuts search dramatically on Latin-square-shaped problems."""
        xs = list(variables)
        self.all_different(xs)
        values = sorted({v for x in xs for v in x.domain})
        if len(values) == len(xs):
            for val in values:
                self.enc.at_least_one(
                    [x._value_lit(val) for x in xs if val in x.domain])

    def at_most_one(self, items, method: str = "auto") -> None:
        self.enc.at_most_one([_lit_of(i) for i in items],
                             self._method(method, self.AMO_METHODS))

    def exactly_one(self, items, method: str = "auto") -> None:
        self.enc.exactly_one([_lit_of(i) for i in items],
                             self._method(method, self.AMO_METHODS))

    def at_most_k(self, items, k: int, method: str = "auto") -> None:
        self.enc.at_most_k([_lit_of(i) for i in items], k,
                        self._method(method, self.AMK_METHODS))

    def at_least_k(self, items, k: int, method: str = "auto") -> None:
        self.enc.at_least_k([_lit_of(i) for i in items], k,
                        self._method(method, self.AMK_METHODS))

    def exactly_k(self, items, k: int, method: str = "auto") -> None:
        self.enc.exactly_k([_lit_of(i) for i in items], k,
                        self._method(method, self.AMK_METHODS))

    def sum_leq(self, weights: Sequence[int], items, bound: int) -> None:
        self.enc.assert_pb_leq(weights, [_lit_of(i) for i in items], bound)

    def sum_geq(self, weights: Sequence[int], items, bound: int) -> None:
        self.enc.assert_pb_geq(weights, [_lit_of(i) for i in items], bound)

    def parity(self, items, odd: bool = True) -> None:
        self.enc.xor_chain([_lit_of(i) for i in items], value=odd)

    # -- solving ------------------------------------------------------------

    def _new_solver(self, proof=None) -> Solver:
        s = Solver(self.cnf.nvars, proof=proof, config=self.config)
        s.add_cnf(self.cnf)
        return s

    def build_solver(self, proof=None) -> Solver:
        s = self._new_solver(proof)
        self.solver = s
        self._built = (self.cnf.nvars, self.cnf.nclauses, proof)
        return s

    def _is_current(self, proof) -> bool:
        """Does the stored solver hold exactly this CNF, logging where asked?

        Counting variables alone missed every constraint that adds none: a unit
        on an existing literal, `add(x == 3)`, any pairwise encoding. The answer
        then came from the old problem. A sink the solver was not built with is
        just as stale, because nothing would ever be written to it. Passing no
        proof on a later call asks for nothing, so a solver already logging can
        stay.
        """
        if self.solver is None or self.solver.broken:
            return False
        nvars, nclauses, built_with = self._built
        if (nvars, nclauses) != (self.cnf.nvars, self.cnf.nclauses):
            return False
        return proof is None or proof is built_with

    def solve(self, proof=None, assumptions: Sequence[int | BoolVar] = ()) -> Solution | None:
        # A rebuild drops the learnt clauses, which is the cost of not having
        # to prove that every path adding a clause also reached this solver.
        s = self.solver if self._is_current(proof) else self.build_solver(proof)
        return Solution(s.model) if s.solve([_lit_of(a) for a in assumptions]) else None

    def solutions(self, project: Sequence[IntVar | BoolVar] | None = None, limit: int = 0):
        """Iterate over distinct solutions, optionally projected onto variables.

        Without `project`, distinct means over every variable, the encodings'
        auxiliaries included, so one assignment to your variables can come back
        several times. Project onto them to get each once.

        Enumeration adds a blocking clause per solution, so it runs on a solver
        of its own. Those clauses belong to the enumeration, not to the problem,
        and on `self.solver` they made a later `solve()` answer for what was left
        over: None for a model with no clauses at all.
        """
        s = self._new_solver()
        proj = None
        if project is not None:
            proj = []
            for v in project:
                if isinstance(v, IntVar):
                    proj.extend(l >> 1 for l in v.lits)
                else:
                    proj.append(v.lit >> 1)
        for bits in s.enumerate_models(projection=proj, limit=limit):
            yield Solution(bits)

    def stats(self) -> dict:
        return self.cnf.stats()


def _lit_of(x) -> int:
    if isinstance(x, BoolVar):
        return x.lit
    # before the int test, because True is the int 1 and 1 is the literal "not
    # variable 0"
    if isinstance(x, bool):
        raise TypeError(f"expected a literal or BoolVar, got {x}: a constant does "
                        f"not belong in a cardinality constraint")
    if isinstance(x, int):
        return x
    raise TypeError(f"expected a literal or BoolVar, got {type(x)}")


# --------------------------------------------------------------------------
# differential encoding
# --------------------------------------------------------------------------


class EncodingDisagreement(AssertionError):
    """Two encodings of the same problem reached different verdicts.

    One of them is wrong, and neither the solver nor its proof can tell you
    which: a DRAT refutation certifies *the CNF it was given*, not that the CNF
    says what you meant. That translation is the last unchecked step in every
    verification pipeline, this one included, and it is the step nobody
    verifies -- the formally verified solvers and checkers all take CNF as
    their input and start from there.
    """


def differential_solve(build, methods=("pairwise", "commander"),
                       config: Config | None = None, verify: bool = True):
    """Build the same problem under two encodings; require the same verdict.

    `build(model)` constructs the problem. It is called once per method, on a
    fresh :class:`Model` whose `encoding_method` is set, so the *constraints*
    are identical and only their translation to clauses differs.

    This is the two-checker discipline applied one level up. The solver already
    has two independent implementations that must agree, and every UNSAT answer
    already carries a proof replayed by a checker sharing no code with it. None
    of that touches the encoder. Encoding a cardinality constraint two ways and
    requiring the same answer is the cheapest available check on the one
    remaining unverified translation.

    It only varies what `encoding_method` reaches: `at_most_one`, `exactly_one` and
    the `*_k` constraints. A model built only from `all_different`, `sum_leq`,
    `sum_geq` or `parity` compiles to the same CNF twice, so agreement there says
    nothing.

    Returns the :class:`Solution` (or None for unsatisfiable) from the first
    method. Raises :class:`EncodingDisagreement` when the methods disagree.

        >>> def build(m):
        ...     xs = m.bool_vars(5)
        ...     m.at_most_k(xs, 2)
        ...     m.add_clause([_lit_of(x) for x in xs])
        >>> differential_solve(build, methods=("sequential", "totalizer"))
        ...                                      # doctest: +ELLIPSIS
        <...Solution...>
    """
    verdicts, first = [], None
    for method in methods:
        m = Model(config=config, encoding_method=method)
        build(m)
        sol = m.solve()
        # A satisfying assignment must satisfy the formula that produced it.
        # Checking here means a disagreement is attributed to the encoding
        # rather than to the solver, which is the whole point of the exercise.
        if verify and sol is not None and not m.cnf.is_satisfied_by(sol.bits):
            raise EncodingDisagreement(
                f"the {method!r} encoding produced a model that does not "
                f"satisfy its own CNF -- that is a solver bug, not an "
                f"encoding one"
            )
        verdicts.append((method, sol is not None))
        if first is None:
            first = sol

    answers = {sat for _, sat in verdicts}
    if len(answers) > 1:
        detail = ", ".join(f"{m}={'SAT' if v else 'UNSAT'}" for m, v in verdicts)
        raise EncodingDisagreement(
            f"encodings disagree on the same problem: {detail}. One of these "
            f"translations is wrong. A proof would not have caught this: it "
            f"certifies the clauses, not that the clauses mean the constraint."
        )
    return first
