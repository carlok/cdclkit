# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
"""Encodings, verified exhaustively against their specifications.

The test criterion for an encoding of constraint ``C`` over inputs ``x`` is:

    for every assignment to x:  the encoding is satisfiable under that
    assignment  <=>  C holds under that assignment

which is checked by solving the encoding with the input assignment supplied as
*assumptions*.  That is stronger than checking a few models: it verifies the
encoding neither forbids a legal assignment nor permits an illegal one, over
the whole input space.
"""

from __future__ import annotations

import contextlib
import copy
import itertools
import pickle
import random
import sys
import unittest
from unittest import mock

from tests.util import fuzz_cases, fuzz_seed

from dratify.cnf import CNF
from cdclkit import native
from cdclkit.encodings import (Encoder, Optimiser, Totalizer, at_least_k, at_least_one,
                               at_most_k, at_most_one, exactly_k, exactly_one, optimise)
from cdclkit.model import BoolVar, Model
from cdclkit.preprocess import Preprocessor, preprocess
from dratify.lits import mk_lit, neg
from cdclkit.solver import Solver

AMO_METHODS = ("pairwise", "binary", "commander", "sequential", "totalizer")
AMK_METHODS = ("sequential", "totalizer")


def check_against_spec(test, build, n, spec, label=""):
    """Exhaustively compare an encoding with a Python predicate."""
    f = CNF()
    xs = [mk_lit(f.new_var()) for _ in range(n)]
    enc = Encoder(f)
    build(enc, xs)
    for bits in itertools.product((0, 1), repeat=n):
        s = Solver(f.nvars)
        ok = s.add_cnf(f)
        assumptions = [xs[i] if bits[i] else neg(xs[i]) for i in range(n)]
        got = bool(ok and s.solve(assumptions))
        test.assertEqual(got, spec(bits), f"{label} n={n} bits={bits}")
    return f


def _steps(work, *args):
    """How many lines of Python that runs, a loop on one line once for each turn."""
    steps, before = 0, sys.gettrace()

    def count(frame, event, arg):
        nonlocal steps
        steps += 1
        return count

    sys.settrace(count)
    try:
        work(*args)
    finally:
        sys.settrace(before)
    return steps


class TestAtMostOne(unittest.TestCase):
    def test_all_methods(self):
        for method in AMO_METHODS:
            for n in (1, 2, 3, 5, 7):
                with self.subTest(method=method, n=n):
                    check_against_spec(
                        self,
                        lambda e, x, m=method: e.at_most_one(x, m),
                        n,
                        lambda b: sum(b) <= 1,
                        f"amo/{method}",
                    )

    def test_exactly_one(self):
        for method in AMO_METHODS:
            with self.subTest(method=method):
                check_against_spec(
                    self,
                    lambda e, x, m=method: e.exactly_one(x, m),
                    5,
                    lambda b: sum(b) == 1,
                    f"eo/{method}",
                )

    def test_commander_is_linear_in_size(self):
        f = CNF()
        xs = [mk_lit(f.new_var()) for _ in range(200)]
        enc = Encoder(f)
        enc.amo_commander(xs)
        pairwise_size = 200 * 199 // 2
        self.assertLess(f.nclauses, pairwise_size // 4)

    def test_pairwise_uses_no_auxiliary_variables(self):
        f = CNF()
        xs = [mk_lit(f.new_var()) for _ in range(10)]
        before = f.nvars
        Encoder(f).amo_pairwise(xs)
        self.assertEqual(f.nvars, before)


class TestCardinality(unittest.TestCase):
    def test_at_most_k(self):
        for method in AMK_METHODS:
            for n in (4, 6):
                for k in range(0, n + 1):
                    with self.subTest(method=method, n=n, k=k):
                        check_against_spec(
                            self,
                            lambda e, x, k=k, m=method: e.at_most_k(x, k, m),
                            n,
                            lambda b, k=k: sum(b) <= k,
                            f"amk/{method}",
                        )

    def test_at_least_k(self):
        for method in AMK_METHODS:
            for k in range(0, 6):
                with self.subTest(method=method, k=k):
                    check_against_spec(
                        self,
                        lambda e, x, k=k, m=method: e.at_least_k(x, k, m),
                        5,
                        lambda b, k=k: sum(b) >= k,
                        f"alk/{method}",
                    )

    def test_exactly_k(self):
        for k in range(0, 5):
            with self.subTest(k=k):
                check_against_spec(
                    self,
                    lambda e, x, k=k: e.exactly_k(x, k),
                    4,
                    lambda b, k=k: sum(b) == k,
                    "exk",
                )

    def test_totalizer_outputs_are_the_unary_count(self):
        n = 6
        f = CNF()
        xs = [mk_lit(f.new_var()) for _ in range(n)]
        enc = Encoder(f)
        tot = Totalizer(enc, xs)
        for bits in itertools.product((0, 1), repeat=n):
            s = Solver(f.nvars)
            s.add_cnf(f)
            self.assertTrue(s.solve([xs[i] if bits[i] else neg(xs[i]) for i in range(n)]))
            count = sum(bits)
            for i, o in enumerate(tot.outputs):
                got = s.model[o >> 1] != bool(o & 1)
                self.assertEqual(got, count >= i + 1, f"bits={bits} out[{i}]")

    def test_totalizer_bound_can_be_tightened_by_assumption(self):
        n = 5
        s = Solver()
        xs = [mk_lit(s.new_var()) for _ in range(n)]
        enc = Encoder(s)
        tot = Totalizer(enc, xs)
        s.add_clause(xs)  # at least one
        for k in range(n, 0, -1):
            bound = tot.at_most_lit(k)
            assumptions = [bound] if bound is not None else []
            self.assertTrue(s.solve(assumptions), f"<= {k} should be satisfiable")
            self.assertLessEqual(sum(1 for x in xs if s.model[x >> 1]), k)
        self.assertFalse(s.solve([tot.at_most_lit(0)]))


class TestArcConsistency(unittest.TestCase):
    """Propagation strength, measured rather than claimed."""

    def _propagates(self, method, n, k, fixed_true):
        s = Solver()
        xs = [mk_lit(s.new_var()) for _ in range(n)]
        Encoder(s).at_most_k(xs, k, method)
        for i in fixed_true:
            s.add_clause([xs[i]])
        s._propagate()
        rest = [i for i in range(n) if i not in fixed_true]
        return all(s.value(xs[i]) != 0 for i in rest)

    def test_sequential_and_totalizer_are_arc_consistent(self):
        for method in ("sequential", "totalizer"):
            with self.subTest(method=method):
                self.assertTrue(self._propagates(method, 6, 2, [0, 1]))

    def test_binary_amo_propagates_but_costs_auxiliary_branching(self):
        """The binary encoding's trade-off, measured.

        It *does* propagate ``x_i true => x_j false`` (the code bits become
        fixed, and every other input disagrees with the code in some bit), so
        on the input variables it is as strong as pairwise here.  What it
        actually costs is size-vs-structure: it introduces log2(n) auxiliary
        variables the solver can branch on, and it says nothing at all until
        some input is fixed true.  This test pins down both halves.
        """
        s = Solver()
        xs = [mk_lit(s.new_var()) for _ in range(8)]
        before = s.nvars
        Encoder(s).amo_binary(xs)
        self.assertEqual(s.nvars - before, 3, "expected ceil(log2 8) code bits")

        s.add_clause([xs[0]])
        s._propagate()
        self.assertTrue(all(s.value(xs[i]) != 0 for i in range(1, 8)))

        # with only negative information, nothing propagates -- and that is
        # true of every at-most-one encoding, since at-most-one says nothing
        # about the last remaining literal
        s2 = Solver()
        ys = [mk_lit(s2.new_var()) for _ in range(8)]
        Encoder(s2).amo_binary(ys)
        for i in range(7):
            s2.add_clause([neg(ys[i])])
        s2._propagate()
        self.assertEqual(s2.value(ys[7]), 0)

    def test_pairwise_amo_is_arc_consistent(self):
        s = Solver()
        xs = [mk_lit(s.new_var()) for _ in range(8)]
        Encoder(s).amo_pairwise(xs)
        s.add_clause([xs[0]])
        s._propagate()
        self.assertTrue(all(s.value(xs[i]) != 0 for i in range(1, 8)))


class TestPseudoBoolean(unittest.TestCase):
    def test_random_pb_constraints(self):
        rng = random.Random(fuzz_seed(11))
        for _ in range(20):
            n = rng.randint(1, 5)
            w = [rng.choice([-4, -2, -1, 1, 2, 3, 5]) for _ in range(n)]
            bound = rng.randint(-3, sum(abs(x) for x in w))
            check_against_spec(
                self,
                lambda e, x, w=w, b=bound: e.assert_pb_leq(w, x, b),
                n,
                lambda bits, w=w, b=bound: sum(w[i] for i in range(len(w)) if bits[i]) <= b,
                f"pb<= w={w} b={bound}",
            )

    def test_pb_geq_and_eq(self):
        w = [3, 2, 2, 1]
        for bound in range(0, 9):
            check_against_spec(
                self,
                lambda e, x, b=bound: e.assert_pb_geq(w, x, b),
                4,
                lambda bits, b=bound: sum(w[i] for i in range(4) if bits[i]) >= b,
                f"pb>= {bound}",
            )
        for value in range(0, 9):
            check_against_spec(
                self,
                lambda e, x, v=value: e.assert_pb_eq(w, x, v),
                4,
                lambda bits, v=value: sum(w[i] for i in range(4) if bits[i]) == v,
                f"pb== {value}",
            )


class TestTseitin(unittest.TestCase):
    OPS = ("and", "or", "not", "xor", "iff", "imp", "ite")

    def _eval(self, e, bits):
        if isinstance(e, int):
            return bits[e >> 1] != bool(e & 1)
        op = e[0]
        if op == "not":
            return not self._eval(e[1], bits)
        if op == "and":
            return all(self._eval(x, bits) for x in e[1:])
        if op == "or":
            return any(self._eval(x, bits) for x in e[1:])
        if op == "xor":
            return self._eval(e[1], bits) ^ self._eval(e[2], bits)
        if op == "iff":
            return self._eval(e[1], bits) == self._eval(e[2], bits)
        if op == "imp":
            return (not self._eval(e[1], bits)) or self._eval(e[2], bits)
        if op == "ite":
            return self._eval(e[2] if self._eval(e[1], bits) else e[3], bits)
        raise AssertionError(op)

    def _random_expr(self, xs, depth, rng):
        if depth == 0 or rng.random() < 0.3:
            l = rng.choice(xs)
            return l if rng.random() < 0.5 else neg(l)
        op = rng.choice(self.OPS)
        if op == "not":
            return ("not", self._random_expr(xs, depth - 1, rng))
        if op in ("xor", "iff", "imp"):
            return (op, self._random_expr(xs, depth - 1, rng),
                    self._random_expr(xs, depth - 1, rng))
        if op == "ite":
            return (op, self._random_expr(xs, depth - 1, rng),
                    self._random_expr(xs, depth - 1, rng),
                    self._random_expr(xs, depth - 1, rng))
        return (op,) + tuple(
            self._random_expr(xs, depth - 1, rng) for _ in range(rng.randint(2, 3))
        )

    def test_random_expression_trees(self):
        rng = random.Random(fuzz_seed(5))
        for _ in range(40):
            n = rng.randint(1, 4)
            f = CNF()
            xs = [mk_lit(f.new_var()) for _ in range(n)]
            expr = self._random_expr(xs, 3, rng)
            enc = Encoder(f)
            enc.assert_expr(expr)
            for bits in itertools.product((0, 1), repeat=n):
                s = Solver(f.nvars)
                ok = s.add_cnf(f)
                got = bool(ok and s.solve(
                    [xs[i] if bits[i] else neg(xs[i]) for i in range(n)]
                ))
                want = self._eval(expr, [bool(b) for b in bits])
                self.assertEqual(got, want, f"{expr} @ {bits}")

    def test_xor_chain(self):
        for n in range(1, 6):
            for value in (True, False):
                check_against_spec(
                    self,
                    lambda e, x, v=value: e.xor_chain(x, v),
                    n,
                    lambda bits, v=value: (sum(bits) % 2 == 1) == v,
                    f"xor n={n} v={value}",
                )

    def test_gate_caching_reuses_definitions(self):
        f = CNF()
        a, b = mk_lit(f.new_var()), mk_lit(f.new_var())
        enc = Encoder(f)
        g1 = enc.and_gate([a, b])
        g2 = enc.and_gate([b, a])
        self.assertEqual(g1, g2, "and-gates over the same inputs must be shared")

    def test_constant_folding(self):
        f = CNF()
        a = mk_lit(f.new_var())
        enc = Encoder(f)
        self.assertEqual(enc.and_gate([a, neg(a)]), enc.false_lit)
        self.assertEqual(enc.and_gate([]), enc.true_lit)


class TestOptimise(unittest.TestCase):
    def test_minimises_true_literals(self):
        s = Solver()
        xs = [mk_lit(s.new_var()) for _ in range(6)]
        # force at least 2 of the first 4 to be true
        Encoder(s).at_least_k(xs[:4], 2)
        res = optimise(s, xs)
        self.assertIsNotNone(res)
        count, model = res
        self.assertEqual(count, 2)
        self.assertEqual(sum(1 for x in xs if model[x >> 1]), 2)

    def test_maximise(self):
        s = Solver()
        xs = [mk_lit(s.new_var()) for _ in range(5)]
        Encoder(s).at_most_k(xs, 3)
        res = optimise(s, xs, minimise=False)
        self.assertIsNotNone(res)
        count, model = res
        self.assertEqual(count, 3)

    def test_optimiser_is_reusable(self):
        """The class form encodes its counter once and can be resumed."""
        s = Solver()
        xs = [mk_lit(s.new_var()) for _ in range(6)]
        Encoder(s).at_least_k(xs[:4], 2)
        before = s.nvars
        opt = Optimiser(s, xs)
        after_encoding = s.nvars
        self.assertEqual(opt.run()[0], 2)
        first_run_vars = s.nvars
        self.assertEqual(first_run_vars, after_encoding,
                         "the search must not add variables")
        # resume: demand something impossible, confirm the best is retained
        self.assertEqual(opt.run(target=0), (2, opt.best[1]))
        self.assertEqual(s.nvars, first_run_vars,
                         "a second run must not re-encode the totalizer")
        self.assertGreater(after_encoding, before)

    def test_optimiser_reports_progress_and_can_stop_early(self):
        s = Solver()
        xs = [mk_lit(s.new_var()) for _ in range(8)]
        Encoder(s).at_least_k(xs, 3)
        seen = []
        opt = Optimiser(s, xs)
        opt.run(max_iterations=1, on_improve=lambda n, m: seen.append(n))
        self.assertEqual(len(seen), 1)
        self.assertIsNotNone(opt.best)
        self.assertGreaterEqual(opt.best[0], 3)
        # resuming continues from the partial result
        final = opt.run(target=opt.best[0] - 1)
        self.assertEqual(final[0], 3)

    def test_permanent_bound_variant_agrees(self):
        for assumption_based in (True, False):
            s = Solver()
            xs = [mk_lit(s.new_var()) for _ in range(6)]
            Encoder(s).at_least_k(xs[:4], 2)
            res = optimise(s, xs, assumption_based=assumption_based)
            self.assertEqual(res[0], 2)

    def test_unsat_returns_none(self):
        s = Solver(1)
        s.add_clause([mk_lit(0)])
        s.add_clause([neg(mk_lit(0))])
        self.assertIsNone(optimise(s, [mk_lit(0)]))


if __name__ == "__main__":
    unittest.main()


class TestDifferentialEncoding(unittest.TestCase):
    """Encode the same constraint two ways; the answers must match.

    This is the one class of bug the proof machinery cannot reach. A DRAT
    refutation certifies the clauses it was handed; it says nothing about
    whether those clauses mean the constraint someone wrote down. Every
    verified solver and verified checker in the field takes CNF as its input
    and starts from there, so the translation into CNF is the last unchecked
    step in the whole pipeline -- including this one.
    """

    from cdclkit.model import (EncodingDisagreement, Model, differential_solve)

    def test_every_at_most_one_encoding_agrees(self):
        from cdclkit.model import differential_solve

        for n in range(2, 8):
            for k_extra in (0, 1, 2):
                with self.subTest(n=n, at_least=k_extra):
                    def build(m, n=n, k=k_extra):
                        xs = m.bool_vars(n, "x")
                        m.at_most_one(xs)
                        if k:
                            m.at_least_k(xs, k)
                    # satisfiable only when at_least <= 1
                    sol = differential_solve(
                        build, methods=("pairwise", "binary",
                                        "commander", "sequential"))
                    self.assertEqual(sol is not None, k_extra <= 1)

    def test_every_at_most_k_encoding_agrees(self):
        from cdclkit.model import differential_solve

        for n in (5, 7, 9):
            for k in range(1, n):
                with self.subTest(n=n, k=k):
                    def build(m, n=n, k=k):
                        xs = m.bool_vars(n, "x")
                        m.at_most_k(xs, k)
                        m.at_least_k(xs, k)      # forces exactly k
                    self.assertIsNotNone(
                        differential_solve(build,
                                           methods=("sequential", "totalizer")))

    def test_a_broken_encoding_is_caught(self):
        """The check has to be able to fail, or it is decoration.

        Simulated by an off-by-one that only fires under one method, which is
        exactly the shape of a real encoding bug: correct on the path that got
        tested, wrong on the one that did not.
        """
        import cdclkit.model as M
        from cdclkit.model import EncodingDisagreement, Model, differential_solve

        class OffByOne(Model):
            def at_most_k(self, items, k, method="auto"):
                if self.encoding_method == "totalizer":
                    k -= 1
                super().at_most_k(items, k, method)

        def build(m):
            xs = m.bool_vars(5, "x")
            m.at_most_k(xs, 2)
            m.at_least_k(xs, 2)

        original = M.Model
        M.Model = OffByOne
        try:
            with self.assertRaises(EncodingDisagreement):
                differential_solve(build, methods=("sequential", "totalizer"))
        finally:
            M.Model = original

    def test_the_override_only_applies_where_it_fits(self):
        """`pairwise` is an at-most-one method and cannot encode at-most-3.

        Constraints the override does not fit keep their own choice instead of
        raising, so a model mixing the two kinds still builds.
        """
        from cdclkit.model import Model

        m = Model(encoding_method="pairwise")
        xs = m.bool_vars(6, "x")
        m.at_most_one(xs)      # uses pairwise
        m.at_most_k(xs, 3)     # falls back: pairwise is not an at-most-k method
        self.assertIsNotNone(m.solve())

    def test_verify_off_skips_the_model_check(self):
        from cdclkit.model import differential_solve

        def build(m):
            xs = m.bool_vars(4, "x")
            m.exactly_k(xs, 2)

        self.assertIsNotNone(
            differential_solve(build, methods=("sequential", "totalizer"),
                               verify=False))

    def test_a_model_that_does_not_satisfy_its_own_cnf_is_blamed_on_the_solver(self):
        """An invalid model is a solver bug, and must not be reported as an
        encoding disagreement -- the two have completely different fixes."""
        import cdclkit.model as M
        from cdclkit.model import EncodingDisagreement, Model, differential_solve

        class LiesAboutTheModel(Model):
            def solve(self, proof=None, assumptions=()):
                sol = super().solve(proof, assumptions)
                if sol is not None:
                    sol.bits = [not b for b in sol.bits]   # corrupt it
                return sol

        def build(m):
            xs = m.bool_vars(4, "x")
            m.exactly_k(xs, 2)

        original = M.Model
        M.Model = LiesAboutTheModel
        try:
            with self.assertRaises(EncodingDisagreement) as cm:
                differential_solve(build, methods=("sequential", "totalizer"))
            self.assertIn("solver bug", str(cm.exception))
        finally:
            M.Model = original

    def test_a_single_method_is_allowed_and_checks_nothing(self):
        """Degenerate but legal: one method cannot disagree with itself."""
        from cdclkit.model import differential_solve

        def build(m):
            m.at_most_one(m.bool_vars(3, "x"))

        self.assertIsNotNone(differential_solve(build, methods=("pairwise",)))


class TestModellingOperators(unittest.TestCase):
    """The operator surface of the modelling layer, which had no tests.

    `BoolVar` overloads `& | ^ >> ~` and `iff`, and `IntVar` overloads `== !=`
    plus `in_`, `ge`, `le`. They are the part of the API a user touches first
    and the part most likely to be quietly wrong, because an inverted operator
    still produces a well-formed formula with a plausible answer.
    """

    def _sat(self, build):
        from cdclkit.model import Model
        m = Model()
        build(m)
        return m.solve()

    def test_boolean_connectives_mean_what_they_say(self):
        from cdclkit.model import Model

        for expr, expect in (
            (lambda a, b: a & b, {(True, True)}),
            (lambda a, b: a | b, {(True, True), (True, False), (False, True)}),
            (lambda a, b: a ^ b, {(True, False), (False, True)}),
            (lambda a, b: a >> b, {(True, True), (False, True), (False, False)}),
            (lambda a, b: a.iff(b), {(True, True), (False, False)}),
        ):
            with self.subTest(expr=expr):
                got = set()
                for va in (False, True):
                    for vb in (False, True):
                        m = Model()
                        a, b = m.bool_var("a"), m.bool_var("b")
                        m.add(expr(a, b))
                        m.add_clause([a.lit ^ (0 if va else 1)])
                        m.add_clause([b.lit ^ (0 if vb else 1)])
                        if m.solve() is not None:
                            got.add((va, vb))
                self.assertEqual(got, expect)

    def test_negation_and_repr(self):
        from cdclkit.model import Model

        m = Model()
        a = m.bool_var("a")
        na = ~a
        self.assertIn("a", repr(a))
        self.assertIn("a", repr(na))
        m.add(a & na)                      # a and not-a
        self.assertIsNone(m.solve())

    def test_int_var_equality_membership_and_bounds(self):
        from cdclkit.model import Model

        m = Model()
        x = m.int_var(range(1, 6), "x")
        m.add(x != 3)
        m.add(x.in_([2, 3, 4]))
        sols = {s[x] for s in m.solutions(project=[x])}
        self.assertEqual(sols, {2, 4})

    def test_value_outside_the_domain_is_unsatisfiable_not_an_error(self):
        """`x == 99` when 99 is not in the domain is false, not a crash."""
        from cdclkit.model import Model

        m = Model()
        x = m.int_var(range(1, 4), "x")
        m.add(x == 99)
        self.assertIsNone(m.solve())
        self.assertIn("x", repr(x))

    def test_order_encoding_bounds(self):
        from cdclkit.model import Model

        m = Model()
        x = m.int_var(range(1, 10), "x", order=True)
        m.add_clause([x.ge(4)])
        m.add_clause([x.le(6)])
        sols = {s[x] for s in m.solutions(project=[x])}
        self.assertEqual(sols, {4, 5, 6})
        # a bound outside the domain is a constant, not an error
        m.add(x.ge(99))
        self.assertIsNone(m.solve())


class TestModelSolvesWhatItHolds(unittest.TestCase):
    """`Model.solve` reused its solver unless a *variable* had been added, so
    `add(x != first)` after a solve returned `first` again, and `solutions()`
    left its blocking clauses behind for the next `solve()` to answer from.

    Each answer is judged against the model's own CNF, not against the solver
    that produced it.
    """

    def test_a_constraint_without_a_new_variable_is_seen(self):
        from cdclkit.model import Model

        m = Model()
        x = m.int_var(range(3), "x")
        first = m.solve()[x]
        m.add(x != first)
        second = m.solve()
        self.assertNotEqual(second[x], first)
        self.assertTrue(m.cnf.is_satisfied_by(second.bits))

    def test_a_contradiction_after_a_solve_is_unsat(self):
        from cdclkit.model import Model

        m = Model()
        a = m.bool_var("a")
        self.assertIsNotNone(m.solve())
        m.add(a)
        m.add(~a)
        self.assertIsNone(m.solve())

    def test_equality_after_a_solve_is_honoured(self):
        from cdclkit.model import Model

        m = Model()
        x = m.int_var(range(1, 5), "x")
        m.solve()
        m.add(x == 3)
        self.assertEqual(m.solve()[x], 3)

    def test_a_new_proof_gets_a_proof(self):
        """An UNSAT answer from a solver built without the sink logged nothing,
        so the sink held no refutation of a formula that has one."""
        from dratify.proof import MemoryProof, check_proof

        from cdclkit.model import Model

        m = Model()
        p, q = m.bool_var("p"), m.bool_var("q")
        for clause in ([p, q], [~p, q], [p, ~q], [~p, ~q]):
            m.add_clause(clause)
        self.assertIsNone(m.solve())
        proof = MemoryProof()
        self.assertIsNone(m.solve(proof=proof))
        self.assertTrue(check_proof(m.cnf, proof.steps).ok)

    def test_an_unchanged_model_keeps_its_solver(self):
        """Learnt clauses survive for as long as they are still about this
        problem: rebuilding every time would be correct and wasteful."""
        from cdclkit.model import Model

        m = Model()
        m.bool_var("a")
        m.solve()
        s = m.solver
        m.solve()
        self.assertIs(m.solver, s)

    def test_enumeration_does_not_change_the_problem(self):
        from cdclkit.model import Model

        m = Model()
        a = m.bool_var("a")
        self.assertEqual(len(list(m.solutions(project=[a]))), 2)
        self.assertIsNotNone(m.solve())

    def test_a_partly_consumed_enumeration_excludes_nothing(self):
        from cdclkit.model import Model

        m = Model()
        a = m.bool_var("a")
        it = m.solutions(project=[a])
        seen = next(it)[a]
        next(it)
        m.add(a if seen else ~a)
        self.assertEqual(m.solve()[a], seen)
        self.assertEqual(len(list(m.solutions(project=[a]))), 1)

    def test_a_contradiction_replays_after_a_solve(self):
        from dratify.proof import MemoryProof, check_proof

        from cdclkit.model import Model

        m = Model()
        a = m.bool_var("a")
        m.solve()
        m.add(a)
        m.add(~a)
        proof = MemoryProof()
        self.assertIsNone(m.solve(proof=proof))
        self.assertTrue(check_proof(m.cnf, proof.steps).ok)


def _bool_solutions(build):
    from cdclkit.model import Model

    m = Model()
    a, b = m.bool_var("a"), m.bool_var("b")
    build(m, a, b)
    return {(s[a], s[b]) for s in m.solutions(project=[a, b])}


ALL_TWO = {(False, False), (False, True), (True, False), (True, True)}


class TestPythonBooleansInExpressions(unittest.TestCase):
    """`True` is the int 1, so it reached the encoder as literal 1, which is
    "not variable 0". `add(True)` asserted the first variable false and
    `add(a == b)`, which Python evaluated to `False`, asserted it true."""

    def test_add_true_constrains_nothing(self):
        self.assertEqual(_bool_solutions(lambda m, a, b: m.add(True)), ALL_TWO)

    def test_add_false_is_unsat(self):
        self.assertEqual(_bool_solutions(lambda m, a, b: m.add(False)), set())

    def test_constants_inside_a_tree_are_constants(self):
        cases = [
            (lambda m, a, b: m.add(b | False), {(False, True), (True, True)}),
            (lambda m, a, b: m.add(b & True), {(False, True), (True, True)}),
            (lambda m, a, b: m.add(b | True), ALL_TWO),
            (lambda m, a, b: m.add(b & False), set()),
            (lambda m, a, b: m.add(b >> False), {(False, False), (True, False)}),
            (lambda m, a, b: m.add(b ^ True), {(False, False), (True, False)}),
            (lambda m, a, b: m.add(("not", True)), set()),
        ]
        for i, (build, want) in enumerate(cases):
            with self.subTest(i=i):
                self.assertEqual(_bool_solutions(build), want)

    def test_a_clause_may_hold_a_constant(self):
        self.assertEqual(_bool_solutions(lambda m, a, b: m.add_clause([b, False])),
                         {(False, True), (True, True)})
        self.assertEqual(_bool_solutions(lambda m, a, b: m.add_clause([b, True])),
                         ALL_TWO)

    def test_a_cardinality_item_may_not_be_a_python_bool(self):
        """These take literals, and there is no literal to map it to here."""
        from cdclkit.model import Model

        m = Model()
        a = m.bool_var("a")
        with self.assertRaises(TypeError):
            m.at_most_one([True, a])
        with self.assertRaises(TypeError):
            m.exactly_k([False, a], 1)

    def test_equality_on_booleans_means_equality(self):
        same = {(False, False), (True, True)}
        differ = ALL_TWO - same
        self.assertEqual(_bool_solutions(lambda m, a, b: m.add(a == b)), same)
        self.assertEqual(_bool_solutions(lambda m, a, b: m.add(a != b)), differ)
        self.assertEqual(_bool_solutions(lambda m, a, b: m.add(a == ~b)), differ)
        self.assertEqual(_bool_solutions(lambda m, a, b: m.add(b == True)),  # noqa: E712
                         {(False, True), (True, True)})
        self.assertEqual(_bool_solutions(lambda m, a, b: m.add(b != True)),  # noqa: E712
                         {(False, False), (True, False)})

    def test_equality_with_anything_else_is_refused(self):
        """`a == 1` has no one meaning here: 1 is a literal and also Python's
        True. Falling back to Python's answer is how this bug got in."""
        from cdclkit.model import Model

        a = Model().bool_var("a")
        for other in (1, 0, "a", None):
            with self.subTest(other=other), self.assertRaises(TypeError):
                a == other
            with self.subTest(other=other), self.assertRaises(TypeError):
                a != other

    def test_booleans_stay_usable_as_keys_and_members(self):
        from cdclkit.model import Model

        m = Model()
        a, b = m.bool_var("a"), m.bool_var("b")
        self.assertEqual({a: 1, b: 2}[b], 2)
        self.assertEqual([a, b].index(a), 0)
        with self.assertRaises(TypeError):  # would answer 0 if it were truthy
            [a, b].index(b)

    def test_truth_of_a_variable_is_refused(self):
        """`a and b` is Python's `b`, and `not a` is Python's `False`. Neither
        reaches an operator, so there is nothing to compile: refuse."""
        from cdclkit.model import Model

        m = Model()
        a, b = m.bool_var("a"), m.bool_var("b")
        x = m.int_var(range(3), "x")
        for build in (lambda: a and b, lambda: a or b, lambda: not a,
                      lambda: x and b, lambda: not x):
            with self.assertRaises(TypeError):
                build()

    def test_a_wrong_answer_cannot_replay_any_more(self):
        """The finding's sharpest form: UNSAT with a passing proof, on a
        satisfiable problem."""
        from dratify.proof import MemoryProof, check_proof

        from cdclkit.model import Model

        m = Model()
        a, b = m.bool_var("a"), m.bool_var("b")
        m.add(~a)
        m.add(~b)
        m.add(a == b)
        sol = m.solve(proof=MemoryProof())
        self.assertIsNotNone(sol)
        self.assertEqual((sol[a], sol[b]), (False, False))


class TestTruncatedTotalizerPastTheCut(unittest.TestCase):
    """A truncated counter has no output past its cut, and it took that to mean
    the bound was vacuous, or impossible. `sum <= 1` over two inputs with
    `max_count=1` constrained nothing, and `sum >= 2` refuted a feasible problem
    with a proof that replays."""

    def _counter(self, n, max_count):
        f = CNF()
        xs = [mk_lit(f.new_var()) for _ in range(n)]
        return f, xs, Totalizer(Encoder(f), xs, max_count=max_count)

    def test_a_bound_it_cannot_express_is_refused(self):
        for method in ("assert_at_most", "at_most_lit"):
            with self.subTest(method=method), self.assertRaises(ValueError) as cm:
                _, _, t = self._counter(2, 1)
                getattr(t, method)(1)
            self.assertIn("max_count", str(cm.exception))
        for method in ("assert_at_least", "at_least_lit"):
            with self.subTest(method=method), self.assertRaises(ValueError):
                _, _, t = self._counter(2, 1)
                getattr(t, method)(2)

    def test_every_bound_it_does_answer_is_right(self):
        for n in range(1, 5):
            for cut in range(0, n + 2):
                for k in range(-1, n + 3):
                    for name, method, holds in (
                            ("<=", "assert_at_most", lambda c: c <= k),
                            (">=", "assert_at_least", lambda c: c >= k)):
                        f, xs, t = self._counter(n, cut)
                        try:
                            getattr(t, method)(k)
                        except ValueError:
                            self.assertGreaterEqual(k, cut)
                            self.assertLess(k, n if name == "<=" else n + 1)
                            continue
                        for bits in itertools.product((0, 1), repeat=n):
                            s = Solver(f.nvars)
                            ok = s.add_cnf(f)
                            got = bool(ok and s.solve([x if b else neg(x)
                                                       for x, b in zip(xs, bits)]))
                            self.assertEqual(got, holds(sum(bits)),
                                             f"n={n} cut={cut} sum{name}{k} {bits}")

    def test_the_truly_vacuous_and_impossible_cases_stay(self):
        _, _, t = self._counter(2, 1)
        self.assertIsNone(t.at_most_lit(2))
        self.assertIsNone(t.at_least_lit(0))
        self.assertEqual(t.at_least_lit(3), t.enc.false_lit)
        self.assertEqual(t.at_most_lit(-1), t.enc.false_lit)

    def test_at_most_k_through_the_totalizer_is_unaffected(self):
        check_against_spec(self, lambda e, xs: e.at_most_k(xs, 2, "totalizer"), 4,
                           lambda bits: sum(bits) <= 2)


class TestUndeclaredInputs(unittest.TestCase):
    """`CNF` and `Solver` both grow to cover a literal they have not seen, so
    `from_dimacs` hands out literals nothing has declared. An auxiliary variable was
    then the sink's next one, which could be one of the inputs: the binary encoding
    of two undeclared inputs read `x1 -> ~x1`."""

    def _agree(self, build, n, spec, sink=CNF):
        xs = [mk_lit(i) for i in range(n)]
        target = sink()
        build(Encoder(target), xs)
        f = target
        for bits in itertools.product((0, 1), repeat=n):
            if sink is CNF:
                s = Solver(f.nvars)
                ok = s.add_cnf(f)
            else:
                s, ok = target, True
            assumptions = [x if b else neg(x) for x, b in zip(xs, bits)]
            got = bool(ok and s.solve(assumptions))
            self.assertEqual(got, spec(bits), f"{bits}")

    def test_at_most_one(self):
        for method in AMO_METHODS + ("auto",):
            for n in (2, 3, 4, 7):
                for sink in (CNF, Solver):
                    with self.subTest(method=method, n=n, sink=sink.__name__):
                        self._agree(lambda e, xs: e.at_most_one(xs, method), n,
                                    lambda bits: sum(bits) <= 1, sink)

    def test_cardinality(self):
        for method in AMK_METHODS + ("auto",):
            for n, k in ((3, 1), (4, 2), (5, 3)):
                with self.subTest(method=method, n=n, k=k):
                    self._agree(lambda e, xs: e.at_most_k(xs, k, method), n,
                                lambda bits: sum(bits) <= k)
                    self._agree(lambda e, xs: e.at_least_k(xs, k, method), n,
                                lambda bits: sum(bits) >= k)
                    self._agree(lambda e, xs: e.exactly_k(xs, k, method), n,
                                lambda bits: sum(bits) == k)

    def test_gates_and_constants(self):
        def assert_output(gate):
            return lambda e, xs: e.add([gate(e, xs)])

        cases = [
            ("and", assert_output(lambda e, xs: e.and_gate(xs)), all),
            ("or", assert_output(lambda e, xs: e.or_gate(xs)), any),
            ("xor", assert_output(lambda e, xs: e.xor_gate(xs[0], xs[1])),
             lambda b: b[0] != b[1]),
            ("ite", assert_output(lambda e, xs: e.ite(xs[0], xs[1], neg(xs[1]))),
             lambda b: b[0] == b[1]),
        ]
        for label, build, spec in cases:
            with self.subTest(label=label):
                self._agree(build, 2, spec)

    def test_a_gate_over_a_contradiction_does_not_take_an_input(self):
        """The constant it returns needs a variable of its own."""
        f = CNF()
        enc = Encoder(f)
        x = mk_lit(0)
        self.assertEqual(enc.and_gate([x, neg(x)]) >> 1, 1)

    def test_expression_trees(self):
        def tree(e, xs):
            e.assert_expr(("or", True, ("and", xs[0], xs[1])))

        self._agree(tree, 2, lambda bits: True)
        self._agree(lambda e, xs: e.add([e.tseitin(("and", xs[0], xs[1]))]), 2, all)
        self._agree(lambda e, xs: e.assert_expr(("or", ("and", xs[0], xs[1]), xs[2])),
                    3, lambda b: (b[0] and b[1]) or b[2])
        self._agree(lambda e, xs: e.assert_expr(("not", ("xor", xs[0], False))), 1,
                    lambda b: not b[0])

    def test_pseudo_boolean_and_parity(self):
        self._agree(lambda e, xs: e.assert_pb_leq([2, 3, 1], xs, 3), 3,
                    lambda b: 2 * b[0] + 3 * b[1] + b[2] <= 3)
        self._agree(lambda e, xs: e.assert_pb_geq([2, 3, 1], xs, 3), 3,
                    lambda b: 2 * b[0] + 3 * b[1] + b[2] >= 3)
        self._agree(lambda e, xs: e.xor_chain(xs), 4, lambda b: sum(b) % 2 == 1)

    def test_totalizer_directly(self):
        self._agree(lambda e, xs: Totalizer(e, xs).assert_at_most(1), 3,
                    lambda bits: sum(bits) <= 1)


class TestAVariableAlreadyTaken(unittest.TestCase):
    """The same collision one constraint later. `at_most_k` over undeclared `x1` to
    `x4` takes `x5` and up for its counter, so a second one over `x5` to `x8` was
    about the first one's counter: 19 solutions where 121 are right."""

    #: constraints over four literals that take variables of their own
    TAKERS = {
        "binary": lambda e, xs: e.at_most_one(xs, "binary"),
        "commander": lambda e, xs: e.at_most_one(xs, "commander"),
        "sequential": lambda e, xs: e.at_most_k(xs, 2, "sequential"),
        "totalizer": lambda e, xs: e.at_most_k(xs, 2, "totalizer"),
        "free function": lambda e, xs: exactly_k(e, xs, 2),
        "pseudo-boolean": lambda e, xs: e.assert_pb_leq([3, 2, 2, 1], xs, 4),
        "parity": lambda e, xs: e.xor_chain(xs),
        "tree": lambda e, xs: e.assert_expr(
            ("or", ("and", xs[0], xs[1]), ("xor", xs[2], xs[3]))),
        "or under and": lambda e, xs: e.assert_expr(
            ("or", xs[0], ("and", xs[1], ("or", xs[2], xs[3])))),
        "tree under xor": lambda e, xs: e.assert_expr(
            ("xor", ("and", xs[0], xs[1]), ("ite", xs[2], xs[3], xs[0]))),
    }

    #: anything that takes a literal from its caller
    USERS = {
        "add": lambda e, x, y: e.add([x, y]),
        "add_all": lambda e, x, y: e.add_all([[x], [y]]),
        "implies": lambda e, x, y: e.implies(y, x),
        "equiv": lambda e, x, y: e.equiv(y, x),
        "and_gate": lambda e, x, y: e.and_gate([y, x]),
        "or_gate": lambda e, x, y: e.or_gate([y, x]),
        "xor_gate": lambda e, x, y: e.xor_gate(y, x),
        "ite": lambda e, x, y: e.ite(y, x, y),
        "and_gate out": lambda e, x, y: e.and_gate([y], out=x),
        "or_gate out": lambda e, x, y: e.or_gate([y], out=x),
        "xor_gate out": lambda e, x, y: e.xor_gate(y, 0, out=x),
        "ite out": lambda e, x, y: e.ite(0, y, 2, out=x),
        "xor_chain": lambda e, x, y: e.xor_chain([y, x]),
        "even": lambda e, x, y: e.xor_chain([y, x, y], False),
        "tseitin": lambda e, x, y: e.tseitin(("and", y, ("not", x))),
        "assert_expr": lambda e, x, y: e.assert_expr(("and", y, ("or", x, y))),
        "deep tree": lambda e, x, y: e.assert_expr(("or", y, ("and", y, ("xor", y, ("not", x))))),
        "at most one": lambda e, x, y: e.at_most_one([y, x]),
        "exactly one": lambda e, x, y: e.exactly_one([y, x]),
        "pairwise": lambda e, x, y: e.amo_pairwise([y, x]),
        "binary": lambda e, x, y: e.amo_binary([y, x]),
        "commander": lambda e, x, y: e.amo_commander([y, y, y, x]),
        "sequential": lambda e, x, y: e.amk_sequential([y, x], 1),
        "tree of totals": lambda e, x, y: e.amk_totalizer([y, x], 1),
        "none of them": lambda e, x, y: e.at_most_k([y, x], 0),
        "at most all": lambda e, x, y: e.at_most_k([y, x], 2),
        "at least none": lambda e, x, y: e.at_least_k([y, x], 0),
        "more than all": lambda e, x, y: e.at_least_k([y, x], 3),
        "fewer than none": lambda e, x, y: e.at_most_k([y, x], -1),
        "at_least_one": lambda e, x, y: e.at_least_one([y, x]),
        "exactly_k": lambda e, x, y: e.exactly_k([y, x], 1),
        "pb_leq": lambda e, x, y: e.pb_leq([1, 1], [y, x], 1),
        "pb_geq": lambda e, x, y: e.pb_geq([1, 1], [y, x], 1),
        "assert_pb_leq": lambda e, x, y: e.assert_pb_leq([2, 1], [y, x], 1),
        "assert_pb_geq": lambda e, x, y: e.assert_pb_geq([2, 1], [y, x], 1),
        "assert_pb_eq": lambda e, x, y: e.assert_pb_eq([2, 1], [y, x], 1),
        "totalizer": lambda e, x, y: Totalizer(e, [y, x]),
        "a lower bound": lambda e, x, y: Totalizer(e, [y, x]).assert_at_least(1),
    }

    LOW, HIGH = [mk_lit(i) for i in range(4)], [mk_lit(i) for i in range(4, 8)]

    class Tight:
        """Neither a formula nor a solver, and with no room for a record."""

        __slots__ = ("nvars", "clauses")

        def __init__(self, nvars):
            self.nvars, self.clauses = nvars, []

        def new_var(self):
            self.nvars += 1
            return self.nvars - 1

        def add(self, lits):
            self.clauses.append(tuple(lits))

    class Sink(Tight):
        """The same, but a class like any other."""

    class Formula(CNF):
        """One that an encoder takes for a solver."""

        def add_clause(self, lits):
            return self.add(lits)

    @staticmethod
    def _solutions(solver, nvars):
        return {tuple(m[:nvars]) for m in solver.enumerate_models()}

    def _taken_from(self, target, first=4):
        """Every variable of the target from there on is refused by its next encoder."""
        self.assertGreater(target.nvars, first)
        for v in range(first, target.nvars):
            with self.assertRaisesRegex(ValueError, "new_var"):
                Encoder(target).add([mk_lit(v)])

    def _refused_by_the_next_encoder(self, sink):
        for name, take in self.TAKERS.items():
            with self.subTest(name, sink=sink):
                target = sink(0)
                take(Encoder(target), self.LOW)
                self._taken_from(target)

    def test_it_is_refused_whoever_took_it(self):
        for sink in (CNF, Solver, self.Sink, self.Formula):
            self._refused_by_the_next_encoder(sink)

    def test_it_is_refused_on_a_sink_with_no_room_for_a_record(self):
        """By the encoder that took it. The next one cannot know."""
        enc = Encoder(self.Tight(0))
        enc.at_most_k(self.LOW, 2)
        with self.assertRaisesRegex(ValueError, "new_var"):
            enc.add([mk_lit(4)])

    @unittest.skipUnless(native.available(), "native engine not built")
    def test_it_is_refused_on_a_native_solver_too(self):
        """Which had nowhere to keep the names, so an encoder knew only its own."""
        self._refused_by_the_next_encoder(native.require().Solver)

    def test_it_is_refused_once_the_formula_is_in_a_solver(self):
        """The solver has the formula's variables, so it has to know whose they are."""
        for name, take in self.TAKERS.items():
            with self.subTest(name):
                f = CNF()
                take(Encoder(f), [mk_lit(i) for i in range(4)])
                s = Solver()
                s.add_cnf(f)
                self._taken_from(s)
                Encoder(s).add([mk_lit(3)])

    def test_it_is_refused_in_a_copy(self):
        """Or in what the preprocessor makes of the formula, which numbers them alike."""
        for formula in (CNF, self.Formula):
            f = formula()
            at_most_k(f, self.LOW, 2)
            f.set_name(0, "a")
            for copy in (CNF.copy, lambda f: Preprocessor(f).run(), lambda f: preprocess(f)[0]):
                with self.subTest(formula.__name__):
                    g = copy(f)
                    self._taken_from(g)
                    self.assertEqual((g.name(0), g.name(1)), ("a", "x1"))

    def test_it_is_refused_after_its_clauses_moved_to_a_solver(self):
        """A formula can be a buffer: filled, loaded, emptied, filled again. No clause
        in it is then about the variable, but one in the solver is."""
        f, s = CNF(), Solver()
        at_most_k(f, self.LOW, 2)
        s.add_cnf(f)
        f.clauses.clear()
        self._taken_from(f)

    def test_it_is_refused_whatever_its_name(self):
        """A name belongs to the caller, and says nothing about the variable."""
        f = CNF(4)
        enc = Encoder(f)
        enc.at_most_k(self.LOW, 2)
        self.assertEqual(f.name(5), "x5")
        for v in range(4, f.nvars):
            f.set_name(v, f"y{v}")
        self._taken_from(f)
        self.assertEqual(f.name(5), "y5")
        self.assertEqual(f.name(enc.true_lit >> 1), "__true")

    def test_the_way_back_is_a_copy(self):
        """Cut back by hand, a formula still says that the numbers are taken."""
        f = CNF(4)
        at_most_k(f, self.LOW, 2)
        saved = f.copy()
        at_least_k(f, self.LOW, 2)
        new = mk_lit(saved.new_var())
        self.assertLess(new >> 1, f.nvars)
        exactly_k(saved, [*self.LOW, new], 3)
        s = Solver()
        s.add_cnf(saved)
        self.assertEqual({(*m[:4], m[new >> 1]) for m in s.enumerate_models()},
                         {bits for bits in itertools.product((False, True), repeat=5)
                          if sum(bits[:4]) == 2 and bits[4]})

    def test_a_number_taken_twice_is_two_variables(self):
        """The formula was cut back by hand, and a counter took what a gate had."""
        f, s = CNF(4), Solver()
        both = Encoder(f).and_gate(self.LOW[:2])
        s.add_cnf(f)
        f.nvars = 4
        f.clauses.clear()
        at_most_k(f, self.LOW, 2)
        with self.assertRaisesRegex(ValueError, "not the same one"):
            s.add_cnf(f)
        with self.assertRaisesRegex(ValueError, "new_var"):
            Encoder(f).add([both])

    def test_a_number_taken_twice_is_two_variables_whoever_takes_it(self):
        """The same encoder again, or another and then that one, or nobody."""
        def gate(enc):
            enc.assert_expr(("or", ("and", *self.LOW[1:3]), self.LOW[0]))

        again = {
            "the same": lambda f, enc: (gate(enc), gate(enc)),
            "another": lambda f, enc: (gate(Encoder(f)), gate(Encoder(f))),
            "both": lambda f, enc: (gate(Encoder(f)), gate(enc)),
            "the other way round": lambda f, enc: (gate(enc), gate(Encoder(f))),
            "one of them": lambda f, enc: (gate(Encoder(f)), f.new_var()),
        }
        for name, take in again.items():
            with self.subTest(name):
                f = CNF(4)
                enc = Encoder(f)
                enc.assert_expr(("or", ("and", *self.LOW[:2]), ("and", *self.LOW[2:])))
                before = f.copy()
                f.nvars = 4
                f.clauses.clear()
                take(f, enc)
                self.assertEqual(f.nvars, 6)
                emptied = f.copy()
                emptied.clauses.clear()
                for first, second in ((before, f), (f, before), (before, emptied)):
                    s = Solver()
                    s.add_cnf(first)
                    with self.assertRaisesRegex(ValueError, "not the same one"):
                        s.add_cnf(second)

    def test_a_gate_from_before_the_cut_can_still_be_handed_out(self):
        """By an encoder that took a number again since then."""
        a, b, c, d = self.LOW
        f = CNF(4)
        enc = Encoder(f)
        enc.assert_expr(("or", ("xor", a, b), ("xor", c, d)))
        f.nvars = 5
        f.clauses[:] = [clause for clause in f.clauses if max(clause) < 2 * f.nvars]
        enc.and_gate([a, c])
        gate = enc.xor_gate(a, b)
        self.assertEqual((gate, f.nvars), (mk_lit(4), 6))
        enc.add([gate])
        s = Solver()
        s.add_cnf(f)
        self.assertEqual(len(self._solutions(s, 4)), 8)

    def test_two_names_do_not_make_two_variables(self):
        s = Solver()
        for name in ("a", "b", ""):
            f = CNF(1)
            f.set_name(0, name)
            s.add_cnf(f)
            s.add_cnf(f.copy())

    def test_a_solver_has_no_record_past_the_end_of_the_formula(self):
        f = CNF(4)
        at_most_k(f, self.LOW, 2)
        f.nvars = 4
        f.clauses.clear()
        s = Solver()
        s.add_cnf(f)
        Encoder(s).add([mk_lit(s.new_var())])

    def test_a_formula_can_go_into_a_solver_again(self):
        """Longer than before, or as a copy: what it took is still the same variable."""
        f, s = CNF(8), Solver()
        at_most_k(f, self.LOW, 2)
        s.add_cnf(f)
        s.add_cnf(f.copy())
        at_most_k(f, self.HIGH, 2)
        s.add_cnf(f)
        self._taken_from(s, 8)
        self.assertEqual(len(self._solutions(s, 8)), 121)

    def test_a_deep_copy_is_about_the_same_variables(self):
        """Of a solver or a formula. Its records were copied too, and so looked like
        those of another constraint: a copy of a solver refused the formula it had
        loaded, even when all that was in there was a clause over declared variables."""
        def grown(f):
            at_most_k(f, self.HIGH, 2)
            return f

        def emptied(f):
            f.clauses.clear()
            return f

        def with_a_clause(f):
            emptied(f).add(self.HIGH[:1])
            return f

        for name, go_on, right in (
                ("again", lambda f: f, 176), ("a longer one", grown, 121),
                ("a buffer", lambda f: grown(emptied(f)), 121),
                ("a buffer without a counter", with_a_clause, 88)):
            with self.subTest(name):
                f, s = CNF(8), Solver()
                at_most_k(f, self.LOW, 2)
                s.add_cnf(f)
                t = copy.deepcopy(s)
                go_on(f)
                for solver in (s, t):
                    solver.add_cnf(f)
                    self.assertEqual(len(self._solutions(solver, 8)), right)
        f, s = CNF(8), Solver()
        at_most_k(f, self.LOW, 2)
        s.add_cnf(f)
        s.add_cnf(grown(copy.deepcopy(f)))
        self.assertEqual(len(self._solutions(s, 8)), 121)

    def test_what_a_copy_of_an_encoder_takes_is_its_own(self):
        """It goes on with a formula of its own, where the next number is the same. Also
        when a subclass says how it is copied, and knows nothing of what is kept here."""
        class OwnState(Encoder):
            def __setstate__(self, state):
                self.__dict__.update(state)

        class OwnDeepcopy(Encoder):
            def __deepcopy__(self, memo):
                new = memo[id(self)] = object.__new__(type(self))
                for name, value in self.__dict__.items():
                    setattr(new, name, copy.deepcopy(value, memo))
                return new

        for name, cls, dup in (("deepcopy", Encoder, copy.deepcopy),
                               ("pickle", Encoder, lambda x: pickle.loads(pickle.dumps(x))),
                               ("own __setstate__", OwnState, copy.deepcopy),
                               ("own __deepcopy__", OwnDeepcopy, copy.deepcopy)):
            enc, s = cls(CNF(8)), Solver()
            enc.at_most_k(self.LOW[:2], 1, "totalizer")
            other = dup(enc)
            enc.at_most_k(self.LOW, 2)
            other.at_most_k(self.HIGH, 2)
            s.add_cnf(enc.formula)
            with self.subTest(name), self.assertRaisesRegex(ValueError, "not the same one"):
                s.add_cnf(other.formula)

    def test_a_copy_of_an_encoder_has_all_of_it(self):
        """In the slots of a subclass too."""
        class Slotted(Encoder):
            __slots__ = ("tag",)

        enc = Slotted(CNF(4))
        enc.tag, enc.note = "in a slot", ["not in a slot"]
        both = enc.and_gate(self.LOW[:2])
        for dup in (copy.copy, copy.deepcopy):
            other = dup(enc)
            self.assertEqual((other.tag, other.note, other.n_aux), (enc.tag, enc.note, 1))
            self.assertEqual(other.and_gate(self.LOW[:2]), both)

    def test_a_pickled_formula_needs_only_dratify(self):
        """`CNF` is a class of dratify, and may be sent to where cdclkit is not. What is
        taken in it stays so, and what was handed out too."""
        f = CNF(4)
        enc = Encoder(f)
        both = enc.and_gate(self.LOW[:2])
        enc.at_most_k(self.LOW, 2)
        self.assertNotIn(b"cdclkit", pickle.dumps(f))
        g = pickle.loads(pickle.dumps(f))
        self.assertEqual((g.nvars, g.clauses), (f.nvars, f.clauses))
        Encoder(g).add([both])
        self._taken_from(g, 5)

    def test_a_pickled_formula_is_another_build(self):
        """Nothing in it says whether its variables are still those of the original."""
        f = CNF(4)
        at_most_k(f, self.LOW, 2)
        g = pickle.loads(pickle.dumps(f))
        for name, first, second in (("the original", f, g), ("a deep copy", g, copy.deepcopy(g))):
            s = Solver()
            s.add_cnf(first)
            with self.subTest(name), self.assertRaisesRegex(ValueError, "not the same one"):
                s.add_cnf(second)
        s = Solver()
        for same in (g, g, g.copy()):
            s.add_cnf(same)
        self.assertEqual(len(self._solutions(s, 4)), 11)

    def test_a_refused_formula_leaves_no_record(self):
        s = Solver(8)
        s.add_clause(self.HIGH[:1])
        f = CNF()
        at_most_k(f, self.LOW, 2)
        with self.assertRaisesRegex(ValueError, "not the same one"):
            s.add_cnf(f)
        at_most_k(s, self.HIGH, 2)
        self.assertEqual(len(self._solutions(s, 8)), 16 * 4)

    def test_one_solver_two_owners(self):
        """Each formula takes the numbers after its own last one, so two of them take
        the same, and so do a formula and the encoder of the solver it is in. The one
        variable then belonged to two constraints: 67 solutions where 121 are right."""
        def counter(target, xs):
            at_most_k(target, xs, 2)
            return target

        def clause(f, lits):
            f.add(lits)
            return f

        def gate(xs):
            f = CNF(8)
            return clause(f, [Encoder(f).and_gate(xs)])

        def counter_and_gate(target):
            enc = Encoder(target)
            enc.at_most_k(self.LOW, 2)
            enc.and_gate(self.LOW[:2])
            return target

        def second_of_two(s):
            """A number that only the second formula took."""
            for xs in (self.LOW, self.HIGH):
                s.add_cnf(counter(CNF(max(s.nvars, 8)), xs))
            return clause(CNF(), [mk_lit(s.nvars - 1)])

        def grown(s):
            f = counter(CNF(8), self.LOW)
            s.add_cnf(f)
            counter(s, self.HIGH)
            return f

        def after_another(s):
            """The solver has looked at its clauses, for a formula that was all right."""
            s.add_clause([mk_lit(39), self.HIGH[2]])
            s.add_cnf(counter(CNF(20), self.LOW))
            return counter(CNF(), self.LOW)

        def a_copy_that_went_on(s):
            f = counter(CNF(8), self.LOW)
            g = f.copy()
            s.add_cnf(counter(f, self.HIGH))
            return counter(g, self.HIGH[:3])

        def with_a_new_variable(s):
            f = grown(s)
            return clause(f, [mk_lit(f.new_var())])

        cases = {
            "two counters": lambda s: (s.add_cnf(counter(CNF(8), self.LOW)),
                                       counter(CNF(8), self.HIGH)),
            "two gates": lambda s: (s.add_cnf(gate(self.LOW)), gate(self.HIGH)),
            "a formula that grew": lambda s: (None, counter(grown(s), self.LOW)),
            "by a variable": lambda s: (None, with_a_new_variable(s)),
            "a copy that went on": lambda s: (None, a_copy_that_went_on(s)),
            "taken here": lambda s: (counter(s, self.LOW), clause(CNF(), self.HIGH)),
            "taken there": lambda s: (s.add_clause(self.HIGH), counter(CNF(), self.LOW)),
            "a fact here": lambda s: (s.add_clause(self.HIGH[1:2]), counter(CNF(), self.LOW)),
            "last in a clause here": lambda s: (s.add_clause([*self.LOW, self.HIGH[0]]),
                                                counter(CNF(), self.LOW)),
            "last in a clause there": lambda s: (counter(s, self.LOW),
                                                 clause(CNF(), [*self.LOW, self.HIGH[0]])),
            "next to a gate here": lambda s: (counter_and_gate(s), clause(CNF(), self.HIGH[:1])),
            "next to a gate there": lambda s: (s.add_clause(self.HIGH[:1]),
                                               counter_and_gate(CNF())),
            "taken by the second": lambda s: (None, second_of_two(s)),
            "after another formula": lambda s: (None, after_another(s)),
        }
        for name, build in cases.items():
            with self.subTest(name):
                s = Solver()
                _, f = build(s)
                before = s.nvars, len(s.clauses)
                with self.assertRaisesRegex(ValueError, "not the same one"):
                    s.add_cnf(f)
                self.assertEqual((s.nvars, len(s.clauses)), before)

    def test_one_solver_two_formulas_that_know(self):
        """The second starts where the solver ends, or names what the first gave out."""
        f, s = CNF(8), Solver()
        at_most_k(f, self.LOW, 2)
        both = Encoder(f).and_gate(self.LOW[:2])
        s.add_cnf(f)
        g = CNF(s.nvars)
        at_most_k(g, self.HIGH, 2)
        g.add([both])
        s.add_cnf(g)
        right = {bits for bits in itertools.product((False, True), repeat=8)
                 if bits[:4] == (True, True, False, False) and sum(bits[4:]) <= 2}
        self.assertEqual(self._solutions(s, 8), right)
        s = Solver(g.nvars)  # with a clause about the gate before the gate is there
        s.add_clause([both])
        for formula in (f, g):
            s.add_cnf(formula)
        self.assertEqual(self._solutions(s, 8), right)

    def test_many_small_loads_are_linear_work(self):
        """Each of them went through all that the solver, or the formula, had by then."""
        def counted(f):
            at_most_k(f, [mk_lit(f.new_var()) for _ in range(4)], 2)
            return f

        def one_after_the_other(n):
            s = Solver()
            for _ in range(n):
                s.add_cnf(counted(CNF(s.nvars)))

        def last_one_first(n):
            formulas = [counted(CNF())]
            for _ in range(n - 1):
                formulas.append(counted(CNF(formulas[-1].nvars)))
            s = Solver()
            for f in reversed(formulas):
                s.add_cnf(f)

        def a_buffer(n):
            f, s = CNF(), Solver()
            for _ in range(n):
                counted(f)
                f.clauses.clear()
                s.add_cnf(f)

        def a_buffer_with_names(n, f=None):
            f, s = f or CNF(), Solver()
            for i in range(n):
                f.add([mk_lit(f.new_var(f"x{i}"))])
                s.add_cnf(f)
                f.clauses.clear()

        def a_buffer_with_a_counter_and_names(n):
            a_buffer_with_names(n, counted(CNF()))

        def into_a_refuted_solver(n):
            f, s = CNF(), Solver()
            s.add_clause([])
            for _ in range(n):
                s.add_cnf(counted(f))

        for loads in (one_after_the_other, last_one_first, a_buffer, a_buffer_with_names,
                      a_buffer_with_a_counter_and_names, into_a_refuted_solver):
            with self.subTest(loads.__name__):
                self.assertLess(_steps(loads, 320), 5 * _steps(loads, 80))

    def test_it_can_still_be_named_on_purpose(self):
        """As in blocking a whole model. The message says how."""
        s = Solver()
        at_most_k(s, [mk_lit(i) for i in range(4)], 2)
        self.assertTrue(s.solve())
        block = [mk_lit(v, s.model[v]) for v in range(s.nvars)]
        with self.assertRaisesRegex(ValueError, "straight to the formula"):
            Encoder(s).add(block)
        self.assertTrue(s.add_clause(block))

    def test_it_is_refused_whoever_asks(self):
        for name, use in self.USERS.items():
            with self.subTest(name):
                f = CNF()
                enc = Encoder(f)
                enc.at_most_k([mk_lit(i) for i in range(4)], 2)
                before = f.nvars, list(f.clauses)
                with self.assertRaisesRegex(ValueError, "new_var"):
                    use(enc, neg(mk_lit(4)), mk_lit(0))
                self.assertEqual((f.nvars, f.clauses), before)

    def test_every_method_is_asked(self):
        """One that is not in the table above may forget to check its literals."""
        asked = set()

        class Spy:
            def __getattr__(self, name):
                asked.add(name)
                return lambda *args, **kwargs: None

        for use in self.USERS.values():
            with contextlib.suppress(TypeError):  # a Totalizer cannot count on a Spy
                use(Spy(), 0, 2)
        methods = {name for name, f in vars(Encoder).items() if callable(f) and name[0] != "_"}
        self.assertEqual(methods - asked, {"new_var", "new_lit"})

    def test_a_boolvar_is_its_literal_whoever_asks(self):
        for name, use in self.USERS.items():
            with self.subTest(name):
                plain, model = CNF(4), CNF(4)
                use(Encoder(plain), 3, 4)
                use(Encoder(model), BoolVar(None, 3), BoolVar(None, 4))
                self.assertEqual((model.nvars, model.clauses), (plain.nvars, plain.clauses))

    def test_a_python_bool_is_refused_whoever_asks(self):
        """True is the int 1, which is the literal "not variable 0"."""
        for name, use in self.USERS.items():
            if name in ("tseitin", "assert_expr", "deep tree"):
                continue  # in a tree it is a constant
            for constant in (True, False):
                with self.subTest(name, constant=constant):
                    with self.assertRaisesRegex(TypeError, str(constant)):
                        use(Encoder(CNF(4)), constant, 4)

    def test_a_signed_literal_is_refused_whoever_asks(self):
        """`-1 ^ 1` is `-2`, so a gate over DIMACS -1 and -2 was the constant false."""
        for name, use in self.USERS.items():
            for sink in (CNF, Solver):
                with self.subTest(name, sink=sink.__name__):
                    with self.assertRaisesRegex(ValueError, "non-negative"):
                        use(Encoder(sink(4)), -1, -2)

    def test_a_variable_once_named_is_never_taken(self):
        """Whatever the constraint does with it, even nothing at all."""
        for name, use in self.USERS.items():
            for sink in (CNF, Solver):
                with self.subTest(name, sink=sink.__name__):
                    target = sink()
                    enc = Encoder(target)
                    enc.add([mk_lit(1)])  # true at the root, so a Solver drops its clauses
                    use(enc, mk_lit(6), mk_lit(1))
                    enc.at_most_k([mk_lit(i) for i in range(4)], 2)
                    enc.add([mk_lit(6)])

    def test_literals_can_come_from_a_generator(self):
        """`and_gate` over one was the constant true: its inputs were used up before
        it looked at them."""
        xs = [mk_lit(i) for i in range(4)]
        builds = {
            "and_gate": lambda e, xs: e.and_gate(xs), "or_gate": lambda e, xs: e.or_gate(xs),
            "add": lambda e, xs: e.add(xs), "xor_chain": lambda e, xs: e.xor_chain(xs),
            "at_most_one": lambda e, xs: e.at_most_one(xs),
            "exactly_one": lambda e, xs: e.exactly_one(xs),
            "at_most_k": lambda e, xs: e.at_most_k(xs, 2),
            "at_least_k": lambda e, xs: e.at_least_k(xs, 2),
            "exactly_k": lambda e, xs: e.exactly_k(xs, 2),
            "pb_leq": lambda e, xs: e.pb_leq([4, 3, 2, 1], xs, 5),
            "pb_geq": lambda e, xs: e.pb_geq([4, 3, 2, 1], xs, 5),
            "assert_pb_leq": lambda e, xs: e.assert_pb_leq([4, 3, 2, 1], xs, 5),
            "assert_pb_geq": lambda e, xs: e.assert_pb_geq([4, 3, 2, 1], xs, 5),
            "assert_pb_eq": lambda e, xs: e.assert_pb_eq([4, 3, 2, 1], xs, 5),
            "Totalizer": lambda e, xs: Totalizer(e, xs).outputs,
        }
        for name, build in builds.items():
            with self.subTest(name):
                once, again = Encoder(CNF(4)), Encoder(CNF(4))
                self.assertEqual(build(once, (x for x in xs)), build(again, xs))
                self.assertEqual(once.formula.clauses, again.formula.clauses)

    def test_what_was_handed_out_is_the_callers(self):
        """A gate's output is a variable of the encoder too, but not a secret one."""
        f = CNF(4)
        a, b, c, d = (mk_lit(i) for i in range(4))
        enc = Encoder(f)
        enc.assert_expr(("or", ("and", a, b), ("xor", c, d)))  # takes the gates below first
        enc.assert_pb_leq([3, 2, 2, 1], [a, b, c, d], 6)
        given = [
            enc.and_gate([a, b]), enc.or_gate([b, c]), enc.xor_gate(c, d), enc.ite(a, b, c),
            enc.tseitin(("and", a, ("or", c, d)), 1), enc.pb_leq([3, 2, 2, 1], [a, b, c, d], 4),
            enc.new_lit(), enc.true_lit, enc.false_lit, *Totalizer(enc, [a, b, c]).outputs,
        ]
        for bound in (Totalizer.at_most_lit, Totalizer.at_least_lit):
            given.append(bound(Totalizer(enc, [b, c, d]), 1))
        for l in given:
            Encoder(f).add([l, neg(l), a])
            Encoder(f).at_most_k([l, neg(l), a], 2)

    def test_handing_one_out_leaves_the_others_taken(self):
        f = CNF()
        enc = Encoder(f)
        enc.at_most_k(self.LOW, 2)
        n = f.nvars
        both = enc.and_gate(self.LOW[:2])
        enc.at_most_k(self.LOW, 1)
        self.assertEqual(both, mk_lit(n))
        for v in range(4, f.nvars):
            with self.subTest(v):
                if v == n:
                    Encoder(f).add([both])
                else:
                    with self.assertRaisesRegex(ValueError, "new_var"):
                        Encoder(f).add([mk_lit(v)])

    def test_what_nobody_was_handed_stays_taken(self):
        """The bound that `optimise` assumes, and a tree in a clause of a model."""
        for n in range(2, 6):
            for options in ({}, {"minimise": False}, {"assumption_based": False}):
                with self.subTest(n, **options):
                    s = Solver(n)
                    s.add_clause([mk_lit(i) for i in range(n)])
                    s.add_clause([neg(mk_lit(i)) for i in range(n)])
                    optimise(s, [mk_lit(i) for i in range(n)], **options)
                    self._taken_from(s, n)
        m = Model()
        a, b, c = (m.bool_var() for _ in range(3))
        m.add_clause([a & b, c])
        self._taken_from(m.cnf, 3)

    def test_a_clause_of_a_model_names_its_variables_first(self):
        """The tree in it took the number that the clause went on to name."""
        m = Model()
        a, b = m.bool_var(), m.bool_var()
        m.add_clause([a & b, mk_lit(2)])
        s = Solver()
        s.add_cnf(m.cnf)
        self.assertEqual({x[:3] for x in self._solutions(s, 3)},
                         {x for x in itertools.product((False, True), repeat=3)
                          if x[0] and x[1] or x[2]})

    def test_what_is_handed_out_later_is_the_callers_everywhere(self):
        """In a copy of the formula too, and in a solver that it went into before."""
        a, b, c, d = self.LOW
        later = {
            "a gate": lambda e, t: e.and_gate([a, b]),
            "a parity": lambda e, t: e.xor_gate(c, d),
            "a bound": lambda e, t: t.at_most_lit(1),
            "an output": lambda e, t: t.outputs[2],
            "the constant": lambda e, t: e.true_lit,
        }
        for name, hand_out in later.items():
            for how in ("a copy", "a solver"):
                with self.subTest(name, how=how):
                    f = CNF(4)
                    enc = Encoder(f)
                    enc.assert_expr(("iff", ("and", a, b), ("xor", c, d)))
                    enc.assert_expr(("or", True, a))
                    t = Totalizer(enc, self.LOW)
                    place = f.copy()
                    if how == "a solver":
                        place = Solver()
                        place.add_cnf(f)
                    self._taken_from(place)
                    Encoder(place).add([hand_out(enc, t)])

    def test_any_sequence_is_right_or_refused(self):
        """Never quietly wrong, and never refused once the inputs are declared. The
        formula can move into a solver between two constraints."""
        base = fuzz_seed(20261229)
        refused = 0
        for i in range(fuzz_cases(120)):
            for declared in (False, True):
                with self.subTest(seed=base + i, declared=declared):
                    rng = random.Random(base + i)
                    n, f = 7, CNF()
                    if declared:
                        f.new_vars(n)
                    named, holds = set(), []
                    moves = rng.randrange(4)  # before that constraint, or after all three
                    try:
                        for step in range(3):
                            if step == moves:
                                formula, f = f, Solver()
                                f.add_cnf(formula)
                            vs, meaning = self._constrain(rng, f, n)
                            named.update(vs)
                            holds.append(meaning)
                    except ValueError as e:
                        self.assertIn("new_var", str(e))
                        self.assertFalse(declared)
                        refused += 1
                        continue
                    s = f
                    if isinstance(f, CNF):
                        s = Solver()
                        s.add_cnf(f)
                    ok = s.ok
                    for bits in itertools.product((0, 1), repeat=n):
                        # any other variable was never this program's to assume
                        got = bool(ok and s.solve([mk_lit(v, not bits[v]) for v in named]))
                        self.assertEqual(got, all(h(bits) for h in holds), bits)
        self.assertGreater(refused, 10)

    @staticmethod
    def _constrain(rng, f, n):
        """Constrain some of the first n variables: which it named, and the meaning."""
        vs = rng.sample(range(n), rng.randint(2, 4))
        xs = [mk_lit(v) for v in vs]
        k = rng.randint(0, len(vs))
        w = [rng.randint(1, 3) for _ in vs]
        kind = rng.randrange(6)
        if kind == 0:
            at_most_one(f, xs, rng.choice(("pairwise", "binary", "commander")))
            return vs, lambda b: sum(b[v] for v in vs) <= 1
        if kind == 1:
            at_most_k(f, xs, k, rng.choice(AMK_METHODS))
            return vs, lambda b: sum(b[v] for v in vs) <= k
        if kind == 2:
            exactly_k(f, xs, k, rng.choice(AMK_METHODS))
            return vs, lambda b: sum(b[v] for v in vs) == k
        if kind == 3:
            Encoder(f).assert_pb_leq(w, xs, k + 1)
            return vs, lambda b: sum(c * b[v] for c, v in zip(w, vs)) <= k + 1
        if kind == 4:
            Encoder(f).xor_chain(xs)
            return vs, lambda b: sum(b[v] for v in vs) % 2 == 1
        Encoder(f).assert_expr(("or", ("and", xs[0], xs[1]), neg(xs[-1])))
        return ((vs[0], vs[1], vs[-1]),
                lambda b: (b[vs[0]] and b[vs[1]]) or not b[vs[-1]])


class TestAGivenOutput(unittest.TestCase):
    """`out=` names the literal that a gate's value goes to. When the inputs alone
    decided that value, the gate returned a constant instead and left `out` free."""

    GATES = {
        "and": (range(4), Encoder.and_gate, lambda *v: all(v)),
        "or": (range(4), Encoder.or_gate, lambda *v: any(v)),
        "xor": ((2,), lambda e, xs, out: e.xor_gate(*xs, out), lambda a, b: a != b),
        "ite": ((3,), lambda e, xs, out: e.ite(*xs, out), lambda c, t, e: t if c else e),
    }

    def test_it_is_the_value_of_the_gate(self):
        def value(l, bits):
            return bits[l >> 1] != bool(l & 1)

        for name, (arities, gate, meaning) in self.GATES.items():
            for constants in (False, True):
                for n in arities:
                    for places in itertools.product(range(4), repeat=n):
                        for out in range(6):
                            f = CNF(3)
                            enc = Encoder(f)
                            # x1, ~x1 and either x2, ~x2 or true, false
                            literals = [0, 1, *((enc.true_lit, enc.false_lit)
                                                if constants else (2, 3))]
                            inputs = [literals[i] for i in places]
                            returned = gate(enc, inputs, out)
                            rows = list(itertools.product((False, True), repeat=f.nvars))
                            got = {bits for bits in rows if f.is_satisfied_by(bits)}
                            right = {bits for bits in rows
                                     if (not constants or value(enc.true_lit, bits))
                                     and value(out, bits) == meaning(
                                         *[value(l, bits) for l in inputs])}
                            self.assertEqual((returned, got), (out, right),
                                             f"{name}({inputs}, out={out})")


class TestASubclassSeesEveryClause(unittest.TestCase):
    """`Encoder.add` is where to put a guard on a constraint, say, so that it holds only
    while a literal does. Every clause of every encoding has always gone through it."""

    GUARD = mk_lit(9)

    def _guarded(self, guard=GUARD, nvars=10):
        """The ways to do it, each with an encoder on a formula of its own. All but the
        first two change one that was in use without a guard."""
        plain = Encoder.add

        def used():
            enc = Encoder(CNF(nvars))
            enc.at_most_k([], 0)
            return enc

        class Guarded(Encoder):
            def add(self, lits):
                super().add([*lits, guard])

        class Later(Encoder):
            pass

        def in_place(enc, lits):
            lits.append(guard)
            plain(enc, lits)

        yield "subclass", Guarded(CNF(nvars))
        enc = Encoder(CNF(nvars))
        enc.add = lambda lits: plain(enc, (l for l in (*lits, guard)))
        yield "instance", enc
        other = used()
        other.add = lambda lits: in_place(other, lits)
        yield "instance, in place", other
        later = Later(CNF(nvars))
        later.at_most_k([], 0)
        Later.add = in_place
        yield "subclass, in place", later
        patched = used()
        with mock.patch.object(Encoder, "add", in_place):
            yield "Encoder itself", patched

    def test_every_clause_gets_the_guard(self):
        cases = TestAVariableAlreadyTaken
        uses = {name: (lambda e, use=use: use(e, mk_lit(4), mk_lit(0)))
                for name, use in cases.USERS.items()}
        takes = {name: (lambda e, take=take: take(e, [mk_lit(i) for i in range(4)]))
                 for name, take in cases.TAKERS.items()}
        decided = {
            "true_lit": lambda e: e.true_lit,
            "never both": lambda e: e.and_gate([0, 1], out=4),
            "either way": lambda e: e.ite(0, 2, 2, out=4),
            "odd, of none": lambda e: e.xor_chain([]),
            "odd, of one": lambda e: e.xor_chain([0]),
            "even, of one": lambda e: e.xor_chain([0], False),
            "a sum below zero": lambda e: e.assert_pb_leq([1, 1], [0, 2], -1),
            "no more than none": lambda e: e.amk_sequential([0, 2], 0),
            "fewer than none of them": lambda e: e.amk_sequential([0, 2], -1),
        }
        for name, build in {**uses, **takes, **decided}.items():
            for how, enc in self._guarded():
                with self.subTest(name, how=how):
                    build(enc)
                    if name != "at most all" and name != "at least none":
                        self.assertGreater(len(enc.formula.clauses), 0)
                    for clause in enc.formula.clauses:
                        self.assertIn(self.GUARD, clause)

    def test_every_clause_is_counted_once(self):
        none = ("no guard", Encoder(CNF(10)))
        for how, enc in itertools.chain([none], self._guarded()):
            with self.subTest(how):
                enc.at_most_k([mk_lit(i) for i in range(4)], 2)
                self.assertEqual(enc.n_clauses_emitted, len(enc.formula.clauses))

    def test_a_guard_can_come_when_the_counter_is_there(self):
        """It is for the bounds alone. They add a clause and are given no literal."""
        m = Model()
        t = Totalizer(m.enc, [x.lit for x in m.bool_vars(4)])
        guard = m.bool_var("guard").lit
        before, plain = len(m.cnf.clauses), m.enc.add
        m.enc.add = lambda lits: plain([*lits, guard])
        for bound in (lambda: t.assert_at_most(2), lambda: t.assert_at_least(1),
                      lambda: m.add_clause([])):
            bound()
        added = m.cnf.clauses[before:]
        self.assertEqual([clause[-1:] for clause in added], [(guard,)] * 3)

    def test_clauses_can_go_to_another_encoder(self):
        """`add` of one put in the place of another's. It is a method of this class, so it
        looks like nothing had changed."""
        first, second = Encoder(CNF(4)), Encoder(CNF(8))
        first.add = second.add
        first.at_least_one([mk_lit(i) for i in range(4)])
        self.assertEqual((first.formula.clauses, second.formula.clauses), ([], [(0, 2, 4, 6)]))

    def test_a_guarded_constraint_holds_while_the_guard_is_false(self):
        for how, enc in self._guarded():
            for method in AMK_METHODS:
                enc.at_most_k([mk_lit(i) for i in range(4)], 2, method)
            s = Solver()
            s.add_cnf(enc.formula)
            three = [mk_lit(i) for i in range(3)]
            with self.subTest(how):
                self.assertTrue(s.solve([*three, self.GUARD]))
                self.assertFalse(s.solve([*three, neg(self.GUARD)]))

    def test_a_guarded_encoder_still_refuses_a_taken_variable(self):
        for how, enc in self._guarded():
            enc.at_most_k([mk_lit(i) for i in range(4)], 2)
            with self.subTest(how), self.assertRaisesRegex(ValueError, "new_var"):
                enc.add([mk_lit(10)])

    def test_a_guard_can_be_a_boolvar(self):
        guard = BoolVar(None, self.GUARD)
        for take in TestAVariableAlreadyTaken.TAKERS.values():
            enc = Encoder(CNF(10))
            plain = enc.add
            enc.add = lambda lits: plain([*lits, guard])
            take(enc, [mk_lit(i) for i in range(4)])
            for clause in enc.formula.clauses:
                self.assertIn(self.GUARD, clause)

    def test_a_literal_can_become_a_boolvar(self):
        """A clause that comes back as it went out is not checked, and to find that out
        must not ask a BoolVar whether it is equal to a number."""
        class Renamed(Encoder):
            def add(self, lits):
                super().add([BoolVar(None, 8) if l == 0 else l for l in lits])

        enc = Renamed(CNF(5))
        out = enc.and_gate([mk_lit(0), mk_lit(1)])
        self.assertEqual(enc.formula.clauses[0], (neg(out), 8))

    def test_an_undeclared_guard_is_refused(self):
        """It is a literal like any other: the counter over `x1` to `x4` took `x5`, and
        the guard that `x5` was meant to be made half of its clauses void."""
        for name, take in TestAVariableAlreadyTaken.TAKERS.items():
            for guard in (mk_lit(4), neg(mk_lit(4))):
                for how, enc in self._guarded(guard, 0):
                    with self.subTest(name, guard=guard, how=how):
                        with self.assertRaisesRegex(ValueError, "new_var"):
                            take(enc, [mk_lit(i) for i in range(4)])

    def test_a_gate_cannot_be_its_own_guard(self):
        """Nor its opposite. All three clauses of `x3 = x1 & x2` are about `x3`, which
        nobody declared: two of them have `~x3` in them already, the third has `x3`."""
        for guard in (mk_lit(2), neg(mk_lit(2))):
            for how, enc in self._guarded(guard, 0):
                with self.subTest(guard, how=how):
                    with self.assertRaisesRegex(ValueError, "new_var"):
                        enc.and_gate([mk_lit(0), mk_lit(1)])

    def test_a_guard_can_be_a_gate_of_the_same_encoder(self):
        """Made while a clause is on its way, and then put on that clause."""
        a, b = mk_lit(4), mk_lit(5)

        class Guarded(Encoder):
            inside = False

            def add(self, lits):
                if self.inside:
                    return super().add(lits)
                self.inside = True
                try:
                    super().add([*lits, self.and_gate([a, b])])
                finally:
                    self.inside = False

        four = [mk_lit(i) for i in range(4)]
        for method in AMK_METHODS:
            enc = Guarded(CNF(6))
            enc.at_most_k(four, 2, method)
            s = Solver()
            s.add_cnf(enc.formula)
            for bits in itertools.product((False, True), repeat=6):
                with self.subTest(method, bits=bits):
                    values = [l if x else neg(l) for l, x in zip([*four, a, b], bits)]
                    self.assertEqual(s.solve(values),
                                     sum(bits[:4]) <= 2 or bits[4:] == (True, True))

    def test_each_clause_can_get_a_literal_that_says_whether_it_holds(self):
        """From a gate of the encoder, or written out in clauses that name the opposite
        of what is in the one that `add` was shown."""
        class Reified(Encoder):
            inside = False

            def add(self, lits):
                if self.inside:
                    return super().add(lits)
                self.inside = True
                try:
                    each.append(self.holds(lits))
                finally:
                    self.inside = False

        class ByOr(Reified):
            def holds(self, lits):
                return self.or_gate(lits)

        class ByAnd(Reified):
            def holds(self, lits):
                return neg(self.and_gate([neg(l) for l in lits]))

        class ByHand(Reified):
            def holds(self, lits):
                s = self.new_lit()
                self.add([*lits, neg(s)])
                self.add_all([neg(l), s] for l in lits)
                return s

        four = [mk_lit(i) for i in range(4)]
        for reified in (ByOr, ByAnd, ByHand):
            for method in AMK_METHODS:
                each: list[int] = []
                enc = reified(CNF(4))
                enc.at_most_k(four, 2, method)
                s = Solver()
                s.add_cnf(enc.formula)
                for bits in itertools.product((False, True), repeat=4):
                    with self.subTest(reified.__name__, method=method, bits=bits):
                        values = [l if b else neg(l) for l, b in zip(four, bits)]
                        self.assertTrue(s.solve(values))
                        self.assertEqual(s.solve(values + each), sum(bits) <= 2)

    def test_a_variable_is_refused_before_a_clause_is_kept(self):
        """A subclass may write its clauses later, straight to the formula. Then `add` is
        not there to check them, and `at_least_one` left that to it."""
        class Later(Encoder):
            def add(self, lits):
                kept.append(lits)

        for name, use in TestAVariableAlreadyTaken.USERS.items():
            if name in ("add", "add_all"):
                continue  # that is the subclass
            kept: list[list[int]] = []
            enc = Later(CNF())
            enc.at_most_k([mk_lit(i) for i in range(4)], 2)
            before = len(kept)
            with self.subTest(name):
                with self.assertRaisesRegex(ValueError, "new_var"):
                    use(enc, neg(mk_lit(4)), mk_lit(0))
                self.assertEqual(len(kept), before)

    def test_a_long_clause_is_linear_work(self):
        """Each of its literals was looked for in all of it."""
        class Lit(int):
            def __eq__(self, other):
                compared.append(other)
                return int(self) == other

            __hash__ = int.__hash__

        class Guarded(Encoder):
            def new_lit(self, name=None):
                return Lit(super().new_lit(name))

            def add(self, lits):
                super().add([*lits, 0])

        compared: list[int] = []
        n = 200
        pairs = [(mk_lit(2 * i + 1), mk_lit(2 * i + 2)) for i in range(n)]
        Guarded(CNF(2 * n + 1)).assert_expr(("or", *[("and", *p) for p in pairs]))
        self.assertLess(len(compared), 10 * n)

    def test_a_long_clause_can_be_split_in_linear_work(self):
        """All of it was hashed again for each part."""
        class Lit(int):
            def __hash__(self):
                hashed.append(self)
                return int(self)

            __eq__ = int.__eq__

        class InThrees(Encoder):
            def new_lit(self, name=None):
                return Lit(super().new_lit(name))

            def add(self, lits):
                while len(lits) > 3:
                    link = mk_lit(self.sink.new_var())
                    super().add([*lits[:2], link])
                    lits = [*lits[2:], neg(link)]
                super().add(lits)

        def work(n):
            hashed.clear()
            pairs = [(mk_lit(2 * i), mk_lit(2 * i + 1)) for i in range(n)]
            InThrees(CNF(2 * n)).assert_expr(("or", *[("and", *p) for p in pairs]))
            return len(hashed)

        hashed: list[int] = []
        self.assertLess(work(400), 6 * work(100))

    def test_an_exception_leaves_the_checks_on(self):
        enc = Encoder(CNF(4))

        def fail(lits):
            raise OSError("no room")

        enc.add = fail
        with self.assertRaises(OSError):
            enc.at_most_k([mk_lit(i) for i in range(4)], 2)
        del enc.add
        self.assertGreater(enc.formula.nvars, 4)
        with self.assertRaisesRegex(ValueError, "new_var"):
            enc.add([mk_lit(4)])

    def test_every_new_literal_comes_from_new_lit(self):
        """Without a name. Only the constant has one, and that comes from `new_var`."""
        class Counting(Encoder):
            made = constants = 0

            def new_lit(self):
                self.made += 1
                return super().new_lit()

            def new_var(self, name=None):
                self.constants += name == "__true"
                return super().new_var(name)

        four = [mk_lit(i) for i in range(4)]
        for name, take in {**TestAVariableAlreadyTaken.TAKERS,
                           "true_lit": lambda e, xs: e.true_lit,
                           "a sum that can not be": lambda e, xs: e.assert_pb_leq([1], xs[:1], -1),
                           "a constant": lambda e, xs: e.assert_expr(("or", xs[0], False)),
                           }.items():
            with self.subTest(name):
                enc = Counting(CNF(4))
                take(enc, four)
                self.assertGreater(enc.made + enc.constants, 0)
                self.assertLess(enc.constants, 2)
                self.assertEqual(enc.made + enc.constants, enc.formula.nvars - 4)


class TestNoInputs(unittest.TestCase):
    """A totalizer over nothing split its empty list in two for ever. A list built
    from data can come up empty, and only this method fell over on it."""

    def _sat(self, f):
        s = Solver(f.nvars)
        return bool(s.add_cnf(f) and s.solve())

    def test_at_most_one_of_nothing_holds(self):
        for method in AMO_METHODS + ("auto",):
            with self.subTest(method=method):
                f = CNF()
                Encoder(f).at_most_one([], method)
                self.assertTrue(self._sat(f))

    def test_exactly_one_of_nothing_is_impossible(self):
        for method in AMO_METHODS + ("auto",):
            with self.subTest(method=method):
                f = CNF()
                Encoder(f).exactly_one([], method)
                self.assertFalse(self._sat(f))

    def test_the_counter_counts_zero(self):
        f = CNF()
        t = Totalizer(Encoder(f), [])
        self.assertEqual(t.outputs, [])
        self.assertIsNone(t.at_most_lit(0))
        self.assertIsNone(t.at_least_lit(0))
        self.assertEqual(t.at_least_lit(1), t.enc.false_lit)
        self.assertEqual(t.at_most_lit(-1), t.enc.false_lit)

    def test_through_the_model(self):
        from cdclkit.model import Model

        m = Model()
        m.at_most_one([], method="totalizer")
        self.assertIsNotNone(m.solve())
        m = Model()
        m.exactly_one([], method="totalizer")
        self.assertIsNone(m.solve())


class TestEveryLimit(unittest.TestCase):
    """Counts, parities and weighted sums over 0 to 4 inputs, past both ends of the
    range. The free functions carry them, because half of those had no test."""

    def test_counts(self):
        for n in range(5):
            check_against_spec(self, lambda e, xs: at_least_one(e.sink, xs), n,
                               lambda b: sum(b) >= 1, "at_least_one")
            for method in AMO_METHODS + ("auto",):
                check_against_spec(self, lambda e, xs: exactly_one(e.sink, xs, method), n,
                                   lambda b: sum(b) == 1, f"exactly_one {method}")
            for k, method in itertools.product(range(-1, n + 2), AMK_METHODS + ("auto",)):
                for name, constrain, spec in (
                        ("at_least_k", at_least_k, lambda b: sum(b) >= k),
                        ("at_most_k", at_most_k, lambda b: sum(b) <= k),
                        ("exactly_k", exactly_k, lambda b: sum(b) == k)):
                    check_against_spec(self, lambda e, xs: constrain(e.sink, xs, k, method),
                                       n, spec, f"{name} k={k} {method}")

    def test_counters_called_directly(self):
        """`at_most_k` decides the ends of the range itself, so they never got there."""
        for n in range(5):
            for k in range(-1, n + 2):
                for name in ("amk_sequential", "amk_totalizer"):
                    check_against_spec(self, lambda e, xs: getattr(e, name)(xs, k), n,
                                       lambda b: sum(b) <= k, f"{name} k={k}")
            for name in ("amo_pairwise", "amo_binary", "amo_commander"):
                check_against_spec(self, lambda e, xs: getattr(e, name)(xs), n,
                                   lambda b: sum(b) <= 1, name)

    def test_two_literals(self):
        check_against_spec(self, lambda e, xs: e.implies(*xs), 2, lambda b: b[0] <= b[1])
        check_against_spec(self, lambda e, xs: e.equiv(*xs), 2, lambda b: b[0] == b[1])

    def test_ite_follows_when_both_branches_agree(self):
        """By propagation alone, which is what its two redundant clauses are for."""
        for sign in (0, 1):
            s = Solver(3)
            c, t, e = (mk_lit(i) for i in range(3))
            out = Encoder(s).ite(c, t, e)
            for l in (t, e):
                s.add_clause([l ^ sign])  # propagates, and decides nothing
            self.assertEqual((s.value(c), s.value(out ^ sign)), (0, 1))

    def test_parities(self):
        for n, odd in itertools.product(range(5), (True, False)):
            check_against_spec(self, lambda e, xs: e.xor_chain(xs, odd), n,
                               lambda b: sum(b) % 2 == odd, f"odd={odd}")

    def test_weighted_sums(self):
        rng = random.Random(fuzz_seed(20261230))
        for _ in range(fuzz_cases(40)):
            n = rng.randint(0, 4)
            ws = [rng.randint(-3, 3) for _ in range(n)]
            bound = rng.randint(-7, 7)
            total = lambda b: sum(w * x for w, x in zip(ws, b))
            for name, constrain, spec in (
                    ("leq", Encoder.assert_pb_leq, lambda b: total(b) <= bound),
                    ("geq", Encoder.assert_pb_geq, lambda b: total(b) >= bound),
                    ("eq", Encoder.assert_pb_eq, lambda b: total(b) == bound)):
                check_against_spec(self, lambda e, xs: constrain(e, ws, xs, bound), n, spec,
                                   f"{name} {ws} {bound}")

    def test_and_and_or_of_nothing(self):
        for op, value in (("and", True), ("or", False)):
            for polarity in (0, 1, -1):
                with self.subTest(op=op, polarity=polarity):
                    f = CNF()
                    enc = Encoder(f)
                    out = enc.tseitin((op,), polarity)
                    s = Solver(f.nvars)
                    self.assertTrue(s.add_cnf(f))
                    self.assertEqual(s.solve([out]), value)
                    self.assertEqual(s.solve([neg(out)]), not value)

    def test_what_makes_no_sense_is_refused(self):
        f = CNF(3)
        enc = Encoder(f)
        for name, use in {
            "at most one": lambda: enc.at_most_one([0, 2], "nope"),
            "exactly one": lambda: enc.exactly_one([0, 2], "nope"),
            "at most k": lambda: enc.at_most_k([0, 2, 4], 1, "nope"),
            "at least k": lambda: enc.at_least_k([0, 2, 4], 2, "nope"),
            "weights": lambda: enc.pb_leq([1], [0, 2], 1),
        }.items():
            with self.subTest(name), self.assertRaises(ValueError):
                use()

    def test_a_tree_that_makes_no_sense_is_refused(self):
        """`xor` and `iff` ignored a third operand, `not` a second one."""
        f = CNF(3)
        enc = Encoder(f)
        for tree in ((), ("nand", 0, 2), ("not",), ("not", 0, 2), ("xor", 0, 2, 4),
                     ("or", 0, ("xor", 2)), ("and", 0, ("iff", 0, 2, 4)), ("imp", 0, 2, 4),
                     ("ite", 0, 2), ("ite", 0, 2, 4, 0)):
            for encode in (enc.tseitin, enc.assert_expr):
                with self.subTest(tree, encode=encode.__name__):
                    with self.assertRaisesRegex(ValueError, "operator|operands"):
                        encode(tree)
        self.assertEqual((f.nvars, f.clauses), (3, []))


class TestNegativeK(unittest.TestCase):
    """A sum of booleans is never negative. `at_most_k` took k < 0 for k = 0 and
    forced everything false, which answered SAT, though `amk_sequential` and
    `amk_totalizer` under it, and `at_least_k` on the far side, all knew better. A
    negative bound comes from arithmetic: `budget - used`, once it has gone over."""

    def _sat(self, f):
        s = Solver(f.nvars)
        return bool(s.add_cnf(f) and s.solve())

    def test_nothing_is_at_most_or_exactly_negative(self):
        for name in ("at_most_k", "exactly_k"):
            for method in AMK_METHODS + ("auto",):
                for n in (0, 1, 3):
                    with self.subTest(name=name, method=method, n=n):
                        f = CNF()
                        xs = [mk_lit(f.new_var()) for _ in range(n)]
                        getattr(Encoder(f), name)(xs, -1, method)
                        self.assertFalse(self._sat(f))

    def test_at_most_k_mirrors_at_least_k(self):
        """`at_least_k(lits, n + 1)` is `at_most_k(~lits, -1)`, says its docstring."""
        for n in (1, 3):
            f, g = CNF(), CNF()
            xs = [mk_lit(f.new_var()) for _ in range(n)]
            ys = [mk_lit(g.new_var()) for _ in range(n)]
            Encoder(f).at_least_k(xs, n + 1)
            Encoder(g).at_most_k([neg(y) for y in ys], -1)
            self.assertEqual(self._sat(f), self._sat(g))

    def test_through_the_model(self):
        from cdclkit.model import Model

        for method in ("auto", "sequential", "totalizer"):
            for name in ("at_most_k", "exactly_k"):
                with self.subTest(method=method, name=name):
                    m = Model()
                    getattr(m, name)([m.bool_var("x")], -1, method=method)
                    self.assertIsNone(m.solve())
        m = Model()
        m.at_most_k([], -1)
        self.assertIsNone(m.solve())

    def test_zero_still_means_none(self):
        f = CNF()
        xs = [mk_lit(f.new_var()) for _ in range(2)]
        Encoder(f).at_most_k(xs, 0)
        self.assertTrue(self._sat(f))


class TestOptimiserKeepsItsBest(unittest.TestCase):
    """`run()` started from no bound whatever `best` held, wrote `best`
    unconditionally, and compared lifetime iterations with a per-call limit. So a
    loop resuming after a budget was told a worse answer than it already had."""

    def _optimiser(self):
        s = Solver()
        x = mk_lit(s.new_var())
        return Optimiser(s, [neg(x)])

    def test_a_later_stopped_run_does_not_lose_the_best(self):
        opt = self._optimiser()
        self.assertEqual(opt.run()[0], 0)
        self.assertEqual(opt.run(max_iterations=1)[0], 0)
        self.assertEqual(opt.best[0], 0)

    def test_a_looser_target_does_not_lose_the_best(self):
        opt = self._optimiser()
        opt.run()
        self.assertEqual(opt.run(target=1)[0], 0)
        self.assertEqual(opt.best[0], 0)

    def test_max_iterations_is_per_call(self):
        s = Solver()
        xs = [mk_lit(s.new_var()) for _ in range(6)]
        s.add_clause([xs[0], xs[1]])
        opt = Optimiser(s, xs)
        first = opt.run(max_iterations=1)
        steps, last = [first[0]], first[0]
        while True:
            now = opt.run(max_iterations=1)[0]
            self.assertLessEqual(now, last)
            if now == last:
                break
            steps.append(now)
            last = now
        self.assertEqual(last, 1)
        self.assertEqual(opt.iterations, len(steps))

    def test_on_improve_means_improved(self):
        seen = []
        opt = self._optimiser()
        opt.run(on_improve=lambda n, m: seen.append(n))
        before = list(seen)
        opt.run(target=1, on_improve=lambda n, m: seen.append(n))
        self.assertEqual(seen, before)


class TestDomainsAreSets(unittest.TestCase):
    """`int_var` takes any iterable. The order ladder assumed it was ascending, and
    a repeated value got a literal of its own that `is_` could not see, so `x != 1`
    left `x = 1` standing through the second copy."""

    def _values(self, domain, build=None):
        from cdclkit.model import Model

        m = Model()
        x = m.int_var(domain, "x")
        if build is not None:
            m.add(build(x))
        return [s[x] for s in m.solutions(project=[x])]

    def test_ge_and_le_do_not_depend_on_domain_order(self):
        self.assertEqual(self._values([2, 1], lambda x: x.ge(2)), [2])
        self.assertEqual(self._values([2, 1], lambda x: x.le(1)), [1])

    def test_a_repeated_value_is_one_value(self):
        self.assertEqual(self._values([1, 1, 2], lambda x: x != 1), [2])
        self.assertEqual(self._values([1, 1]), [1])

    def test_every_comparison_on_every_order(self):
        domains = [list(p) for p in itertools.permutations([1, 3, 4, 7])]
        domains += [[3, 1, 3, 7, 1], [5], [5, 5], [-2, 3, -7]]
        for dom in domains:
            for t in range(-8, 10):
                cases = (("ge", lambda x: x.ge(t), lambda v: v >= t),
                         ("le", lambda x: x.le(t), lambda v: v <= t),
                         ("eq", lambda x: x == t, lambda v: v == t),
                         ("ne", lambda x: x != t, lambda v: v != t),
                         ("in", lambda x: x.in_([t, t + 1]), lambda v: v in (t, t + 1)))
                for label, build, spec in cases:
                    with self.subTest(dom=dom, t=t, op=label):
                        want = sorted(v for v in set(dom) if spec(v))
                        self.assertEqual(sorted(self._values(dom, build)), want)

    def test_two_variables_with_disordered_repeated_domains(self):
        from cdclkit.model import Model

        m = Model()
        x, y = m.int_var([3, 1, 3], "x"), m.int_var([2, 3, 1, 1], "y")
        m.add(x == y)
        got = sorted(s[x] for s in m.solutions(project=[x, y]))
        self.assertEqual(got, [1, 3])

        m = Model()
        x, y = m.int_var([2, 1, 2], "x"), m.int_var([1, 1, 2], "y")
        m.all_different([x, y])
        got = sorted((s[x], s[y]) for s in m.solutions(project=[x, y]))
        self.assertEqual(got, [(1, 2), (2, 1)])


class TestAModelTakesAnyIterable(unittest.TestCase):
    """`all_different` read its variables once for their values and once for their
    literals, so over a generator it added nothing."""

    BUILDS = {
        "all_different": lambda m, it: m.all_different(it(m.int_vars(3, range(3)))),
        "permutation": lambda m, it: m.all_different_permutation(it(m.int_vars(3, range(3)))),
        "add_clause": lambda m, it: m.add_clause(it(m.bool_vars(3))),
        "at_most_one": lambda m, it: m.at_most_one(it(m.bool_vars(3))),
        "exactly_one": lambda m, it: m.exactly_one(it(m.bool_vars(3))),
        "at_most_k": lambda m, it: m.at_most_k(it(m.bool_vars(4)), 2),
        "at_least_k": lambda m, it: m.at_least_k(it(m.bool_vars(4)), 2),
        "exactly_k": lambda m, it: m.exactly_k(it(m.bool_vars(4)), 2),
        "sum_leq": lambda m, it: m.sum_leq([3, 2, 1], it(m.bool_vars(3)), 3),
        "sum_geq": lambda m, it: m.sum_geq([3, 2, 1], it(m.bool_vars(3)), 3),
        "parity": lambda m, it: m.parity(it(m.bool_vars(3))),
        "domain": lambda m, it: m.int_var(it([3, 1, 2])).le(2),
        "domains": lambda m, it: m.all_different(m.int_vars(2, it([3, 1, 2]))),
        "in_": lambda m, it: m.add(m.int_var([3, 1, 2]).in_(it([1, 2]))),
    }

    def test_the_clauses_are_those_of_a_list(self):
        from cdclkit.model import Model

        for name, build in self.BUILDS.items():
            with self.subTest(name):
                once, again = Model(), Model()
                build(once, iter)
                build(again, list)
                self.assertGreater(len(again.cnf.clauses), 0)
                self.assertEqual(once.cnf.clauses, again.cnf.clauses)

    def test_a_permutation_also_takes_every_value(self):
        from cdclkit.model import Model

        clauses = {}
        for name in ("all_different", "permutation"):
            m = Model()
            self.BUILDS[name](m, list)
            clauses[name] = {tuple(sorted(c)) for c in m.cnf.clauses}
        self.assertLess(clauses["all_different"], clauses["permutation"])
        self.assertEqual(clauses["permutation"] - clauses["all_different"],
                         {tuple(2 * (3 * x + v) for x in range(3)) for v in range(3)})

    def test_a_permutation_with_values_to_spare_need_not_take_them(self):
        from cdclkit.model import Model

        m = Model()
        xs = m.int_vars(2, range(3))
        m.all_different_permutation(xs)
        self.assertEqual({tuple(s[x] for x in xs) for s in m.solutions(project=xs)},
                         set(itertools.permutations(range(3), 2)))


class TestOptimiserReportsProgress(unittest.TestCase):
    def test_every_improvement_then_the_optimum(self):
        for minimise in (True, False):
            for assumption_based in (True, False):
                with self.subTest(minimise=minimise, assumption_based=assumption_based):
                    s = Solver(6)
                    at_most_k(s, [2 * v for v in range(6)], 4)
                    at_least_k(s, [2 * v for v in range(6)], 2)
                    seen = []
                    best = optimise(s, [2 * v for v in range(6)], minimise=minimise,
                                    assumption_based=assumption_based,
                                    on_improve=lambda n, model: seen.append((n, sum(model[:6]))))
                    self.assertEqual(best[0], 2 if minimise else 4)
                    self.assertEqual(seen[-1][0], best[0])
                    self.assertEqual([n for n, _ in seen], [count for _, count in seen])
                    values = [n for n, _ in seen]
                    self.assertEqual(values, sorted(set(values), reverse=minimise))


class TestOptimiserNoSoftLiterals(unittest.TestCase):
    """The count over no literals is 0, and 0 <= -1 is false, but with no totalizer
    the bound was simply dropped."""

    def test_a_negative_bound_is_impossible(self):
        self.assertIsNone(Optimiser(Solver(), []).solve_with_bound(-1))
        self.assertIsNone(Optimiser(Solver(), []).run(target=-1))

    def test_any_other_bound_holds(self):
        self.assertEqual(Optimiser(Solver(), []).solve_with_bound(0), [])
        self.assertEqual(Optimiser(Solver(), []).run(), (0, []))

