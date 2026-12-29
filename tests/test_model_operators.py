# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
"""Combining the modelling layer's constraints with Python's operators.

`x == 2` on an `IntVar` used to be an int, the number of its literal, so
`(x == 2) & (y == 2)` was Python's `&` of two numbers, taken for a literal: that
of `x == 1` when both range over 1 to 3. The model solved, and the answer was
wrong. Every expression here is checked against the same expression on plain
values, over every assignment.
"""

from __future__ import annotations

import itertools
import operator
import random
import unittest

from cdclkit.encodings import optimise
from cdclkit.model import BoolVar, Model
from dratify.lits import mk_lit, neg

from tests.util import fuzz_cases, fuzz_seed

DOM = (1, 2, 3)


def allowed(build):
    """The (a, x, y) that a model holding only `build(a, x, y)` allows."""
    m = Model()
    a, x, y = m.bool_var("a"), m.int_var(DOM, "x"), m.int_var(DOM, "y")
    m.add(build(a, x, y))
    return {(s[a], s[x], s[y]) for s in m.solutions(project=[a, x, y])}


def expected(holds):
    return {v for v in itertools.product((False, True), DOM, DOM) if holds(*v)}


class TestConstraintsCombine(unittest.TestCase):
    """The operators mean the same on every constraint, whatever built it."""

    CASES = [
        ("and", lambda a, x, y: (x == 2) & (y == 2), lambda a, x, y: x == 2 and y == 2),
        ("or", lambda a, x, y: (x == 3) | (y == 1), lambda a, x, y: x == 3 or y == 1),
        ("xor", lambda a, x, y: (x == 3) ^ (y == 1), lambda a, x, y: (x == 3) != (y == 1)),
        ("implies", lambda a, x, y: (x == 3) >> (y == 1), lambda a, x, y: x != 3 or y == 1),
        ("iff", lambda a, x, y: (x == 3).iff(y == 1), lambda a, x, y: (x == 3) == (y == 1)),
        ("not", lambda a, x, y: ~(x == 3), lambda a, x, y: x != 3),
        ("equal", lambda a, x, y: (x == 3) == (y == 1), lambda a, x, y: (x == 3) == (y == 1)),
        ("differ", lambda a, x, y: (x == 3) != (y == 1), lambda a, x, y: (x == 3) != (y == 1)),
        ("!= first", lambda a, x, y: (x != 3) & (y != 1), lambda a, x, y: x != 3 and y != 1),
        ("in_ first", lambda a, x, y: x.in_([1, 2]) & (y == 1), lambda a, x, y: x != 3 and y == 1),
        ("is_ first", lambda a, x, y: x.is_(2) & y.is_(2), lambda a, x, y: x == y == 2),
        ("bounds", lambda a, x, y: x.ge(2) & y.le(1), lambda a, x, y: x >= 2 and y <= 1),
        ("either bound", lambda a, x, y: x.le(1) | y.ge(3), lambda a, x, y: x <= 1 or y >= 3),
        ("not a bound", lambda a, x, y: ~x.ge(2) ^ y.le(2), lambda a, x, y: (x < 2) != (y <= 2)),
        ("bounds past the domain", lambda a, x, y: (x.ge(0) & y.le(9)) >> (x.le(0) | y.ge(4)),
         lambda a, x, y: False),
        ("two variables first", lambda a, x, y: (x == y) & (x == 2), lambda a, x, y: x == y == 2),
        ("boolean first", lambda a, x, y: a & (x == 2), lambda a, x, y: a and x == 2),
        ("boolean last", lambda a, x, y: (x == 2) & a, lambda a, x, y: a and x == 2),
        ("boolean equals", lambda a, x, y: a == (x == 2), lambda a, x, y: a == (x == 2)),
        ("tree first", lambda a, x, y: (a | (x == 1)) & (y == 2),
         lambda a, x, y: (a or x == 1) and y == 2),
        ("trees on both sides", lambda a, x, y: (a & (x == 1)) | (~a & (y == 2)),
         lambda a, x, y: x == 1 if a else y == 2),
        ("trees compared", lambda a, x, y: (a & (x == 1)) == (a | (y == 2)),
         lambda a, x, y: (a and x == 1) == (a or y == 2)),
        ("trees differ", lambda a, x, y: (a & (x == 1)) != (a | (y == 2)),
         lambda a, x, y: (a and x == 1) != (a or y == 2)),
        ("not a tree", lambda a, x, y: ~(a | (x == 1)), lambda a, x, y: not a and x != 1),
        ("written as a tuple", lambda a, x, y: ("and", x == 3, ("or", a, y == 1)),
         lambda a, x, y: x == 3 and (a or y == 1)),
    ]

    def test_each_operator(self):
        for name, build, holds in self.CASES:
            with self.subTest(name):
                self.assertEqual(allowed(build), expected(holds))

    def test_a_python_bool_on_either_side_is_a_constant(self):
        cases = [
            (lambda a, x, y: True & (x == 3), lambda a, x, y: x == 3),
            (lambda a, x, y: False & (x == 3), lambda a, x, y: False),
            (lambda a, x, y: True | (x == 3), lambda a, x, y: True),
            (lambda a, x, y: False | (x == 3), lambda a, x, y: x == 3),
            (lambda a, x, y: True ^ (x == 3), lambda a, x, y: x != 3),
            (lambda a, x, y: False >> (x == 3), lambda a, x, y: True),
            (lambda a, x, y: (x == 3) & True, lambda a, x, y: x == 3),
            (lambda a, x, y: (x == 3) >> False, lambda a, x, y: x != 3),
            (lambda a, x, y: True & a, lambda a, x, y: a),
            (lambda a, x, y: False | (a & (x == 3)), lambda a, x, y: a and x == 3),
        ]
        for i, (build, holds) in enumerate(cases):
            with self.subTest(i=i):
                self.assertEqual(allowed(build), expected(holds))

    def test_random_trees(self):
        base = fuzz_seed(20261228)
        for i in range(fuzz_cases(150)):
            with self.subTest(seed=base + i):
                build, holds = _random_tree(random.Random(base + i), 3)
                self.assertEqual(allowed(build), expected(holds))


def _random_tree(rng, depth):
    """An expression over (a, x, y), and what it means on plain values."""
    if depth == 0 or rng.random() < 0.15:
        c, vals = rng.choice(DOM), rng.sample(DOM, 2)
        return rng.choice([
            (lambda a, x, y: a, lambda a, x, y: a),
            (lambda a, x, y: x == c, lambda a, x, y: x == c),
            (lambda a, x, y: y == c, lambda a, x, y: y == c),
            (lambda a, x, y: y != c, lambda a, x, y: y != c),
            (lambda a, x, y: x.is_(c), lambda a, x, y: x == c),
            (lambda a, x, y: x.ge(c), lambda a, x, y: x >= c),
            (lambda a, x, y: y.le(c), lambda a, x, y: y <= c),
            (lambda a, x, y: x.in_(vals), lambda a, x, y: x in vals),
            (lambda a, x, y: x == y, lambda a, x, y: x == y),
            (lambda a, x, y: x != y, lambda a, x, y: x != y),
        ])
    lb, lh = _random_tree(rng, depth - 1)
    rb, rh = _random_tree(rng, depth - 1)
    return rng.choice([
        (lambda *v: lb(*v) & rb(*v), lambda *v: lh(*v) and rh(*v)),
        (lambda *v: lb(*v) | rb(*v), lambda *v: lh(*v) or rh(*v)),
        (lambda *v: lb(*v) ^ rb(*v), lambda *v: lh(*v) != rh(*v)),
        (lambda *v: lb(*v) >> rb(*v), lambda *v: not lh(*v) or rh(*v)),
        (lambda *v: lb(*v).iff(rb(*v)), lambda *v: lh(*v) == rh(*v)),
        (lambda *v: lb(*v) == rb(*v), lambda *v: lh(*v) == rh(*v)),
        (lambda *v: lb(*v) != rb(*v), lambda *v: lh(*v) != rh(*v)),
        (lambda *v: ~lb(*v), lambda *v: not lh(*v)),
    ])


class TestWhatPythonWouldAnswerIsRefused(unittest.TestCase):
    """Where Python answers for itself, the model never sees the constraint."""

    def setUp(self):
        m = Model()
        self.a, self.b = m.bool_var("a"), m.bool_var("b")
        self.x, self.y, self.z = m.int_vars(3, DOM)

    def _refused(self, **cases):
        for name, build in cases.items():
            with self.subTest(name), self.assertRaises(TypeError):
                build()

    def test_no_constraint_has_a_truth_value(self):
        """`p and q` is `q` when `p` is truthy, so `p` was dropped in silence."""
        a, b, x, y = self.a, self.b, self.x, self.y
        for name, p in {
            "x == 3": x == 3, "x != 3": x != 3, "x == y": x == y, "x != y": x != y,
            "is_": x.is_(3), "ge": x.ge(2), "le": x.le(2), "le all": x.le(3), "ge none": x.ge(4),
            "in_": x.in_([1]), "a & b": a & b, "a | b": a | b, "a ^ b": a ^ b,
            "a >> b": a >> b, "iff": a.iff(b), "~(a & b)": ~(a & b), "a == b": a == b,
            # their literals are 0 and 1, which are False and True to Python
            "a == False": a == False, "~a == True": ~a == True,  # noqa: E712
            "a tree and itself": (a & b) == (a & b), "a != a": a != a,
        }.items():
            with self.subTest(name):
                with self.assertRaises(TypeError):
                    p and (y == 1)
                with self.assertRaises(TypeError):
                    p or (y == 1)
                with self.assertRaises(TypeError):
                    not p

    def test_a_chained_comparison_is_refused(self):
        """Python reads `x == y == z` as `(x == y) and (y == z)`."""
        x, y, z = self.x, self.y, self.z
        self._refused(variables=lambda: x == y == z, constant=lambda: x == y == 2,
                      differ=lambda: x != y != z)

    def test_constraints_are_not_numbers(self):
        """`sum(...) <= 1` added up literal numbers and compared them."""
        a, x, y = self.a, self.x, self.y
        self._refused(
            sum=lambda: sum([x == 1, y == 1]) <= 1,
            plus=lambda: (x == 1) + (y == 1),
            times=lambda: 2 * (x == 1),
            minus=lambda: -(x == 1),
            order=lambda: (x == 1) <= (y == 1),
            bounds=lambda: x.ge(2) + y.ge(2),
            trees_plus=lambda: (a & (x == 1)) + (a & (y == 1)),
            trees_times=lambda: 2 * (a & (x == 1)),
            trees_order=lambda: (a & (x == 1)) <= (a & (y == 1)),
        )

    def test_literal_arithmetic_is_for_literals(self):
        """On a literal, `^ 1` is `neg`, `>> 1` is its variable and `& 1` its sign. Here
        the 1 would be read as a literal, and `x.is_(3) >> 1 in used` would be False."""
        a, x = self.a, self.x
        for name, c in {"variable": a, "comparison": x == 3, "is_": x.is_(3),
                        "bound": x.ge(2), "tree": a & (x == 3)}.items():
            with self.subTest(name):
                self._refused(neg=lambda: neg(c), variable=lambda: c >> 1,
                              sign=lambda: c & 1, negative=lambda: c | 1)
        self.assertEqual(neg(a.lit), (~a).lit)

    def test_the_literal_1_can_be_wrapped(self):
        """It is "not" the model's first variable, so `b >> neg(first)` is refused as
        well, and the message says how to write it."""
        m = Model()
        first, b = m.new_lit("first"), m.bool_var("b")
        with self.assertRaisesRegex(TypeError, r"BoolVar\(model, 1\)"):
            b >> neg(first)
        m.add(b >> BoolVar(m, neg(first)))
        self.assertEqual({(s[first], s[b]) for s in m.solutions()},
                         {(False, False), (False, True), (True, False)})

    def test_any_other_raw_literal_on_the_right_is_taken(self):
        a, b, x = self.a, self.b, self.x
        for c, l in ((b, b.lit), (~b, neg(b.lit)), (a, 0), (x == 3, (x == 3).lit)):
            for op in (operator.and_, operator.or_, operator.xor, operator.rshift):
                with self.subTest(op=op.__name__, literal=l):
                    self.assertEqual(tuple(op(x == 1, l)), tuple(op(x == 1, c)))

    def test_an_int_on_the_left_is_refused(self):
        """In `a == 1 & b` Python computes `1 & b` first, and 1 is a literal."""
        a, b = self.a, self.b
        self._refused(and_=lambda: 1 & a, or_=lambda: 0 | a, xor=lambda: 1 ^ a,
                      implies=lambda: 1 >> a, tree=lambda: 1 & (a | b),
                      precedence=lambda: a == 1 & b)

    def test_a_variable_does_not_equal_a_constraint(self):
        x, y = self.x, self.y
        self._refused(comparison=lambda: x == (y == 1), tree=lambda: x == (y != 1))

    def test_only_values_are_in_a_set_of_values(self):
        """`x.in_([y])` was false for every `x` and `y`."""
        x, y = self.x, self.y
        self._refused(variable=lambda: x.in_([1, y]), comparison=lambda: x.in_([y == 1, 2]),
                      tree=lambda: x.in_([y != self.z]))


class TestReadingASolution(unittest.TestCase):
    """It is a list of values, and Python takes an index from either end."""

    def setUp(self):
        self.model = Model()
        self.a, self.b = self.model.bool_vars(2)
        self.model.add(self.a & ~self.b)
        self.solution = self.model.solve()

    def test_a_signed_literal_is_refused(self):
        a, b, s = self.a, self.b, self.solution
        self.assertEqual([s[a], s[~a], s[b.lit], s[neg(b.lit)]], [True, False, False, True])
        for signed in (-1, -2, -9):
            with self.assertRaisesRegex(ValueError, "from_dimacs"):
                s[signed]

    def test_a_variable_made_later_has_no_value(self):
        later = [self.model.bool_var("c"), self.model.int_var(range(3), "n"), mk_lit(9)]
        for var in later:
            with self.assertRaisesRegex(KeyError, "made later"):
                self.solution[var]


class TestAComparisonIsALiteralToo(unittest.TestCase):
    """Wherever a `BoolVar` or a literal goes, `x == 3` goes, and so does `x.ge(3)`."""

    def setUp(self):
        self.m = m = Model()
        self.x, self.y = m.int_var(DOM, "x"), m.int_var(DOM, "y")

    def _pairs(self):
        return {(s[self.x], s[self.y])
                for s in self.m.solutions(project=[self.x, self.y])}

    def test_in_a_clause(self):
        self.m.add_clause([self.x.ge(3), self.y == 1])
        self.assertEqual(self._pairs(), {(x, y) for x in DOM for y in DOM if x == 3 or y == 1})

    def test_in_a_cardinality_constraint(self):
        self.m.exactly_one([self.x == 1, self.x.is_(2), self.y.le(1)])
        self.assertEqual(self._pairs(),
                         {(x, y) for x in DOM for y in DOM if (x < 3) + (y == 1) == 1})

    def test_in_a_weighted_sum(self):
        self.m.sum_geq([2, 1], [self.x.ge(3), self.y == 1], 3)
        self.assertEqual(self._pairs(), {(3, 1)})

    def test_as_an_assumption(self):
        self.m.add(self.x == self.y)
        self.assertEqual(self.m.solve(assumptions=[self.x == 3])[self.y], 3)
        self.assertIsNone(self.m.solve(assumptions=[self.x == 3, self.y == 1]))
        self.assertIsNone(self.m.solve(assumptions=[self.x.ge(3), self.y.le(2)]))

    def test_read_back_from_a_solution(self):
        self.m.add(self.x == 3)
        sol = self.m.solve()
        self.assertTrue(sol[self.x == 3])
        self.assertFalse(sol[self.x == 1])

    def test_a_bound_read_back_from_a_solution(self):
        low, high = self.x.ge(2), self.x.le(2)
        self.m.add(self.x == 3)
        sol = self.m.solve()
        self.assertEqual((sol[low], sol[high]), (True, False))

    def test_looking_one_up_is_right_or_refused(self):
        """`x.is_(3) in set(solver.conflict)` compared ints. With a hash of its own a
        BoolVar would never be found there, and nothing would say so."""
        b = self.x.is_(3)
        self.assertNotIn(b, {self.x.is_(1).lit, self.y.is_(3).lit})
        for where in ({b.lit}, {b.lit: 0}, [b.lit], [self.x.is_(1), b]):
            with self.subTest(where=where), self.assertRaises(TypeError):
                b in where

    def test_a_set_or_a_dict_finds_the_same_comparison(self):
        """`x == 3` is a new object each time, and was the same int."""
        x = self.x
        value = {x == v: v for v in DOM}
        self.assertEqual([value[x == v] for v in DOM], list(DOM))
        self.assertEqual(value[~(x != 3)], 3)
        self.assertNotIn(x != 3, value)
        self.assertEqual(len({x == 3, x.is_(3), ~~(x == 3), x == 2}), 2)

    def test_a_constraint_equal_to_itself_is_true(self):
        """That is what a set asks, and it is also the right answer in a chain."""
        x, y = self.x, self.y
        self.assertTrue(x.is_(3) == x.is_(3))
        self.m.add(x.is_(3) == x.is_(3) == y.is_(2))
        self.m.add((x.is_(1) == x.is_(1)) & ~(y == 3))
        self.assertEqual(self._pairs(), {(a, b) for a in DOM for b in DOM
                                         if (a == 3) == (b == 2) and b != 3})
        with self.assertRaises(TypeError):
            bool(x.is_(3) == x.is_(1))

    def test_two_models_do_not_mix_in_a_comparison(self):
        """Their literals are the same numbers, so `==` would hold between strangers."""
        a, b = Model().bool_var("a"), Model().bool_var("b")
        for ask in (lambda: a == b, lambda: a != b, lambda: {a: 1, b: 2}, lambda: {a, b}):
            with self.assertRaisesRegex(TypeError, "two models"):
                ask()

    def test_in_an_encoder(self):
        self.m.enc.assert_expr(("or", self.x.ge(3), ("not", self.y.is_(1))))
        self.m.enc.implies(self.x.ge(3), self.y == 2)
        self.assertEqual(self._pairs(), {(x, y) for x in DOM for y in DOM
                                         if (y == 2 if x == 3 else y != 1)})

    def test_in_a_weighted_sum_and_a_parity(self):
        x, y = self.x, self.y
        for name, add, holds in (
            ("sum_leq", lambda: self.m.sum_leq([2, 3], [x.ge(2), y == 1], 4),
             lambda a, b: 2 * (a >= 2) + 3 * (b == 1) <= 4),
            ("sum_geq", lambda: self.m.sum_geq([2, 3], [x.ge(2), y == 1], 3),
             lambda a, b: 2 * (a >= 2) + 3 * (b == 1) >= 3),
            ("odd", lambda: self.m.parity([x.ge(2), (y == 1).lit]),
             lambda a, b: (a >= 2) != (b == 1)),
            ("even", lambda: self.m.parity([x.ge(2), y == 1], odd=False),
             lambda a, b: (a >= 2) == (b == 1)),
        ):
            with self.subTest(name):
                self.setUp()
                x, y = self.x, self.y
                add()
                self.assertEqual(self._pairs(), {(a, b) for a in DOM for b in DOM if holds(a, b)})
        self.assertRaises(TypeError, self.m.sum_leq, [1], ["x"], 1)

    def test_read_back_from_a_solution(self):
        self.m.add(self.x == 3)
        s = self.m.solve()
        self.assertEqual((s[self.x], s.value(self.x)), (3, 3))
        self.assertEqual((s[self.x == 3], s[(self.x == 3).lit], s[~(self.x == 3)]),
                         (True, True, False))
        self.assertRaises(TypeError, lambda: s["x"])

    def test_as_a_solver_assumption(self):
        self.m.add(self.x == self.y)
        high = self.y.ge(3)
        s = self.m.build_solver()
        self.assertTrue(s.solve([self.x.is_(3), high]))
        self.assertFalse(s.solve([self.x.is_(1), high]))

    def test_as_soft_literals(self):
        """The model has no optimiser of its own, so this is how one is used."""
        self.m.add((self.x == 3) | (self.y == 3))
        soft = [self.x.ge(2), self.x.is_(3), self.y.ge(2), self.y == 3]
        for minimise, best in ((True, 2), (False, 4)):
            for assumption_based in (True, False):
                with self.subTest(minimise=minimise, assumption_based=assumption_based):
                    got = optimise(self.m.build_solver(), soft, minimise=minimise,
                                   assumption_based=assumption_based)
                    self.assertEqual(got[0], best)

    def test_not_straight_into_a_formula(self):
        """`CNF.add` and `Solver.add_clause` take literals, and say how to get one."""
        for target in (self.m.cnf.add, self.m.build_solver().add_clause):
            with self.assertRaisesRegex(TypeError, r"\.lit"):
                target([self.x.ge(2)])
        self.m.cnf.add([self.x.ge(2).lit])
        self.assertEqual({x for x, _ in self._pairs()}, {2, 3})


if __name__ == "__main__":
    unittest.main()
