# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
"""Integration: the CLI and the example scripts, run for real.

Unit tests can pass while the thing a user actually types is broken, so this
file drives the command line through `main(argv)` and executes every example
script end to end, asserting on exit codes and on the substance of the output.
"""

from __future__ import annotations

import contextlib
import io
import os
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from cdclkit.cli import (EXIT_BAD_PROOF, EXIT_ERROR, EXIT_SAT, EXIT_UNKNOWN,
                       EXIT_UNSAT, main)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def run_cli(*argv) -> tuple[int, str]:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        code = main(list(argv))
    return code, buf.getvalue()


class TestCLI(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.mkdtemp(prefix="cdclkit-test-")
        # registered before anything else can fail, so it runs either way
        cls.addClassCleanup(shutil.rmtree, cls.tmp, ignore_errors=True)
        cls.php = os.path.join(cls.tmp, "php.cnf")
        cls.queens = os.path.join(cls.tmp, "queens.cnf")
        cls.rand = os.path.join(cls.tmp, "rand.cnf")
        run_cli("gen", "php", "-n", "5", "--out", cls.php)
        run_cli("gen", "queens", "-n", "12", "--out", cls.queens)
        run_cli("gen", "random", "-n", "60", "--seed", "3", "--out", cls.rand)

    def test_generators_write_valid_dimacs(self):
        from dratify.cnf import parse_dimacs_file

        for path in (self.php, self.queens, self.rand):
            f = parse_dimacs_file(path, strict=True)
            self.assertGreater(f.nclauses, 0)

    def test_solve_unsat_exit_code_and_self_check(self):
        code, out = run_cli("solve", self.php, "--self-check", "--no-model")
        self.assertEqual(code, EXIT_UNSAT)
        self.assertIn("s UNSATISFIABLE", out)
        self.assertIn("s VERIFIED", out)

    def test_solve_sat_exit_code_and_model_check(self):
        code, out = run_cli("solve", self.queens, "--check-model")
        self.assertEqual(code, EXIT_SAT)
        self.assertIn("s SATISFIABLE", out)
        self.assertIn("model verified", out)
        self.assertIn("\nv ", out)

    def test_solve_with_preprocessing(self):
        code, out = run_cli("solve", self.rand, "--preprocess", "--check-model", "--no-model")
        self.assertIn(code, (EXIT_SAT, EXIT_UNSAT))
        self.assertIn("preprocess", out)

    def test_proof_file_round_trip_through_the_checker(self):
        proof = os.path.join(self.tmp, "php.drat")
        code, _ = run_cli("solve", self.php, "--proof", proof, "--no-model")
        self.assertEqual(code, EXIT_UNSAT)
        self.assertTrue(os.path.getsize(proof) > 0)
        code, out = run_cli("check", self.php, proof)
        self.assertEqual(code, EXIT_UNSAT)
        self.assertIn("s VERIFIED", out)

    def test_a_proof_file_is_written_with_a_self_check_too(self):
        """--self-check kept the proof in memory, and --proof was forgotten."""
        def solve(name, *flags):
            path = os.path.join(self.tmp, name)
            code, out = run_cli("solve", self.php, "--proof", path, "--no-model", *flags)
            self.assertEqual(code, EXIT_UNSAT)
            self.assertIn(f"c proof written to {path}", out)
            with open(path, encoding="ascii") as fh:
                return path, fh.read(), out

        for i, route in enumerate(((), ("--preprocess",), ("--adaptive",))):
            with self.subTest(route=route):
                _, alone, _ = solve(f"alone{i}.drat", *route)
                _, both, out = solve(f"both{i}.drat", "--self-check", *route)
                self.assertIn("s VERIFIED", out)
                self.assertEqual(both, alone)
        with self.subTest(route="-j 2"):    # whichever worker wins
            path, _, out = solve("both-j.drat", "--self-check", "-j", "2")
            self.assertIn("s VERIFIED", out)
            self.assertEqual(run_cli("check", self.php, path)[0], EXIT_UNSAT)

    def write(self, name, text):
        path = os.path.join(self.tmp, name)
        with open(path, "w", encoding="ascii") as fh:
            fh.write(text)
        return path

    def read(self, path):
        with open(path, encoding="ascii") as fh:
            return fh.read()

    def test_check_writes_an_lrat_certificate(self):
        """Clauses go by their place in the file, where the first is a tautology and
        the second repeats a literal, neither of which the parser keeps."""
        cnf = self.write("four.cnf", "p cnf 2 5\n1 -1 0\n1 2 1 0\n1 -2 0\n-1 2 0\n-1 -2 0\n")
        proof = self.write("four.drat", "1 0\n0\n")
        lrat = os.path.join(self.tmp, "four.lrat")
        code, out = run_cli("check", cnf, proof, "--lrat", lrat)
        self.assertEqual(code, EXIT_UNSAT)
        self.assertIn(f"c LRAT certificate written to {lrat}", out)
        self.assertEqual(self.read(lrat), "6 1 2 0 2 0\n6 d 1 2 0\n"
                                          "7 1 0 6 3 0\n8 0 7 4 5 0\n")

    def test_a_certificate_of_a_rejected_proof_is_called_incomplete(self):
        cnf = self.write("two.cnf", "p cnf 2 2\n1 2 0\n1 -2 0\n")
        proof = self.write("two.drat", "1 0\n-1 0\n0\n")
        lrat = os.path.join(self.tmp, "two.lrat")
        code, out = run_cli("check", cnf, proof, "--lrat", lrat)
        self.assertEqual(code, EXIT_BAD_PROOF)
        self.assertNotIn("certificate written", out)
        self.assertIn(f"c LRAT certificate in {lrat} is incomplete", out)
        self.assertEqual(self.read(lrat), "3 1 0 1 2 0\n")

    def test_solve_writes_an_lrat_certificate_on_every_route(self):
        from dratify import check_proof, parse_dimacs_file

        cnf = self.write("taut.cnf", self.read(self.php).replace(
            "p cnf 30 81\n", "p cnf 30 82\n1 -1 0\n"))
        self.assertIn("\n1 -1 0\n", self.read(cnf))
        for i, route in enumerate(((), ("--preprocess",), ("--adaptive",), ("-j", "2"))):
            with self.subTest(route=route):
                drat, lrat = (os.path.join(self.tmp, f"route{i}.{x}") for x in ("drat", "lrat"))
                code, out = run_cli("solve", cnf, "--proof", drat, "--lrat", lrat,
                                    "--no-model", *route)
                self.assertEqual(code, EXIT_UNSAT)
                self.assertIn("s VERIFIED", out)
                self.assertIn(f"c LRAT certificate written to {lrat}", out)
                want = io.StringIO()
                check_proof(parse_dimacs_file(cnf), self.read(drat), lrat=want)
                self.assertEqual(self.read(lrat), want.getvalue())

    def test_a_certificate_implies_a_self_check(self):
        lrat = os.path.join(self.tmp, "sat.lrat")
        code, out = run_cli("solve", self.queens, "--lrat", lrat, "--no-model")
        self.assertEqual(code, EXIT_SAT)
        self.assertIn("c model verified against the input formula", out)
        self.assertFalse(os.path.exists(lrat), "a satisfiable formula has no refutation")

    def test_checker_rejects_a_corrupted_proof_file(self):
        proof = os.path.join(self.tmp, "php2.drat")
        run_cli("solve", self.php, "--proof", proof, "--no-model")
        with open(proof, "r", encoding="ascii") as fh:
            lines = fh.read().splitlines()
        bad = os.path.join(self.tmp, "bad.drat")
        with open(bad, "w", encoding="ascii") as fh:
            fh.write("1 2 3 4 5 6 7 8 9 10 0\n")  # not implied by the formula
            fh.write("\n".join(lines[:-1]) + "\n")
            fh.write("0\n")
        code, out = run_cli("check", self.php, bad)
        # either the bogus clause is rejected outright, or the proof still
        # verifies because the bogus line happened to be implied -- but a proof
        # that verifies must say so, and one that does not must exit 30
        self.assertIn(code, (EXIT_UNSAT, EXIT_BAD_PROOF))
        if code == EXIT_BAD_PROOF:
            self.assertIn("s NOT VERIFIED", out)

    def test_budget_reports_unknown(self):
        big = os.path.join(self.tmp, "php9.cnf")
        run_cli("gen", "php", "-n", "9", "--out", big)
        code, out = run_cli("solve", big, "--conflicts", "10", "--no-model")
        self.assertEqual(code, EXIT_UNKNOWN)
        self.assertIn("s UNKNOWN", out)

    def test_count_command(self):
        cnf = os.path.join(self.tmp, "tiny.cnf")
        with open(cnf, "w", encoding="ascii") as fh:
            fh.write("p cnf 3 1\n1 2 3 0\n")
        code, out = run_cli("count", cnf)
        self.assertEqual(code, EXIT_SAT)
        self.assertIn("models found: 7", out)

    def test_opt_command(self):
        cnf = os.path.join(self.tmp, "opt.cnf")
        with open(cnf, "w", encoding="ascii") as fh:
            fh.write("p cnf 4 2\n1 2 0\n3 4 0\n")
        code, out = run_cli("opt", cnf)
        self.assertEqual(code, EXIT_SAT)
        self.assertIn("optimum: 2", out)

    def test_opt_progress_ends_at_the_optimum(self):
        """`--maximise` printed the number of false literals: 4, 3, 2, 1, then 3."""
        cnf = os.path.join(self.tmp, "opt.cnf")
        with open(cnf, "w", encoding="ascii") as fh:
            fh.write("p cnf 4 2\n-1 -2 0\n3 4 0\n")
        for flags, best in (([], 1), (["--maximise"], 3)):
            with self.subTest(flags=flags):
                code, out = run_cli("opt", cnf, *flags)
                self.assertEqual(code, EXIT_SAT)
                seen = [int(line.split()[-1]) for line in out.splitlines()
                        if line.startswith(("c improved to", "c optimum:"))]
                self.assertEqual(seen[-2:], [best, best])
                self.assertEqual(seen[:-1], sorted(seen[:-1], reverse=not flags))

    def test_mus_command(self):
        cnf = os.path.join(self.tmp, "broken.cnf")
        with open(cnf, "w", encoding="ascii") as fh:
            fh.write("p cnf 4 5\n1 0\n-1 0\n2 3 0\n4 0\n-4 2 0\n")
        for method in ("deletion", "quickxplain", "core"):
            with self.subTest(method=method):
                code, out = run_cli("mus", cnf, "--method", method, "--verify")
                self.assertEqual(code, EXIT_UNSAT)
                self.assertIn("clause 0: 1 0", out)
                self.assertIn("clause 1: -1 0", out)
        code, out = run_cli("mus", self.queens, "--method", "deletion")
        self.assertEqual(code, EXIT_SAT)
        self.assertIn("nothing to explain", out)

    def test_prep_and_stats_commands(self):
        out_file = os.path.join(self.tmp, "reduced.cnf")
        code, out = run_cli("prep", self.rand, "--out", out_file)
        self.assertEqual(code, EXIT_UNKNOWN)
        self.assertTrue(os.path.exists(out_file))
        code, out = run_cli("stats", self.rand)
        self.assertEqual(code, EXIT_UNKNOWN)
        self.assertIn("clauses", out)

    def test_bad_input_reports_an_error_rather_than_a_traceback(self):
        """A user's typo must not look like a crash.

        The DIMACS parser raises with a line number and the offending token,
        which is the useful half of a traceback. The other half is our call
        stack, which says nothing about their file and reads like the tool
        broke rather than the input being wrong.
        """
        cases = {
            "junk.cnf": "not a dimacs file at all\n",
            "badtok.cnf": "p cnf 3 1\n1 2 x 0\n",
            "badhdr.cnf": "p cnf notanumber 1\n1 0\n",
        }
        for name, text in cases.items():
            with self.subTest(case=name):
                path = os.path.join(self.tmp, name)
                with open(path, "w", encoding="ascii") as fh:
                    fh.write(text)
                err = io.StringIO()
                with contextlib.redirect_stderr(err):
                    code = main(["solve", path])
                self.assertEqual(code, EXIT_ERROR)
                msg = err.getvalue()
                self.assertIn("c error:", msg)
                self.assertNotIn("Traceback", msg)

    def test_a_directory_is_an_error_not_a_crash(self):
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            code = main(["solve", self.tmp])
        self.assertEqual(code, EXIT_ERROR)
        self.assertIn("c error:", err.getvalue())

    def test_a_binary_file_is_an_error_not_a_crash(self):
        path = os.path.join(self.tmp, "binary.cnf")
        with open(path, "wb") as fh:
            fh.write(bytes(range(256)) * 4)
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            code = main(["solve", path])
        self.assertEqual(code, EXIT_ERROR)
        self.assertNotIn("Traceback", err.getvalue())

    def test_version_reports_the_version_and_the_engine(self):
        """Also answers "was the accelerator actually loaded", which is the
        question people forget to ask when a timing looks wrong."""
        import cdclkit

        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            with self.assertRaises(SystemExit) as cm:
                main(["--version"])
        self.assertEqual(cm.exception.code, 0)
        text = out.getvalue()
        self.assertIn(cdclkit.__version__, text)
        self.assertIn("native engine:", text)

    def test_every_generator_kind_produces_a_solvable_instance(self):
        """`gen` is how most people will first produce input, and `parity` in
        particular exists to demonstrate a weakness -- it should still be
        generated correctly."""
        from dratify.cnf import parse_dimacs_file

        for kind, n in (("php", 4), ("random", 30), ("queens", 6), ("parity", 6)):
            with self.subTest(kind=kind):
                path = os.path.join(self.tmp, f"gen-{kind}.cnf")
                code, out = run_cli("gen", kind, "-n", str(n), "--out", path)
                self.assertEqual(code, EXIT_UNKNOWN)
                f = parse_dimacs_file(path, strict=True)
                self.assertGreater(f.nclauses, 0)
                code, _ = run_cli("solve", path, "--no-model")
                self.assertIn(code, (EXIT_SAT, EXIT_UNSAT))

    def test_gen_writes_to_stdout_when_no_out_is_given(self):
        code, out = run_cli("gen", "php", "-n", "3")
        self.assertEqual(code, EXIT_UNKNOWN)
        self.assertIn("p cnf", out)

    def test_search_options_change_the_search_but_not_the_answer(self):
        """Every knob has to still reach the same verdict. A configuration flag
        that changes the answer is not a tuning parameter, it is a bug."""
        variants = (
            ["--restart", "luby"],
            ["--no-phase-saving"],
            ["--ccmin", "none"],
            ["--var-decay", "0.75"],
            ["--rnd-freq", "0.05", "--seed", "7"],
        )
        for opts in variants:
            with self.subTest(opts=" ".join(opts)):
                code, _ = run_cli("solve", self.php, "--no-model", *opts)
                self.assertEqual(code, EXIT_UNSAT)

    def test_check_honours_its_engine_and_rat_options(self):
        proof = os.path.join(self.tmp, "opts.drat")
        run_cli("solve", self.php, "--proof", proof, "--no-model")
        for opts in ([], ["--no-rat"], ["--keep-deleted"]):
            with self.subTest(opts=" ".join(opts) or "defaults"):
                code, out = run_cli("check", self.php, proof, *opts)
                self.assertEqual(code, EXIT_UNSAT)
                self.assertIn("s VERIFIED", out)

    def test_parallel_solve_agrees_with_sequential(self):
        seq, _ = run_cli("solve", self.rand, "--no-model")
        par, _ = run_cli("solve", self.rand, "--no-model", "--jobs", "2")
        self.assertEqual(seq, par, "the portfolio disagreed with the sequential solve")

    def test_parallel_solve_passes_the_search_flags_to_worker_0(self):
        """`-j` accepted --restart, --seed and the rest and then ran
        `default_configs`, so none of them reached a worker."""
        from cdclkit import cli
        from cdclkit.portfolio import default_configs
        from cdclkit.solver import Config

        with mock.patch.object(cli, "solve_portfolio",
                               wraps=cli.solve_portfolio) as spy:
            code, _ = run_cli("solve", self.php, "--no-model", "-j", "2",
                              "--restart", "glucose", "--seed", "5")
        self.assertEqual(code, EXIT_UNSAT)
        cfgs = spy.call_args.kwargs["configs"]
        self.assertEqual(len(cfgs), 2)
        self.assertEqual(cfgs[0].as_dict(),
                         Config(restart="glucose", rnd_seed=5).as_dict())
        self.assertEqual(cfgs[1].as_dict(), default_configs(2)[1].as_dict())

    def test_parallel_solve_without_search_flags_is_unchanged(self):
        from cdclkit import cli
        from cdclkit.portfolio import default_configs

        with mock.patch.object(cli, "solve_portfolio",
                               wraps=cli.solve_portfolio) as spy:
            code, _ = run_cli("solve", self.php, "--no-model", "-j", "2")
        self.assertEqual(code, EXIT_UNSAT)
        self.assertEqual([c.as_dict() for c in spy.call_args.kwargs["configs"]],
                         [c.as_dict() for c in default_configs(2)])

    def test_adaptive_passes_prep_rounds_on(self):
        from cdclkit import pipeline

        with mock.patch.object(pipeline, "solve_adaptive",
                               wraps=pipeline.solve_adaptive) as spy:
            code, _ = run_cli("solve", self.php, "--no-model", "--adaptive",
                              "--prep-rounds", "1", "--self-check")
        self.assertEqual(code, EXIT_UNSAT)
        self.assertEqual(spy.call_args.kwargs["prep_rounds"], 1)

    def test_adaptive_refuses_negative_prep_rounds(self):
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            code, _ = run_cli("solve", self.php, "--no-model", "--adaptive",
                              "--prep-rounds", "-1")
        self.assertEqual(code, EXIT_ERROR)
        self.assertIn("prep_rounds", err.getvalue())

    def test_module_entry_point(self):
        proc = subprocess.run(
            [sys.executable, "-m", "cdclkit", "stats", self.rand],
            capture_output=True, text=True, cwd=ROOT,
        )
        self.assertEqual(proc.returncode, EXIT_UNKNOWN)
        self.assertIn("clauses", proc.stdout)


class TestNoLitter(unittest.TestCase):
    def test_the_cli_fixture_removes_its_directory(self):
        """TestCLI left a cdclkit-test-* directory in the temp dir on every
        run."""
        with tempfile.TemporaryDirectory() as tmp:
            env = dict(os.environ, TMPDIR=tmp)
            proc = subprocess.run(
                [sys.executable, "-m", "unittest",
                 "tests.test_integration.TestCLI.test_generators_write_valid_dimacs"],
                capture_output=True, text=True, cwd=ROOT, env=env)
            self.assertEqual(proc.returncode, 0, proc.stderr[-800:])
            self.assertEqual(os.listdir(tmp), [])


class TestExamples(unittest.TestCase):
    """Every example must run to completion; their own asserts do the checking."""

    def _run(self, name):
        path = os.path.join(ROOT, "examples", name)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            runpy.run_path(path, run_name="__main__")
        return buf.getvalue()

    def test_sudoku(self):
        out = self._run("sudoku.py")
        self.assertIn("VERIFIED", out)
        self.assertIn("uniqueness", out)

    def test_zebra(self):
        out = self._run("zebra.py")
        self.assertIn("the Norwegian drinks water", out)
        self.assertIn("the Japanese owns the zebra", out)

    def test_equivalence(self):
        out = self._run("equivalence.py")
        self.assertIn("EQUIVALENT", out)
        self.assertIn("VERIFIED", out)
        self.assertIn("NOT EQUIVALENT", out)

    def test_bmc(self):
        out = self._run("bmc.py")
        self.assertIn("VERIFIED", out)
        self.assertIn("re-simulated in Python and matches", out)
        self.assertNotIn("REJECTED", out)

    def test_refactor_check(self):
        out = self._run("refactor_check.py")
        self.assertIn("EQUIVALENT", out)
        self.assertIn("DIFFERS", out)
        self.assertIn("overflow", out)

    def test_coloring(self):
        out = self._run("coloring.py")
        self.assertIn("VERIFIED", out)
        self.assertNotIn("REJECTED", out)


class TestPublicAPI(unittest.TestCase):
    def test_one_shot_solve(self):
        import cdclkit

        f = cdclkit.CNF()
        a, b = f.new_var(), f.new_var()
        f.add([cdclkit.lit(a), cdclkit.lit(b)])
        f.add([cdclkit.lit(a, True)])
        ok, model = cdclkit.solve(f)
        self.assertTrue(ok)
        self.assertFalse(model[a])
        self.assertTrue(model[b])

    def test_exports_are_importable(self):
        import cdclkit

        for name in cdclkit.__all__:
            self.assertTrue(hasattr(cdclkit, name), f"missing export {name}")

    def test_modelling_layer(self):
        from cdclkit.model import Model

        m = Model()
        x = m.int_var(range(1, 5), "x")
        y = m.int_var(range(1, 5), "y")
        m.add(x != y)
        m.add(x.is_(3))
        sol = m.solve()
        self.assertIsNotNone(sol)
        self.assertEqual(sol[x], 3)
        self.assertNotEqual(sol[y], 3)

    def test_modelling_all_different(self):
        from cdclkit.model import Model

        m = Model()
        xs = m.int_vars(4, range(1, 5), "x")
        m.all_different_permutation(xs)
        sols = list(m.solutions(project=xs))
        self.assertEqual(len(sols), 24, "4 distinct values in 4 slots = 4! models")

    def test_modelling_order_encoding(self):
        from cdclkit.model import Model

        m = Model()
        x = m.int_var(range(1, 10), "x", order=True)
        m.add_clause([x.ge(7)])
        m.add_clause([x.le(7)])
        sol = m.solve()
        self.assertIsNotNone(sol)
        self.assertEqual(sol[x], 7)

    def test_modelling_pseudo_boolean(self):
        from cdclkit.model import Model

        m = Model()
        bs = m.bool_vars(5, "b")
        m.sum_geq([3, 1, 1, 1, 1], bs, 4)
        m.at_most_k(bs, 2)
        sol = m.solve()
        self.assertIsNotNone(sol)
        chosen = [i for i, b in enumerate(bs) if sol[b]]
        self.assertLessEqual(len(chosen), 2)
        self.assertGreaterEqual(sum([3, 1, 1, 1, 1][i] for i in chosen), 4)


if __name__ == "__main__":
    unittest.main()
