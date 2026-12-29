# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
"""Statement coverage for the `cdclkit` package, using only the standard library.

Run:  python3 tests/coverage_report.py

`trace.Trace` is slow (it hooks every line), so the suite takes about 20x
longer under it than it does normally.  That is fine for a number reported
occasionally; it is not something to put in a commit hook.

The report counts statements: a line is coverable when a statement starts on it,
so blank lines, comments and docstrings are out. A `def`, a `class` and a
constant are statements too, and importing the module covers them.
"""

from __future__ import annotations

import argparse
import ast
import os
import pathlib
import sys
import trace
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))


def statement_lines(path: pathlib.Path) -> set[int]:
    """Line numbers of executable statements, excluding docstrings."""
    tree = ast.parse(path.read_text())
    lines: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.stmt):
            if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) \
                    and isinstance(node.value.value, str):
                continue  # docstring
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                continue
            lines.add(node.lineno)
    return lines


#: Below the measured number with real margin. Raise it when coverage rises;
#: never lower it to make a red build green -- a drop needs tests, not a
#: smaller number. CI has no native engine and measures 90%; with it, 92%.
FLOOR = 85.0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    # A default of 0.0 combined with `if args.min:` meant the floor was off
    # unless someone remembered the flag, and CI never passed one -- so the floor
    # this repository documents was enforced nowhere. It is a real
    # default now, and the guard tests against None rather than truthiness.
    ap.add_argument("--min", type=float, default=FLOOR, metavar="PCT",
                    help=f"exit non-zero below this (default {FLOOR:.0f})")
    args = ap.parse_args()

    tracer = trace.Trace(count=1, trace=0, ignoredirs=[sys.prefix, sys.exec_prefix])
    runner = unittest.TextTestRunner(verbosity=0, stream=open(os.devnull, "w"))

    def run() -> unittest.TestResult:
        # Discovery imports the package, and that is when a `def`, a `class` and a
        # constant run. It used to come before the tracer, so they counted as
        # statements that nothing covered: 80% was printed where 92% was true.
        return runner.run(unittest.TestLoader().discover(
            str(ROOT / "tests"), top_level_dir=str(ROOT)))

    result = tracer.runfunc(run)
    if not result.wasSuccessful():
        print(f"c FAIL: {len(result.failures)} failures and {len(result.errors)} errors, "
              f"and the coverage of a red suite means nothing")
        return 1

    counts = tracer.results().counts
    hit: dict[str, set[int]] = {}
    for (filename, lineno), n in counts.items():
        hit.setdefault(os.path.abspath(filename), set()).add(lineno)

    print(f"{'module':<26}{'stmts':>8}{'covered':>9}{'missed':>8}{'%':>7}")
    print("-" * 58)
    total_s = total_c = 0
    for path in sorted((ROOT / "cdclkit").glob("*.py")):
        stmts = statement_lines(path)
        covered = stmts & hit.get(str(path), set())
        total_s += len(stmts)
        total_c += len(covered)
        pct = 100.0 * len(covered) / max(len(stmts), 1)
        print(f"{path.name:<26}{len(stmts):>8}{len(covered):>9}"
              f"{len(stmts)-len(covered):>8}{pct:>6.0f}%")
    print("-" * 58)
    pct = 100.0 * total_c / max(total_s, 1)
    print(f"{'TOTAL':<26}{total_s:>8}{total_c:>9}{total_s-total_c:>8}{pct:>6.0f}%")
    print()
    if args.min is not None:
        if pct + 1e-9 < args.min:
            print(f"c FAIL: {pct:.1f}% is below the {args.min:.0f}% floor")
            return 1
        print(f"c ok: {pct:.1f}% >= {args.min:.0f}% floor")
    return 0


if __name__ == "__main__":
    sys.exit(main())
