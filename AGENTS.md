# Notes for coding agents

**Changing this repository?** Read [AGENT.md](AGENT.md) for setup, tests, and
coverage. This file is only about *using* the `cdclkit` API.

Everything here is a mistake that has actually been made against this API, not
a hypothetical. If you are generating code that uses `cdclkit`, read this
first; it is shorter than debugging the same four things again.

## `solve()` returns a tuple

```python
sat, model = solve(formula)      # correct
if solve(formula): ...           # ALWAYS TRUE - a 2-tuple is truthy
```

`solve(formula, proof=None, config=None)` returns `(True, model)` or
`(False, None)`. `model` is a list of booleans indexed by variable number minus
one.

## Internal literals are non-negative

DIMACS uses signed integers. This library does not. Internally, variables are
numbered from **0**, and the 0-based variable `v` has literals `2v` (positive)
and `2v + 1` (negated), because that makes array indexing direct in the
solver's hot loops.

Mind the two numbering bases. DIMACS variable `d` is internal variable `d - 1`,
so DIMACS `1` is internal literal `0` and DIMACS `-1` is internal literal `1` —
not `2` and `3`.

```python
enc.add([neg(a), neg(b)])        # correct
enc.add([-a, -b])                # ValueError: internal literals are non-negative
```

Use `from_dimacs()` / `to_dimacs()` to convert signed input, and `neg()` to
negate. This is the single most common error.

## Prefer the modelling layer

For most problems do not touch literals at all:

```python
from cdclkit.model import Model
m = Model()
x = m.int_var(range(1, 5), "x")
m.all_different([x, y, z])
m.add(x == 3)
sol = m.solve()                  # Solution or None
sol.value(x)
```

Combine constraints with `&`, `|`, `^`, `~`, `>>` (implies) and `==`, each
comparison in its own parentheses. Python evaluates `and`, `or`, `not` and
`x == y == z` before the model sees them, so they raise on a constraint.

```python
m.add(a & b); m.add(a | b); m.add(~a)   # correct
m.add((x == 3) | (y != 2))              # correct
m.add(x.ge(2) >> y.le(3))               # correct: bounds are constraints too
m.add(a == b)                           # correct: a constraint, not a test
m.add(a and b)                          # TypeError: it would mean add(b)
m.add(x == y == z)                      # TypeError: write (x == y) & (y == z)
```

Drop to `Encoder` when you need a constraint it does not offer
(`exactly_one`, `at_most_k`, `assert_pb_leq`, Tseitin gates), and to raw
clauses almost never. `Encoder(m.cnf)` and `optimise` take `x == 3` as it is. A
clause added straight to a `CNF` or a `Solver` needs its literal, `(x == 3).lit`.

## `pyeq.proved` is three-valued

`True`, `False`, or `None` when the conflict budget ran out. `None` is falsy,
so `if result.proved:` silently treats "undecided" as "differs". Test
`is True` / `is False` / `is None` explicitly. `pyeq` is **experimental** — see
the 0/105 result in `experiments/pyeq-llm-refactor/report.md` before building
on it.

## CLI exit codes follow the SAT competition, not the shell

`10` satisfiable, `20` unsatisfiable, `30` proof rejected, `1` error, and `0`
only for *unknown* — a conflict budget that ran out without deciding the
formula. A shell script expecting `0` to mean success reads a solved instance
as a failure, and an undecided one as a success. Both directions are wrong.

## Which engine solves

`pip install "cdclkit[native]"` adds the Rust engine. Its search is bit-exact
with the Python engine: identical conflicts, decisions and propagations, and
there are tests that fail if that drifts. Its preprocessor is not: it has no
blocked clause elimination and visits clauses in another order. So where
preprocessing runs, the engine can change the model, the conflict count and the
proof, though no verdict has ever differed. Where each one is used:

- `cdclkit solve` and `Solver` / `solve()` in the library: always Python.
- `cdclkit solve --adaptive` or `-j N`, and `solve_adaptive()` /
  `solve_portfolio()`: native when it is installed, Python otherwise. Running
  `CDCLKIT_ENGINE=python cdclkit solve --adaptive` forces Python; that is how
  to rule the native engine in or out of a suspect verdict. Setting
  `CDCLKIT_ENGINE=native` without the build is an error, not a silent
  fallback. The CLI prints `c engine: ...` either way.
- In the library, pass `engine="python"` or `engine="native"` instead.

Proof *checking* switches too: installing the extra registers the Rust
checker with `dratify`, so `check_proof(engine="auto")` starts using it. That
is a pure speedup, not a behaviour change. `CDCLKIT_ENGINE` does not reach
it; pass `engine="python"` to `check_proof` instead.

## Where to look

- `docs/tutorial/` — start here if the task involves explaining SAT to someone.
- `examples/` — six worked programs, all runnable.
- `docs/ALGORITHMS.md` — the mathematics, including what is deliberately absent.
- `BENCHMARKS.md` — performance, with the caveats that belong to each number.
