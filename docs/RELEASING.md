# Releasing

The checklist exists so release two is not archaeology.

## Before you start

The repository is public and Apache-2.0 (`LICENSE`), and publishing is
automated. Pushing a `v*` tag runs `.github/workflows/release.yml`, which:

1. runs the full test suite **on the tagged commit**, and fails if the tag does
   not name the version being built or `CHANGELOG.md` has no section for it;
2. builds the pure-Python sdist and wheel, and native wheels per platform plus
   an sdist;
3. only once every build has passed, publishes them to PyPI as
   [`cdclkit`](https://pypi.org/project/cdclkit/) and
   [`cdclkit-native`](https://pypi.org/project/cdclkit-native/). Publishing
   `cdclkit` while the wheels were still building is how 0.2.0 went out with
   a `[native]` extra that could not install;
4. creates the GitHub Release entry for the tag, with its CHANGELOG section as
   the notes and `bench/baseline.json` attached.

Both publish steps use **Trusted Publishing** over GitHub OIDC through the
`pypi` environment. There is no token anywhere, and nothing to rotate.

**Only a `v*` tag can publish.** Two things enforce it:

- The `pypi` environment accepts deployments only from refs matching the tag
  pattern `v*` (Settings → Environments). This is the one control a branch
  cannot change, because it lives outside the repository.
- `release.yml` triggers on tags only, and its build job fails outright for any
  other ref.

There used to be a `workflow_dispatch` trigger as well. It ran the workflow file
*from whichever branch was selected* and skipped the version check, so a branch
could publish under any version it declared. It is gone. On PyPI, both
`cdclkit` and `cdclkit-native` should name environment `pypi` in their trusted
publisher settings, so the registry is bound to the environment and not only
the workflow.

Every file PyPI serves carries a PEP 740 attestation tying it to this
repository, `release.yml` and the `pypi` environment. `pypa/gh-action-pypi-publish`
generates them by default; there is nothing to configure. They are visible on
each file's page on PyPI, or from
`https://pypi.org/integrity/<project>/<version>/<file>/provenance`.

This repository does **not** publish to crates.io — `native/` is a PyO3
extension, not a standalone crate. The checker crate is released from
[dratify](https://github.com/carlok/dratify), which has its own runbook.

Both publish steps set `skip-existing`, so re-running a release is safe. That
also means a tag pushed *without* a version bump would silently publish nothing
— which is why step 1 above exists. Trust the failure, not the green tick.

## 1. The tree has to be honest

```bash
make gate                    # tests, coverage, conflict baselines, reference-solver agreement
make examples                # every example script
make test-native             # the same suite against the Rust engine
cd native && cargo test --release --no-default-features
cd native && cargo clippy --all-targets -- -D warnings
make smoke                   # build both wheels, install clean, run from /
```

All green, tree clean, nothing uncommitted.

Then the part that is not a command: **read the claims**. The README, the
paper and `CHANGELOG.md` all state numbers, and numbers go stale silently.
This has already happened once — the README said 129 tests when there were 263,
and carried a coverage table from three phases earlier. Check at minimum:

- test count and coverage percentage
- the competitor tables in the README
- the "Known limitations" list in `CHANGELOG.md`
- anything in `docs/ROADMAP.md` that has since shipped
- the `~20x` native speedup, and anything else quoting a ratio — regenerate it
  rather than copying it forward

Any performance figure must be a **geometric mean of per-instance ratios**,
measured in the same session on the same machine, with each external solver's
process startup subtracted. Never a sum of wall times: this repository has a
documented history of one heavy-tailed random instance faking a large win three
separate times.

Two rules learned the hard way, both worth re-reading before quoting a number:

- **Never quote a single-sample number.** `--repeat 3` at minimum, and state
  the run-to-run spread the harness prints beside the geometric mean. A
  reported difference smaller than that spread is noise. kissat's own speed
  varied 35% between two runs of the same binary here.
- **Never exclude instances on a per-run absolute-time threshold.** The old
  rule dropped anything the competitor solved in under 50 ms, and the drift
  above moved half a family in and out of the sample -- the instances that
  dropped being the ones where the competitor is fastest.
- **Never compare on an instance both solvers failed to finish.** The ratio is
  1.0 by construction and dilutes the mean toward parity while measuring
  nothing.
- **Report the holdout group separately.** Configurations are chosen against
  the tune families; only the holdout families can say whether that generalised,
  and `bench/sweep.py` refuses to load them so it stays that way.
- **Run benchmarks under `caffeinate -i`, alone.** A suspended host and a
  concurrent build have each corrupted a run in this project's history, and
  both look exactly like a hard instance afterwards.

## 2. Version

One number lives in `cdclkit/__init__.py`. `native/Cargo.toml` must match, and
`tests/test_packaging.py` fails if they drift — they already did once, at
1.0.0 against 0.1.0. cdclkit refuses an engine of another version, so after changing
the number run `make native` again before `make test-native`.

```bash
$EDITOR cdclkit/__init__.py native/Cargo.toml pyproject.toml   # the [native] extra pins it too
python3 -m unittest tests.test_packaging
```

Semantic versioning applies to the names in `cdclkit/__init__.__all__` and
nothing else. `pipeline`, `portfolio` and `native` are internal.

## 3. Changelog

Move `[Unreleased]` to the new version with today's date, as
`## [X.Y.Z] — YYYY-MM-DD`: the release job takes everything under that heading,
up to the next `## [`, as the GitHub Release notes. Write for someone
deciding whether to upgrade, not for someone reading a diff: what breaks, what
is fixed, and what is still not there. The "Known limitations" section is not
optional — the platforms that are untested and the things the tool cannot do
belong in the release, not in a later bug report.

## 4. Build, and record what built it

```bash
make dist
python3 -m twine check dist/*
```

Record the toolchain in the release notes, because "reproducible" is a claim
like any other:

```bash
python3 -VV
rustc --version && cargo --version
sw_vers 2>/dev/null || lsb_release -a 2>/dev/null
shasum -a 256 dist/*
```

The pure-Python wheel is `py3-none-any` and is byte-identical between builds of
the same commit, because `make dist` dates the files it generates by the commit.
`make repro` checks it. That is a same-machine result; cross-machine
reproducibility is plausible but has not been measured, so do not claim it. The native wheels are abi3, one per platform
for every Python from 3.10 up, and are not expected to reproduce across
toolchains.

## 5. Tag and release

```bash
git tag -a v0.1.3 -m "cdclkit 0.1.3"     # annotated, as every release tag so far
git push origin main --follow-tags       # the tag push is what publishes
```

Then watch the run: `gh run watch $(gh run list -w release -L1 --json databaseId -q '.[0].databaseId')`.
If the `build` job fails on the version check, the tag names a version the tree
does not declare — delete the tag, fix the version, tag again. Do not re-run
the job.

If a **publish** job fails for a reason outside the tree (an index outage, a
network error), open the tag's run and use **Re-run failed jobs**. That keeps
the tag ref, so the environment rule and the version check both still apply.
There is deliberately no way to start a release by hand.

The last job, `github-release`, creates the GitHub Release entry once both
packages are on PyPI. Its notes are the tag's CHANGELOG section, which `build`
extracts and checks before anything is published, and it attaches
`bench/baseline.json`. It is the only job with `contents: write`. If it fails
after both publishes succeeded, re-run it alone; it leaves an existing entry
as it is.

`bench/baseline.json` goes in deliberately. It is the conflict-count reference
the benchmark harness checks against, and attaching it makes every performance
claim in the release re-runnable by whoever downloads it.

## 6. After

Open `[Unreleased]` in the changelog again. If anything in this file was wrong
or missing while you were following it, fix it now rather than next time.

## Still open

- **Cross-machine reproducibility** of the pure-Python wheel is plausible and
  unmeasured. Do not claim it until it is.
