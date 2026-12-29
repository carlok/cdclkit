# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
"""Optional native engine: loader and capability probe.

cdclkit's Python core has no dependencies and never will. The native engine is a
strictly optional accelerator, and this module is the only place that knows
whether it exists.

The contract, in both directions:

* **If the compiled module is absent, nothing breaks.** `available()` returns
  False, every caller falls back to Python, and the test suite still passes in
  full under a plain `python3` with no Rust toolchain anywhere. That property
  is tested, not assumed -- it is what lets the port proceed in small commits
  without the repo ever being in a broken state.
* **If it is present, the plain solver still does not use it.** `Solver`,
  `solve()` and `cdclkit solve` are Python. `solve_adaptive()`,
  `solve_portfolio()` and `cdclkit solve --adaptive` / `-j N` use it when it is
  installed. That is safe only because the two searches are bit-exact and tested
  to stay that way, and the two preprocessors, which are not (native has no
  blocked clause elimination), agree on every verdict. A silent switch between
  two implementations is how differential bugs hide, so the CLI prints which
  engine ran and
  `CDCLKIT_ENGINE` (read by `engine_requested()`) overrides the choice.
* **If it is of another version, it counts as absent, and a warning says so.**
  `pip install -U cdclkit` leaves an old `cdclkit-native` in place, and pip sees
  nothing wrong with that. The two engines are tested as a pair, and an old one
  lacks the fixes of a new release.

Building it::

    python3 -m venv .venv
    .venv/bin/pip install maturin
    make native                 # or: cd native && ../.venv/bin/maturin develop --release

The build installs into `.venv`, so `.venv/bin/python` sees the native engine
and the system interpreter does not. That separation is deliberate: it keeps a
dependency-free path available at all times.
"""

from __future__ import annotations

import os

from . import __version__

__all__ = [
    "available",
    "require",
    "module",
    "version",
    "build_hint",
    "engine_requested",
]

BUILD_HINT = (
    "the native engine is not built for this interpreter. Build it with:\n"
    "    python3 -m venv .venv && .venv/bin/pip install maturin\n"
    "    make native\n"
    "then run with .venv/bin/python. The pure-Python engine needs none of this."
)

_why_not = BUILD_HINT  # what to say when there is no engine

try:  # pragma: no cover - the import result is the thing being reported
    import cdclkit_native as _native
except ImportError:  # pragma: no cover
    _native = None

_its_version = getattr(_native, "__version__", "(no version)")
if _native is not None and _its_version != __version__:
    import warnings

    _native = None
    _why_not = (
        f"cdclkit-native {_its_version} does not go with cdclkit {__version__}: both must "
        "have the same version. Install the right one with: "
        'pip install "cdclkit[native]" (or, in a source checkout, make native)')
    if os.environ.get("CDCLKIT_PORTFOLIO_WORKER") != "1":  # its parent has said it
        warnings.warn(_why_not + ". The Python engine is used instead.", RuntimeWarning,
                      stacklevel=3)  # the line that imports cdclkit

if _native is not None:  # pragma: no cover - depends on whether the module was built
    # The Rust checker lives in the `dratify` crate, which this crate embeds,
    # but `dratify` ships no Python bindings of its own yet. Hand ours over so
    # that check_proof(engine="auto") uses it instead of falling back to the
    # pure-Python checker, which is ~18x slower on large proofs.
    #
    # This is not the silent engine switch the rest of this module warns about.
    # Two checkers must agree by construction -- if they ever disagree that is
    # a bug worth surfacing, not a difference worth preserving.
    try:
        import dratify as _dratify
        _dratify.register_native(_native)
    except (ImportError, AttributeError):  # dratify < 0.1.1 has no seam
        pass


def available() -> bool:
    """True when there is a compiled native module of this version."""
    return _native is not None


def module():
    """The native module, or None.  Prefer `require()` when you need it."""
    return _native


def require():
    """Return the native module, raising a useful error when it is missing."""
    if _native is None:
        raise RuntimeError(_why_not)
    return _native


def version() -> str | None:
    return getattr(_native, "__version__", None) if _native else None


def build_hint() -> str:
    return _why_not


def engine_requested(default: str = "python") -> str:
    """Which engine the environment asks for.

    Reads `CDCLKIT_ENGINE`; an explicit request for an unavailable engine is an
    error rather than a silent downgrade, because "I asked for native and got
    Python timings" is a bad way to spend an afternoon.
    """
    want = os.environ.get("CDCLKIT_ENGINE", default).strip().lower()
    if want not in ("python", "native"):
        raise ValueError(f"unknown CDCLKIT_ENGINE {want!r} (expected python or native)")
    if want == "native" and not available():
        raise RuntimeError("CDCLKIT_ENGINE=native but " + _why_not)
    return want
