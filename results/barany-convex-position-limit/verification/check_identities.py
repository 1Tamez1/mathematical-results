#!/usr/bin/env python3
"""Deterministic numerical checks for the limit-law manuscript.

This program checks algebraic identities and finite-dimensional inequalities used
in the manuscript for reproducible sample values.  It is evidence for the line
check only and is not a proof of any theorem or asymptotic statement.
It uses only the Python standard library and runs in well under one minute.
"""

from __future__ import annotations

import math
import random


def close(x: float, y: float, tol: float = 1e-10) -> None:
    assert abs(x - y) <= tol * max(1.0, abs(x), abs(y)), (x, y)


def test_exponents() -> None:
    for d in range(2, 15):
        q = d - 1
        a = 2.0 / q
        p = 1.0 + a
        b = 1.0 / p
        close(b * (q + 2), q)
        close(q * (1.0 - b), 2.0 * b)


def test_quadratic_identity() -> None:
    rng = random.Random(20261220)
    for _ in range(5000):
        u = [rng.uniform(-0.5, 0.5) for _ in range(4)]
        v = [rng.uniform(-0.5, 0.5) for _ in range(4)]
        q_u = sum(x * x for x in u) / 2.0
        q_v = sum(x * x for x in v) / 2.0
        dot = sum(x * (y - x) for x, y in zip(u, v))
        rhs = sum((y - x) ** 2 for x, y in zip(u, v)) / 2.0
        close(q_v - q_u - dot, rhs)


def test_affine_tile_scaling() -> None:
    rng = random.Random(7)
    for q in range(1, 8):
        for _ in range(1000):
            h = 10 ** rng.uniform(-3.0, 0.0)
            diag = [10 ** rng.uniform(-2.0, 2.0) for _ in range(q)]
            det_sqrt = math.prod(math.sqrt(x) for x in diag)
            V = h ** (q + 2) / det_sqrt
            b = q / (q + 2)
            tile = h**q / det_sqrt
            close(V**b, tile * math.prod(x ** (1.0 / (q + 2)) for x in diag))


def test_holder_and_allocation() -> None:
    rng = random.Random(19)
    for _ in range(1000):
        q = rng.randint(1, 8)
        b = q / (q + 2.0)
        ts = [10 ** rng.uniform(-3, 0) for _ in range(rng.randint(1, 12))]
        mus = [10 ** rng.uniform(-3, 1) for _ in ts]
        lhs = sum((t ** 2 * mu) ** b for t, mu in zip(ts, mus))
        rhs = sum(t**q for t in ts) ** (1 - b) * sum(mus) ** b
        assert lhs <= rhs * (1 + 1e-12)

        ms = [10 ** rng.uniform(-3, 1) for _ in range(rng.randint(1, 7))]
        p = 1 + 2 / q
        sigma = sum(m ** b for m in ms)
        theta = [m**b / sigma for m in ms]
        value = math.prod((m * th ** (-p)) ** th for m, th in zip(ms, theta))
        close(value, sigma**p)


def test_replication_margin() -> None:
    for eta in [0.001, 0.01, 0.1, 0.25, 0.5, 1.0]:
        tau = 4 * eta
        margin = 0.5 * tau * tau - eta * tau - 2 * eta * eta
        assert margin > 0


if __name__ == "__main__":
    test_exponents()
    test_quadratic_identity()
    test_affine_tile_scaling()
    test_holder_and_allocation()
    test_replication_margin()
    print("all deterministic identity and inequality checks passed")
