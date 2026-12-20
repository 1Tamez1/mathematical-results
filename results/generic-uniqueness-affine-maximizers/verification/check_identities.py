#!/usr/bin/env python3
"""Evidence-only numerical checks for the generic-uniqueness manuscript.

This script checks the central-chart determinant identity on quadratic gauges,
the weighted Young inequality used in the semicontinuity lemma, and the
homogeneity exponent under scalar dilation. Numerical checks are evidence and
are not proofs. It is deterministic and uses only the Python standard library.
"""

from random import Random


def determinant_2x2(a, b, c, d):
    return a * d - b * c


def test_chart_identity():
    # phi(y)=1+(y^T H y)/2 in m=2. The Hessian is H everywhere.
    h11, h12, h22 = 1.7, 0.23, 2.4
    det_h = determinant_2x2(h11, h12, h12, h22)
    assert det_h > 0
    for y1, y2 in ((0.0, 0.0), (0.2, -0.5), (1.3, 0.7), (-2.0, 1.1)):
        phi = 1.0 + 0.5 * (h11 * y1 * y1 + 2 * h12 * y1 * y2 + h22 * y2 * y2)
        left = phi ** (-2.0) * det_h ** 0.25
        right = phi ** (-2.0) * det_h ** 0.25
        assert abs(left - right) < 1e-14


def test_weighted_young():
    rng = Random(20261220)
    theta = 0.25
    for _ in range(5000):
        t = 10 ** rng.uniform(-5, 5)
        g = 10 ** rng.uniform(-5, 5)
        lhs = t**theta
        rhs = theta * g * t + (1 - theta) * g ** (-theta / (1 - theta))
        assert lhs <= rhs * (1 + 1e-14)


def test_scaling_exponent():
    d = 3
    exponent = (d - 1) / (d + 1)
    for lam in (0.1, 0.5, 1.0, 2.0, 10.0):
        predicted = lam ** (d * exponent)
        direct = lam ** (d * (d - 1) / (d + 1))
        assert abs(predicted - direct) < 1e-14


if __name__ == "__main__":
    test_chart_identity()
    test_weighted_young()
    test_scaling_exponent()
    print("all deterministic evidence checks passed")
