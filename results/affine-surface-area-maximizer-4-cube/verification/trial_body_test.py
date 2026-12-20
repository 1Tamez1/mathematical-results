#!/usr/bin/env python3
"""Independent floating-point test of the explicit trial gauge used in
"The maximal affine body of the four-dimensional cube".

The gauge q is evaluated from its exact coefficient file by a second method
(three-term recurrences and second-order automatic differentiation in double
precision; no code is shared with the certificate).  The script

  (a) integrates the affine surface area of the trial body by Gauss quadrature,
  (b) tests positivity of the gauge Hessian and the spectral bounds for Pi,
  (c) samples the comparison function at random reference points of the body and
      random admissible targets, minimized over the free matrix.

This is evidence and not proof.  The proof uses the interval certificate.
Run:  python3 trial_body_test.py      (needs numpy, < 1 minute)
"""
import json
import math
import os
import sys

import numpy as np

here = os.path.dirname(os.path.abspath(__file__))
data = json.load(open(sys.argv[1] if len(sys.argv) > 1 else
                      os.path.join(here, "certificates", "data", "trial-gauge.json")))
DEN = 2.0 ** data["shift"]
LAM = 2.25


class Jet:
    """value, gradient, Hessian in three variables, vectorized over points"""
    __array_priority__ = 100

    def __init__(self, c, g, h):
        self.c, self.g, self.h = c, g, h

    def __add__(self, o):
        if isinstance(o, Jet):
            return Jet(self.c + o.c, self.g + o.g, self.h + o.h)
        return Jet(self.c + o, self.g, self.h)
    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.c, -self.g, -self.h)

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return -self + o

    def __mul__(self, o):
        if isinstance(o, Jet):
            gg = self.g[:, :, None] * o.g[:, None, :]
            return Jet(self.c * o.c, self.c[:, None] * o.g + o.c[:, None] * self.g,
                       self.c[:, None, None] * o.h + o.c[:, None, None] * self.h + gg + gg.transpose(0, 2, 1))
        return Jet(self.c * o, self.g * o, self.h * o)
    __rmul__ = __mul__

    def fun(self, f0, f1, f2):
        return Jet(f0, f1[:, None] * self.g,
                   f1[:, None, None] * self.h + f2[:, None, None] * self.g[:, :, None] * self.g[:, None, :])

    def __pow__(self, a):
        if a == 0:
            return Jet(np.ones_like(self.c), 0 * self.g, 0 * self.h)
        if a == 1:
            return self
        return self.fun(self.c ** a, a * self.c ** (a - 1), a * (a - 1) * self.c ** (a - 2))


def ratio_L(y):
    """{1-(1-y)^lambda}/y as a jet, with a series for small y"""
    c = y.c
    f0, f1, f2 = (np.empty_like(c) for _ in range(3))
    s = c < .02
    x = c[s]
    co, t = [], LAM
    for i in range(12):
        co.append(t)
        t = -t * (LAM - i - 1) / (i + 2)
    f0[s] = sum(a * x ** i for i, a in enumerate(co))
    f1[s] = sum(i * a * x ** (i - 1) for i, a in enumerate(co) if i)
    f2[s] = sum(i * (i - 1) * a * x ** (i - 2) for i, a in enumerate(co) if i > 1)
    x = c[~s]
    n0, n1, n2 = 1 - (1 - x) ** LAM, LAM * (1 - x) ** (LAM - 1), -LAM * (LAM - 1) * (1 - x) ** (LAM - 2)
    f0[~s] = n0 / x
    f1[~s] = n1 / x - n0 / x ** 2
    f2[~s] = n2 / x - 2 * n1 / x ** 2 + 2 * n0 / x ** 3
    return y.fun(f0, f1, f2)


def polynomial(y):
    """the function P(y) on the simplex from the coefficient file"""
    one = Jet(np.ones_like(y[0].c), 0 * y[0].g, 0 * y[0].h)
    rows = data["jac"]
    imax = max(max(r[0], r[1]) for r in rows)
    nmax = max(r[2] for r in rows)
    out = one * 0.
    coef = {}
    for i, jj, n, v in rows:
        coef[i, jj, n] = coef.get((i, jj, n), 0.) + v / DEN
    pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]

    def harm(a, b):
        s, d = a + b, a - b
        s2, h = s * s, [one, d]
        for _ in range(2 * imax):
            h.append(2. * d * h[-1] - s2 * h[-2])
        return [h[2 * i] for i in range(imax + 1)]

    for A, B in pairs:
        for (a, b), (c, d) in ((A, B), (B, A)):
            h1, h2 = harm(y[a], y[b]), harm(y[c], y[d])
            x = one - 2. * (y[c] + y[d])
            for i in range(imax + 1):
                for jj in range(imax + 1):
                    ns = [n for n in range(nmax + 1) if (i, jj, n) in coef]
                    if not ns:
                        continue
                    al, be = 4 * jj, 4 * i
                    P0, P1 = one, (al + 1) + (al + be + 2) / 2 * (x - 1.)
                    tot = one * 0.
                    for n in range(max(ns) + 1):
                        if n == 0:
                            Pn = P0
                        elif n == 1:
                            Pn = P1
                        else:
                            t = 2 * n + al + be
                            a1 = 2 * n * (n + al + be) * (t - 2)
                            Pn = ((t - 1) * (t * (t - 2) * x + (al * al - be * be)) * P1
                                  - 2 * (n + al - 1) * (n + be - 1) * t * P0) * (1 / a1)
                            P0, P1 = P1, Pn
                        if (i, jj, n) in coef:
                            tot = tot + coef[i, jj, n] * Pn
                    out = out + h1[i] * h2[jj] * tot
    ang, poles = data["angular"], data["poles"]
    for l in range(4):
        s = one - y[l]
        si = s ** -1
        z = [y[i] * si for i in range(4) if i != l]
        E = 3. * (z[0] * z[1] + z[0] * z[2] + z[1] * z[2])
        T = 27. * z[0] * z[1] * z[2]
        Ep, Tp = [one], [one]
        for _ in range(max(r[0] for r in ang)):
            Ep.append(Ep[-1] * E)
        for _ in range(max(r[1] for r in ang)):
            Tp.append(Tp[-1] * T)
        Ah = []
        for hh, row in enumerate(ang):
            q = one * 0.
            for d in range(hh + 1):
                q = q + (row[2 + d] / DEN) * (Ep[ang[d][0]] * Tp[ang[d][1]])
            Ah.append(q)
        cache = {}
        for m, hh, pw, r, w, c in poles:
            if (m, pw, r, w) not in cache:
                q = s ** (m / DEN) * y[l] ** pw
                if r:
                    q = q * (one + (DEN / w) * s) ** (-r)
                cache[m, pw, r, w] = q
            out = out + (c / DEN) * cache[m, pw, r, w] * Ah[hh]
    return out


def body(v):
    """v: array (n,3) of square roots of y_1,y_2,y_3.  Physical data at (1,X)."""
    n = len(v)
    vj = [Jet(v[:, i].copy(), np.tile(np.eye(3)[i], (n, 1)), np.zeros((n, 3, 3))) for i in range(3)]
    ys = [a * a for a in vj]
    y = [1. - ys[0] - ys[1] - ys[2]] + ys
    pr = (1. - y[0]) * (1. - y[1]) * (1. - y[2]) * (1. - y[3]) * 3.
    q = pr ** LAM * polynomial(y) + 1.
    u0i = (1. - (1. - y[0]) ** LAM) ** -.5
    X = [vj[i] * ratio_L(y[i + 1]) ** .5 * u0i for i in range(3)]
    phi = q * u0i
    Jac = np.stack([x.g for x in X], 1)                    # dX_i/dv_j
    Ji = np.linalg.inv(Jac)
    grad = np.einsum('nj,nji->ni', phi.g, Ji)
    H = phi.h - sum(grad[:, l, None, None] * X[l].h for l in range(3))
    H = np.einsum('nji,njk,nkl->nil', Ji, H, Ji)
    return np.stack([x.c for x in X], 1), phi.c, grad, (H + H.transpose(0, 2, 1)) / 2, np.abs(np.linalg.det(Jac))


ok = []


def report(name, val, good):
    ok.append(bool(good))
    print(f"{'ok  ' if good else 'FAIL'} {name:<58s} {val}")


# (a) area ------------------------------------------------------------------
x1, w1 = np.polynomial.legendre.leggauss(26)
x1, w1 = (x1 + 1) / 2, w1 / 2
x2, w2 = np.polynomial.legendre.leggauss(16)
x2, w2 = (x2 + 1) / 2, w2 / 2
t, al, be = np.meshgrid(x1, x2, x2, indexing='ij')
W = (w1[:, None, None] * w2[None, :, None] * w2[None, None, :]).ravel()
t, al, be = t.ravel(), al.ravel(), be.ravel()
tm = 1 / np.sqrt(2 + al ** 2 + be ** 2)
r = tm * t ** 2
v = np.stack([r * al, r * be, r], 1)
Xp, q, grad, H, dj = body(v)
det = np.linalg.det(H)
area = 64 * 3 * np.sum(W * r ** 2 * tm * 2 * t * dj * q ** -3 * det ** .2)
report("affine area of the trial body (27.745246264...)", f"{area:.12f}", abs(area - 27.7452462648) < 2e-8)
report("smallest scaled Hessian eigenvalue on the grid",
       f"{(np.linalg.eigvalsh(H)[:, 0] / np.linalg.norm(Xp, axis=1) ** 2.5).min():.5f}", np.linalg.eigvalsh(H).min() > 0)

# (b), (c) -------------------------------------------------------------------
rng = np.random.default_rng(4)
de, k, rho, sg, ka = .08, 2.4, 152 / 875, 2 / 21, 3 / 19
f = lambda x: x ** .2 * (1 - x) ** .8
j = lambda y: (1 + y - np.sqrt((y + .6) ** 2 + .64)) / 2
p = lambda y: np.where(np.abs(y) < 1e-7, .2, j(y) / np.where(y == 0, 1, y))
G = lambda y: j(y) - np.log(f(p(y)))
K = lambda d: rho * (d + 9.5 - 10.5 * d ** sg)
dK = lambda d: rho * (1 - d ** (sg - 1))
I3 = np.eye(3)
aq = .36063434953565731
cst = f(7 / 19) * f(1 / 7) ** 2 * aq ** (12 / 95)
npt = 1500
zz = np.sort(rng.dirichlet([.6] * 3, npt), 1)
smax = 1 / (1 + zz[:, 2])
s = smax * rng.uniform(.02, 1, npt) ** 1.5
Xp, q, grad, H, dj = body(np.sqrt(s[:, None] * zz))
wt = np.concatenate([np.zeros((npt, 1)), Xp * grad / q[:, None]], 1)
wt[:, 0] = 1 - wt.sum(1)                              # omitted coordinate X_0 = 1
X4 = np.concatenate([np.ones((npt, 1)), Xp], 1)
ex = X4 ** (10 / 7) * wt ** (2 / 7)
xi = ex / ex.sum(1, keepdims=True)
smin, pmin, pmax, cnt = np.inf, 1., 0., 0
ths = np.linspace(-3, 3, 121)
for n in range(npt):
    w, xx = wt[n], xi[n]
    h = np.sqrt(w[1:])
    val, vec = np.linalg.eigh(I3 - np.outer(h, h))
    Jh, Jm = (vec * np.sqrt(val)) @ vec.T, (vec / np.sqrt(val)) @ vec.T
    Sc = np.diag(Xp[n] / h)
    A = Jm @ Sc @ H[n] @ Sc @ Jm / q[n]
    Pi = np.linalg.solve(6 * I3 + A, A)
    Pi = (Pi + Pi.T) / 2
    ev = np.linalg.eigvalsh(Pi)
    pmin, pmax = min(pmin, ev[0]), max(pmax, ev[-1])
    S = .2 * np.linalg.inv(Pi) - .8 * np.linalg.inv(I3 - Pi)
    fP = np.prod(f(ev))
    c = cst * xx ** 2 * (1 - xx) ** ka * np.prod(xx / w) ** de / fP
    b = ((2.32 + ka) * xx - 2.08) / .7
    V = np.vstack([-h, Jh])
    for trial in range(8):
        # admissible target: ordered chain with free exponents in [7/12, 7/2]
        order = np.argsort(-xx)
        wb = np.empty(4)
        wb[order[0]] = 1.
        ex_ = rng.uniform(7 / 12, 3.5, 3) if trial < 6 else rng.choice([7 / 12, 3.5], 3)
        for a_, b_, e_ in zip(order[:-1], order[1:], ex_):
            wb[b_] = wb[a_] * (xx[b_] / xx[a_]) ** e_
        wb /= wb.sum()
        if trial >= 6:                                  # close to equality
            wb = w ** .9 * wb ** .1
            wb /= wb.sum()
        r = wb / w
        d = (1 - wb) / (1 - w)
        d[0] = wb[1:].sum() / w[1:].sum()               # avoids cancellation
        z = (np.sqrt(w) * r) @ V
        N = (V.T * r) @ V - np.outer(z, z)
        F = [w[i] / (1 - w[i]) * np.outer(V[i], V[i]) for i in range(4)]
        E = sum(c[i] * dK(d[i]) * F[i] for i in range(4)) / .24
        ly = (Pi + .2 * I3) / .24
        Psi = -z @ S @ (Pi + .776 * I3) @ z + sum(
            c[i] * (K(d[i]) * (b[i] + k * (wb[i] - .25)) + dK(d[i]) * np.trace(ly @ F[i] @ (N - d[i] * I3)))
            for i in range(4))
        T = (S + E) @ N
        L = 1 + de * np.sum(r - 1) + Psi - np.trace(Pi @ T)
        lam = np.linalg.eigvals(T).real                 # = eigenvalues of D
        v_ = np.array([math.exp(t) * L - 1 - t + G(math.exp(t) * lam).sum() for t in ths])
        gapl = v_.min() - de * np.log(r).sum() + math.log(fP)
        dist = np.sum((r - 1) ** 2) / (1 + r.sum())
        smin = min(smin, gapl / min(1, dist))
        cnt += 1
report("spectrum of Pi at sampled points inside [.12,.5]", f"[{pmin:.4f}, {pmax:.4f}]", .122 < pmin and pmax < .498)
report(f"min log gap / min(1, distance), {cnt} samples", f"{smin:.4f}", smin > 0)
print(f"{sum(ok)} of {len(ok)} tests passed")
sys.exit(0 if all(ok) else 1)
