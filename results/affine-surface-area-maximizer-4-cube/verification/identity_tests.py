#!/usr/bin/env python3
"""Numerical tests of the algebraic identities used in
"The maximal affine body of the four-dimensional cube".

Every test evaluates both sides of an identity or inequality of the paper at
pseudo-random data (fixed seed).  This is evidence that formulas were copied
and expanded correctly.  It is not part of any proof and it is not the
certificate of the paper, which lives in certificates/.

Run:  python3 identity_tests.py        (needs numpy and mpmath, < 1 minute)
"""
import math
import json
import os
import sys
from fractions import Fraction

import mpmath as mp
import numpy as np

rng = np.random.default_rng(20261220)
a, al, be, k, de, B0 = .2, .8, .2, 2.4, .08, .7
rho, sg, ka = 152 / 875, 2 / 21, 3 / 19
I3 = np.eye(3)
results = []


def report(name, err, tol):
    ok = bool(err <= tol)
    results.append(ok)
    print(f"{'ok  ' if ok else 'FAIL'} {name:<66s} {err:.2e} (tol {tol:.0e})")


def sym(x):
    return (x + x.T) / 2


def fun(x, f):
    v, q = np.linalg.eigh(sym(x))
    return (q * f(v)) @ q.T


def sqrtm(x):
    return fun(x, np.sqrt)


def f(x):
    return x ** .2 * (1 - x) ** .8


def ff(y):
    return np.linalg.det(y) ** .2 * np.linalg.det(I3 - y) ** .8


def p(y):
    """unique q in (0,1) with (1/5-q)/(q(1-q)) = y"""
    r = np.sqrt((y + .6) ** 2 + .64)
    # y p(y) = (1+y-r)/2, written without cancellation at y=0
    return np.where(np.abs(y) < 1e-5, .2 - .16 * y, (1 + y - r) / (2 * np.where(y == 0, 1, y)))


def j(y):
    return (1 + y - np.sqrt((y + .6) ** 2 + .64)) / 2


def G(y):
    q = p(y)
    return y * q - np.log(f(q))


def K(d):
    return rho * (d + 9.5 - 10.5 * d ** sg)


def dK(d):
    return rho * (1 - d ** (sg - 1))


def simplex(conc=1.):
    w = rng.dirichlet([conc] * 4)
    w = np.maximum(w, 1e-3)
    w /= w.sum()
    i = int(np.argmax(w))
    w[[0, i]] = w[[i, 0]]
    return w


def matrix01(lo=.05, hi=.95):
    q, _ = np.linalg.qr(rng.normal(size=(3, 3)))
    return (q * rng.uniform(lo, hi, 3)) @ q.T


class Data:
    """one random set of reference/target data, label 0 omitted"""

    def __init__(self, near=None):
        w = self.w = simplex()
        wb = self.wb = simplex() if near is None else None
        if near is not None:
            wb = w * np.exp(near * rng.normal(size=4))
            self.wb = wb = wb / wb.sum()
        xi = self.xi = simplex()
        self.Pi = matrix01(.1, .5)
        self.r = wb / w
        self.d = (1 - wb) / (1 - w)
        cst = rng.uniform(.2, 1.)
        self.c = cst * xi ** 2 * (1 - xi) ** ka * np.prod(xi / w) ** de / ff(self.Pi)
        self.b = ((2.32 + ka) * xi - 2.08) / .7
        u = w[1:]
        self.P = 1 - w[0]
        h = np.sqrt(u)
        self.g = h / math.sqrt(self.P)
        self.J = I3 - np.outer(h, h)
        self.Jh = sqrtm(self.J)
        self.Jmh = np.linalg.inv(self.Jh)
        self.v = np.vstack([-h, self.Jh])        # rows v_0,...,v_3
        self.F = [w[i] / (1 - w[i]) * np.outer(self.v[i], self.v[i]) for i in range(4)]
        hb = np.sqrt(wb[1:])
        Jb = I3 - np.outer(hb, hb)
        self.Bs = self.Jmh @ np.diag(np.sqrt(self.r[1:])) @ sqrtm(Jb)
        self.S = .2 * np.linalg.inv(self.Pi) - .8 * np.linalg.inv(I3 - self.Pi)
        self.z = sum(math.sqrt(w[i]) * self.r[i] * self.v[i] for i in range(4))
        self.N = sum(self.r[i] * np.outer(self.v[i], self.v[i]) for i in range(4)) - np.outer(self.z, self.z)
        self.E = sum(self.c[i] * dK(self.d[i]) * self.F[i] for i in range(4)) / .24
        self.D = self.Bs.T @ (self.S + self.E) @ self.Bs
        self.T = sym((self.S + self.E) @ self.N)
        self.lPi = (self.Pi + .2 * I3) / .24
        psi = -self.z @ self.S @ (self.Pi + .776 * I3) @ self.z
        for i in range(4):
            psi += self.c[i] * (K(self.d[i]) * (self.b[i] + k * (wb[i] - .25)) + dK(self.d[i]) *
                                np.trace(self.lPi @ self.F[i] @ (self.N - self.d[i] * I3)))
        self.Psi = psi
        self.L = 1 + de * np.sum(self.r - 1) + psi - np.trace(self.Pi @ self.T)

    def gap_matrix(self, Y):
        return self.L + np.trace(self.D @ Y) - np.prod(self.r) ** de * ff(Y) / ff(self.Pi)

    def gap_expanded(self, Y):
        """second expansion of the gap, before symmetrization"""
        w, r, d, v = self.w, self.r, self.d, self.v
        W = self.Bs @ Y @ self.Bs.T
        jS = self.Pi @ self.S
        val = .68 + sum(r[i] * (de - v[i] @ jS @ v[i]) for i in range(4)) - .776 * self.z @ self.S @ self.z
        for i in range(4):
            Di = np.outer(v[i], v[i]) / (1 - w[i])
            ell = np.trace(Di @ self.lPi)
            val += self.c[i] * (K(d[i]) * (self.b[i] + k * (self.wb[i] - .25)) +
                                d[i] * dK(d[i]) * (self.wb[i] / 1.2 - w[i] * ell))
        return val + np.trace((self.S + self.E) @ W) - np.prod(r) ** de * ff(Y) / ff(self.Pi)

    def gap_definition(self, Y):
        """tangent gap of Phi at the paired data plus the four corrections"""
        w, wb = self.w, self.wb
        Ai = np.diag(np.sqrt(w[1:])) @ self.Jh           # inverse of the congruence A
        L0 = Ai @ self.lPi @ Ai.T
        Lb = Ai @ (self.Bs @ ((Y + .2 * I3) / .24) @ self.Bs.T) @ Ai.T
        x, xb = w[1:] - .25, wb[1:] - .25

        def logPhi(x_, h_):
            u_ = x_ + .25
            P_ = np.diag(u_) - np.outer(u_, u_)
            L_ = h_ + k * np.outer(x_, x_)
            sl = np.linalg.slogdet
            return (-(al + .12) * sl(P_)[1] + al * sl(P_ - a * L_)[1] + be * sl((1 + a) * L_ - P_)[1])
        h0, hb = L0 - k * np.outer(x, x), Lb - k * np.outer(xb, xb)
        eps = 1e-5
        der = lambda s: logPhi(x + s * (xb - x), h0 + s * (hb - h0))
        dlog = (8 * (der(eps) - der(-eps)) - (der(2 * eps) - der(-2 * eps))) / (12 * eps)
        val = 1 + dlog - math.exp(logPhi(xb, hb) - logPhi(x, h0))
        Lj = np.concatenate([[L0.sum()], np.diag(L0)])
        Lbj = np.concatenate([[Lb.sum()], np.diag(Lb)])
        for i in range(4):
            val += self.c[i] * (K(self.d[i]) * (self.b[i] + k * (wb[i] - .25)) + self.d[i] * dK(self.d[i]) *
                                (Lbj[i] / (1 - wb[i]) - Lj[i] / (1 - w[i])))
        return val


# 1. frame identities -------------------------------------------------------
err = 0
for _ in range(50):
    x = Data()
    gram = x.v @ x.v.T
    err = max(err, abs(gram - (np.eye(4) - np.sqrt(np.outer(x.w, x.w)))).max(),
              abs(np.sqrt(x.w) @ x.v).max(), abs(x.v.T @ x.v - I3).max(),
              abs(x.N - x.Bs @ x.Bs.T).max(),
              abs(np.trace(x.N) - (x.r.sum() - 1 - x.z @ x.z)),
              abs(np.linalg.det(x.N) / np.prod(x.r) - 1),
              abs(x.z @ x.z - np.sum(x.w * (x.r - 1) ** 2)))
    for i in range(4):
        err = max(err, abs(x.N @ x.v[i] - x.r[i] * (x.v[i] - math.sqrt(x.w[i]) * x.z)).max(),
                  abs(np.trace(x.F[i] @ x.N) - x.wb[i] * x.d[i]))
report("frame identities, N = B B^t, det N, tr N, |z|^2", err, 1e-9)

# 2. three forms of the comparison function ---------------------------------
e1 = e2 = 0
for _ in range(60):
    x, Y = Data(), matrix01(.02, .98)
    m = x.gap_matrix(Y)
    sc = 1 + abs(m)
    e1 = max(e1, abs(m - x.gap_definition(Y)) / sc)
    e2 = max(e2, abs(m - x.gap_expanded(Y)) / sc)
report("gap: definition by Phi against affine-minus-determinant form", e1, 1e-6)
report("gap: affine-minus-determinant form against second expansion", e2, 1e-9)

# 3. equality case ----------------------------------------------------------
e1 = e2 = 0
for _ in range(20):
    x = Data(near=0.)
    e1 = max(e1, abs(x.gap_matrix(x.Pi)))
    q = np.linalg.eigvalsh(x.T - x.S)
    e2 = max(e2, abs(q).max())
report("equal weights: gap vanishes at Y = Pi", e1, 1e-12)
report("equal weights: T = D = S", e2, 1e-12)

# 4. scalar functions p, j, G ----------------------------------------------
y = np.concatenate([np.linspace(-60, 60, 4001), rng.normal(size=500)])
q = p(y)
h = 1e-5
report("slope equation (1/5-p)/(p(1-p)) = y", np.max(np.abs((.2 - q) / (q * (1 - q)) - y) / (1 + np.abs(y))), 1e-8)
dj = (j(y + h) - j(y - h)) / (2 * h)
dp = (p(y + h) - p(y - h)) / (2 * h)
report("0 < j' < 1", max(0., -dj.min(), dj.max() - 1), 1e-7)
report("-0.29 <= p' <= 0", max(0., dp.max(), -.29 - dp.min()), 1e-7)
b = rng.uniform(-6, 6, 4000)
yy = -2.5 + np.exp(rng.uniform(-5, 5, 4000))
viol = G(b) + p(b) * (yy - b) - p(b) * (yy - b) ** 2 / (yy + 2.5) - G(yy)
report("reciprocal tangent bound for G", max(0., viol.max()), 1e-9)
pp = np.linspace(1e-3, 1 - 1e-3, 2000)
lhs = .2 / pp + .8 * (1 + pp) / (1 - pp) ** 2 - 2.5
report("(2-p)(5p-1)^2/(10p(1-p)^2) identity",
       np.max(np.abs(lhs - (2 - pp) * (5 * pp - 1) ** 2 / (10 * pp * (1 - pp) ** 2)) / (1 + np.abs(lhs))), 1e-10)
u, s = np.exp(rng.normal(0, 2, 5000)), np.exp(rng.normal(0, 2, 5000))
ds = (u - s) ** 2 * (7 * s + 8 * u) / (3 * (s * s + 6 * s * u + 3 * u * u))
report("rational lower bound for relative entropy",
       max(0., np.max((ds - (u - s - s * np.log(u / s))) / (u + s))), 1e-12)

# 5. replacement of D by T, the scale bound, the product test ----------------


def ratio_min(L, M, samples=200):
    """min over Y of (L + M:Y)/ff(Y) by the scalar representation"""
    lam = np.linalg.eigvalsh(M)
    best = np.inf
    for th in np.linspace(-8, 8, 4001):
        t = math.exp(th)
        best = min(best, t * L - 1 - th + G(t * lam).sum())
    return best                      # = log of the minimum, up to grid error


bad = bad2 = bad3 = 0
n = 0
while n < 40:
    x = Data(near=.5)
    if x.L + np.minimum(np.linalg.eigvalsh(x.T), 0).sum() <= 1e-2:
        continue
    n += 1
    lD, lT = ratio_min(x.L, x.D), ratio_min(x.L, x.T)
    bad = max(bad, lT - lD)
    lam = np.linalg.eigvalsh(x.T)
    m = x.L + np.minimum(lam, 0).sum()
    W = x.L + j(lam).sum() - 1
    if W < m:
        low = x.L - 1 + G(lam).sum() - W * W / (2 * m - max(0, W))
        bad2 = max(bad2, low - lT)
    prod = 0.
    for mask in range(8):
        bits = [(mask >> i) & 1 for i in range(3)]
        prod += .2 ** sum(bits) * .8 ** (3 - sum(bits)) * math.log(x.L + np.dot(bits, lam))
    bad3 = max(bad3, prod - 3 * math.log(f(.2)) - lT)
report("min ratio with D is at least min ratio with T", bad, 1e-5)
report("lower bound after optimizing the scale", bad2, 1e-5)
report("eight-vertex product lower bound", bad3, 1e-5)

# 6. two-sided comparison: matrix Bregman bounds -----------------------------
bad = 0
for _ in range(300):
    S0, e, Dm = sym(rng.normal(size=(3, 3))), .3 * sym(rng.normal(size=(3, 3))), sym(rng.normal(size=(3, 3)))
    S = S0 + e

    def Breg(X):
        return np.sum(G(np.linalg.eigvalsh(X + Dm))) - np.sum(G(np.linalg.eigvalsh(X))) - np.trace(fun(X, p) @ Dm)
    bad = max(bad, math.exp(2.5 * np.linalg.norm(e)) * Breg(S0) - Breg(S))
report("change of base in the Bregman term", max(0., bad), 1e-10)

# 7. near-axis algebra -------------------------------------------------------
e1 = e2 = 0
for _ in range(40):
    x, lam = Data(), math.exp(rng.normal())
    H = np.outer(x.z, x.z) * lam
    n_ = x.g
    R, z0, d = lam * x.N, lam * x.r[0], x.d[0]
    e1 = max(e1, abs(n_ @ R @ n_ - z0 * d) / (1 + z0 * d),
             abs(np.linalg.det(R) / (lam ** 3 * np.prod(x.r)) - 1),
             abs(np.trace(R) - lam * (x.r.sum() - 1) + np.trace(H)) / (1 + np.trace(R)),
             abs(x.z - math.sqrt(x.P / x.w[0]) * (R / z0 - I3) @ n_).max())
    A_ = sym(rng.normal(size=(3, 3)))
    nn = rng.normal(size=3)
    nn /= np.linalg.norm(nn)
    hh = rng.normal() * 2
    q0 = nn @ fun(A_, p) @ nn
    m_ = .2 / q0 - .8 / (1 - q0)
    lo = G(m_ - hh) - G(m_)
    e2 = max(e2, lo - (G(np.linalg.eigvalsh(A_ - hh * np.outer(nn, nn))).sum() - G(np.linalg.eigvalsh(A_)).sum()))
report("scaled frame identities near an axis", e1, 1e-9)
report("trace inequality for a rank-one update", max(0., e2), 1e-9)

# 8. limiting algebra at a contact -------------------------------------------
bad = 0.
prad, ptr, lr = 7 / 19, 1 / 7, 45 / 19
for _ in range(4000):
    nn = np.abs(rng.normal(size=3))
    nn /= np.linalg.norm(nn)
    X = np.diag(np.exp(rng.normal(0, 1.5, 3)))
    Y = matrix01(.001, .999)
    d = nn @ X @ nn
    Xh = np.sqrt(X)
    nb = Xh @ nn / math.sqrt(d)
    qq = nb @ Y @ nb
    C = (I3 + 35 * Y) / 75
    W = Xh @ C @ Xh
    Pi0 = ptr * I3 + (prad - ptr) * np.outer(nn, nn)
    ell = (a + qq) / .24
    val = (1 - 3 * de + de * d + lr * K(d) - rho * d ** sg * (ell - lr) + np.trace(W) - nn @ W @ nn
           - np.linalg.det(X) ** de * ff(Y) / ff(Pi0))
    low = .84 * (1 + sg * (d - 1) - d ** sg) + lr * K(d)
    bad = max(bad, low - val, -low)
report("contact model: gap >= explicit nonnegative function of d", bad, 1e-9)

# 9. transverse determinant ---------------------------------------------------
bad = 0.
for _ in range(200):
    x = Data()
    Sh = x.Jmh @ x.S @ x.Jmh
    diag = np.diag(x.c[1:] * x.w[1:] * dK(x.d[1:]) / (.24 * (1 - x.w[1:])))
    Hh = 20.
    M_ = Sh + diag + Hh * np.outer(x.g, x.g)
    aa = np.linalg.eigvalsh(M_)[0]
    if aa <= 0:
        continue
    lam = np.linalg.eigvalsh(x.D)[::-1]
    bb = x.wb[0] * max(0., (Hh - aa) * x.d[0] - x.c[0] * x.d[0] * dK(x.d[0]) / .24)
    bad = max(bad, (aa ** 2 * np.prod(x.r[1:]) / x.d[0]) / (lam[0] * lam[1]) - 1, -bb - lam[2])
    A5 = Sh + diag + x.c[0] / .24 * dK(x.d[0]) * np.outer(x.g, x.g)
    B5 = np.diag(1 / x.r[1:]) + x.P / x.wb[0] * np.outer(x.g, x.g)
    ge = np.sort(np.linalg.eigvals(np.linalg.solve(B5, A5)).real)[::-1]
    bad = max(bad, np.max(np.abs(ge - lam)) / (1 + np.abs(lam).max()))
report("transverse determinant and generalized eigenvalues", bad, 1e-7)

# 10. logarithmic support formulas on explicit bodies ------------------------
# unit ball: F = H/2, area 2 pi^2, via the Dirichlet integral
val = 16 / 8 * math.gamma(.5) ** 4 / math.gamma(2)
report("area formula on the Euclidean ball, 2 pi^2", abs(val - 2 * math.pi ** 2), 1e-12)
# contact expansion of the gradient from the gauge 1 + C|x|^{9/2}
C = .0801
err = []
for s in (1e-5, 1e-6):
    t = rng.uniform(.2, 1, 3)
    X = t * s / np.linalg.norm(t)
    gauge = 1 + C * np.linalg.norm(X) ** 4.5
    grad = 4.5 * C * np.linalg.norm(X) ** 2.5 * X
    w = X * grad / gauge
    lhs = np.log(X)
    rhs = .5 * np.log(w) - 5 / 18 * math.log(w.sum()) - 2 / 9 * math.log(4.5 * C)
    err.append(np.max(np.abs(lhs - rhs)))
report("gradient expansion at a contact", max(err), 1e-8)

# 11. divergence identity for the four corrections ---------------------------
mp.mp.dps = 40


def logsupport(theta, eps):
    """smooth symmetric test function F on the simplex with F''>0 (chart w0 omitted)"""
    def F_(u):
        w = [1 - u[0] - u[1] - u[2], u[0], u[1], u[2]]
        return theta * sum(t * mp.log(t) for t in w) + eps * (sum(t * t for t in w) - 1)
    return F_


def H_(u):
    w = [1 - u[0] - u[1] - u[2], u[0], u[1], u[2]]
    return sum(t * mp.log(t) for t in w)


def dual(F_, pvec):
    g = lambda *u: F_(u) + mp.mpf('0.2') * H_(u)
    eqs = [lambda *u, i=i: mp.diff(g, u, tuple(int(i == l) for l in range(3))) - pvec[i] for i in range(3)]
    sol = mp.findroot(eqs, (mp.mpf('.25'),) * 3, tol=1e-25)
    u = [sol[i] for i in range(3)]
    psi = sum(pvec[i] * (u[i] - mp.mpf('.25')) for i in range(3)) - g(*u)
    V = mp.matrix(3, 3)
    for i in range(3):
        for l in range(3):
            idx = [0, 0, 0]
            idx[i] += 1
            idx[l] += 1
            V[i, l] = mp.diff(g, tuple(u), tuple(idx))
    return u, psi, V ** -1


FM, FN = logsupport(mp.mpf('.5'), mp.mpf('.05')), logsupport(mp.mpf('.45'), mp.mpf('.1'))
p0 = [mp.mpf('-.35'), mp.mpf('-.2'), mp.mpf('-.55')]


def field(t):
    """vbar A_0 K(d_0) along p0 + t e"""
    pv = [c + t for c in p0]
    uM, _, LM = dual(FM, pv)
    uN, psiN, LN = dual(FN, pv)
    ex = [mp.mpf(1)] + [mp.exp(c / mp.mpf('.7')) for c in pv]
    xi = [c / sum(ex) for c in ex]
    A0 = (xi[0] * xi[1] * xi[2] * xi[3]) ** mp.mpf('.08') * xi[0] ** 2 * (1 - xi[0]) ** (mp.mpf(3) / 19)
    sM, sN = sum(uM), sum(uN)
    d = sN / sM
    r_, g_ = mp.mpf(152) / 875, mp.mpf(2) / 21
    Kd = r_ * (d + mp.mpf('9.5') - mp.mpf('10.5') * d ** g_)
    Kp = r_ * (1 - d ** (g_ - 1))
    v = mp.exp(-mp.mpf('2.4') * psiN)
    e = lambda M_: sum(M_[i, l] for i in range(3) for l in range(3))
    bst = ((mp.mpf('2.32') + mp.mpf(3) / 19) * xi[0] - mp.mpf('2.08')) / mp.mpf('.7')
    w0b = 1 - sN
    pred = v * A0 * (Kd * (bst + mp.mpf('2.4') * (w0b - mp.mpf('.25'))) + d * Kp * (e(LN) / sN - e(LM) / sM))
    return v * A0 * Kd, pred


hh = mp.mpf('1e-6')
num = (field(hh)[0] - field(-hh)[0]) / (2 * hh)
report("directional derivative of the correction fields", float(abs(num - field(mp.mpf(0))[1])), 1e-10)

# 12. exact rational constants ------------------------------------------------
Q = Fraction
ok = True
tr, tt, aq = Q(2, 9), Q(1, 2), Q(1, 5)
pi = lambda t: aq * (1 - t) / (aq + t)
Sfun = lambda t: Q(1, 5) * Q(6, 5) / (1 - t) - Q(4, 5) * aq / t
ok &= pi(tr) == Q(7, 19) and pi(tt) == Q(1, 7)
ok &= (aq + tr) * Sfun(tr) == -Q(152, 875)
ok &= (aq + pi(tr)) / (aq * Q(6, 5)) == Q(45, 19)
ok &= 3 * Q(2, 25) * Q(45, 19) + 3 * Q(12, 5) / 4 == Q(45, 19)
ok &= 3 * Q(2, 25) / (aq + tr) * Q(2, 9) == Q(12, 95)
ok &= Q(2, 25) / Q(21, 25) == Q(2, 21) and Q(7, 10) / Q(6, 5) == Q(7, 12) and Q(7, 10) / aq == Q(7, 2)
report("rational constants of the contact model", 0. if ok else 1., 0.)

# 13. value of the maximum from the exact coefficients -------------------------
here = os.path.dirname(os.path.abspath(__file__))
path = os.path.join(here, "certificates", "data", "trial-gauge.json")
data = json.load(open(path))
vert = sum(3 * v * (int(j_ == 0) + (-1) ** n_ * int(i_ == 0)) for i_, j_, n_, v in data["jac"])
aqv = mp.mpf(9) / 2 * (mp.mpf(2) / 3) ** mp.mpf('4.5') * (mp.mpf(1) / 2 + mp.mpf(3) ** mp.mpf('2.25') * mp.mpf(vert) / mp.mpf(2) ** 114)
J0 = 32 * mp.pi / 7 * (7 / (2 * aqv ** 2)) ** mp.mpf('.2')
ok = (vert == -5443269490638072838341812714235 and
      mp.mpf('.36063434953565731370') < aqv < mp.mpf('.36063434953565731371') and
      mp.mpf('27.745246264839506') < J0 < mp.mpf('27.745246264839507'))
report("leading coefficient and mass value from the trial coefficients", 0. if ok else 1., 0.)

print(f"{sum(results)} of {len(results)} tests passed")
sys.exit(0 if all(results) else 1)
