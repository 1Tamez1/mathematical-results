#!/usr/bin/env python3
"""Numerical sanity checks for the manuscript
   "Uniqueness of the maximal affine body in dimension three, and limit shapes
    of random points and lattice polytopes".

What is tested (deterministic, fixed seeds, well under a minute):
  1. the section formula  Omega(L)/sqrt(l) = int int (-h_ss)^{1/4}(h+h_tt)^{3/4}
     on tilted ellipsoids, against the closed value 4 pi sqrt(abc);
  2. the same formula for interpolants Q of two ellipsoids, against a direct
     computation of Gauss curvature and area from finite differences of the
     boundary parametrisation, and the concavity inequality for Omega/sqrt(l);
  3. the exponent identities, and the tile, child-map and normalisation algebra;
  4. the separation inequality between different children, and the certificate
     inequality used in the lower bound;
  5. the bound  #(sites in D\\P) <= d! (|D|-|P|)  for random lattice polytopes;
  6. the one-dimensional inequalities used in the stability estimate.

This is evidence, not proof. No statement in the manuscript depends on it.
Run:  uv run --with numpy --with scipy python check_identities.py
"""
from fractions import Fraction as Fr
from math import factorial, pi, sqrt
import numpy as np
from scipy.spatial import ConvexHull

rng = np.random.default_rng(20261220)
ok = True


def report(name, cond, detail=""):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name + ("  " + detail if detail else ""))


# ---------------------------------------------------------------- sections
def ellipsoid(M, c):
    """Data for {c + M x : |x|<=1}, e = e_3: lowest height a, width l and the
    section support function h(s,theta)."""
    row = M[2]
    lam = np.linalg.norm(row)
    a, l = c[2] - lam, 2 * lam
    k = row / lam                              # height = c_3 + lam (k.x)
    P = np.eye(3) - np.outer(k, k)
    B, c2, drift = M[:2] @ P, c[:2], M[:2] @ k

    def h(s, th):
        n = np.array([np.cos(th), np.sin(th)])
        rad = np.sqrt(np.einsum('i...,i...->...', np.tensordot(B.T, n, 1),
                                np.tensordot(B.T, n, 1)))
        sig = 2 * s - 1                        # k.x = sig
        return (np.tensordot(c2, n, 1) + sig * np.tensordot(drift, n, 1)
                + np.sqrt(4 * s * (1 - s)) * rad)
    return a, l, h


def grid(ns, nt, cut=0.0):
    """Gauss nodes in s in [cut,1-cut] (cosine substitution), uniform theta."""
    x, w = np.polynomial.legendre.leggauss(ns)
    p0 = np.arccos(1 - 2 * cut)
    ph = p0 + (x + 1) / 2 * (pi - 2 * p0)      # s = (1-cos ph)/2
    s = (1 - np.cos(ph)) / 2
    ws = w * (pi - 2 * p0) / 2 * np.sin(ph) / 2
    return s, ws, np.arange(nt) * 2 * pi / nt


def omega_by_sections(h, l, ns=240, nt=256, cut=0.0):
    s, ws, th = grid(ns, nt, cut)
    S, T = np.meshgrid(s, th, indexing='ij')
    ds = 1e-2 * S * (1 - S)
    H = h(S, T)
    hss = (h(S + ds, T) - 2 * H + h(S - ds, T)) / ds**2
    k = np.fft.fftfreq(nt, 1 / nt)             # spectral derivative in theta
    J = np.fft.ifft(np.fft.fft(H, axis=1) * (1 - k**2), axis=1).real
    assert (hss < 0).all() and (J > 0).all()
    f = (-hss)**0.25 * J**0.75
    return sqrt(l) * float((ws @ f).sum() * 2 * pi / nt)


def omega_direct(h, l, ns=160, nt=200, cut=0.0):
    """Area and curvature by finite differences of X(s,theta); does not use
    the closed formula for the integrand."""
    s, ws, th = grid(ns, nt, cut)
    S, T = np.meshgrid(s, th, indexing='ij')

    def X(S, T):
        d = 1e-4
        ht = (h(S, T + d) - h(S, T - d)) / (2 * d)
        H = h(S, T)
        return np.array([H * np.cos(T) - ht * np.sin(T),
                         H * np.sin(T) + ht * np.cos(T), l * S])
    ds, dt = 1e-2 * S * (1 - S), 5e-3
    X0 = X(S, T)
    Xs = (X(S + ds, T) - X(S - ds, T)) / (2 * ds)
    Xt = (X(S, T + dt) - X(S, T - dt)) / (2 * dt)
    Xss = (X(S + ds, T) - 2 * X0 + X(S - ds, T)) / ds**2
    Xtt = (X(S, T + dt) - 2 * X0 + X(S, T - dt)) / dt**2
    Xst = (X(S + ds, T + dt) - X(S + ds, T - dt) - X(S - ds, T + dt)
           + X(S - ds, T - dt)) / (4 * ds * dt)
    N = np.cross(Xs, Xt, axis=0)
    area = np.linalg.norm(N, axis=0)
    N = N / area
    dot = lambda a, b: (a * b).sum(0)
    K = ((dot(N, Xss) * dot(N, Xtt) - dot(N, Xst)**2)
         / (dot(Xs, Xs) * dot(Xt, Xt) - dot(Xs, Xt)**2))
    f = np.abs(K)**0.25 * area
    return float((ws @ f).sum() * 2 * pi / nt)


worst1 = worst2 = 0.0
gap = np.inf
for _ in range(6):
    dat = []
    for i in range(2):
        M = np.eye(3) + 0.45 * rng.normal(size=(3, 3))
        while np.linalg.cond(M) > 5:           # keep the grids well resolved
            M = np.eye(3) + 0.45 * rng.normal(size=(3, 3))
        c = rng.normal(size=3)
        a, l, h = ellipsoid(M, c)
        om = omega_by_sections(h, l)
        exact = 4 * pi * sqrt(abs(np.linalg.det(M)))
        worst1 = max(worst1, abs(om / exact - 1))
        dat.append((l, h, exact))
    (l0, h0, o0), (l1, h1, o1) = dat
    t = rng.uniform(0.2, 0.8)
    ht = lambda s, th: (1 - t) * h0(s, th) + t * h1(s, th)
    lt = (1 - t) * l0 + t * l1
    oQ = omega_by_sections(ht, lt)
    worst2 = max(worst2, abs(omega_direct(ht, lt, cut=0.01)
                             / omega_by_sections(ht, lt, cut=0.01) - 1))
    gap = min(gap, oQ / sqrt(lt) - (1 - t) * o0 / sqrt(l0) - t * o1 / sqrt(l1))
report("section formula on tilted ellipsoids", worst1 < 2e-3, f"max rel err {worst1:.1e}")
report("section formula vs direct curvature on interpolants", worst2 < 1e-2,
       f"max rel err {worst2:.1e}")
report("concavity of Omega/sqrt(width)", gap > -1e-2, f"min gap {gap:.3e}")

# ---------------------------------------------------------------- exponents
for d in range(2, 9):
    q = d - 1
    b, be, tau, a = Fr(q, d + 1), Fr(1, d + 1), Fr(d * q, d + 1), Fr(2, q)
    assert q * (1 - b) == 2 * b and b / 2 == Fr(1, 2) - be and 1 / (1 + a) == b
    assert (q + 2) * be == 1 and tau * Fr(d + 1, d) == q and (d + 1) * b == q
    assert Fr(1, d + 1) + Fr(d * (d - 2), d + 1) == Fr((d - 1)**2, d + 1)
report("exponent identities d=2..8", True)

# ---------------------------------------------------------------- algebra
err = 0.0
for d in (2, 3, 4, 5):
    q = d - 1
    for _ in range(50):
        A = rng.normal(size=(q, q))
        G = A @ A.T + 0.2 * np.eye(q)
        ev, U = np.linalg.eigh(G)
        Gh, Gmh = U @ np.diag(ev**.5) @ U.T, U @ np.diag(ev**-.5) @ U.T
        p, h = rng.normal(size=q), rng.uniform(0.01, 1)
        Psi = np.zeros((d, d))
        Psi[:q, :q], Psi[q, :q], Psi[q, q] = h * Gmh, h * p @ Gmh, h * h
        V = h**(d + 1) / sqrt(np.linalg.det(G))
        err = max(err, abs(np.linalg.det(Psi) / V - 1))
        S = np.eye(d); S[q, :q] = -p
        B = np.diag([h**(1 / d)] * q + [h**(-q / d)])
        D = np.eye(d); D[:q, :q] = Gh
        D *= np.linalg.det(G)**(-1 / (2 * d))
        Z = V**(1 / d) * np.linalg.inv(Psi)
        err = max(err, np.abs(Z - D @ B @ S).max() / np.abs(Z).max())
        P = h**q / sqrt(np.linalg.det(G))
        err = max(err, abs(V**(q / (d + 1)) / (P * np.linalg.det(G)**(1 / (d + 1))) - 1))
report("tile map, normalised lattice, V^b = P det(G)^beta", err < 1e-9, f"{err:.1e}")

# ---------------------------------------------------------------- separation
m1 = m2 = np.inf
for eps in (0.001, 0.01, 0.05, 0.1):
    for t in (1e-3, 1e-1):
        r = np.linspace(8 * t * eps, 3, 4001)
        m1 = min(m1, ((r * r / 2 - 2 * t * eps * r - 8 * t * t * eps * eps) / (t * eps)**2).min())
for sg in (0.01, 0.1, 0.24):
    eta = sg / 100
    r = np.linspace(sg / 2, 4, 4001)
    m2 = min(m2, (r * r / 2 - eta * r - 5 * eta**2).min())
    r = np.linspace(0, 1, 100001)
    g = r * r / 2 - eta * r - 5 * eta**2
    assert -g.min() <= 6 * eta**2 and r[g <= 0].max() < 5 * eta
report("child separation >= 8 (t eps)^2", m1 >= 8 - 1e-9, f"min {m1:.4f}")
report("certificate positive on the tile boundary", m2 > 0)

# ---------------------------------------------------------------- site count
bad = 0
for d, box, trials in ((2, 9, 60), (3, 5, 40)):
    L = np.stack(np.meshgrid(*[np.arange(-box, box + 1)] * d), -1).reshape(-1, d)
    for _ in range(trials):
        pts = L[rng.choice(len(L), d + 1 + rng.integers(0, 4), replace=False)]
        if np.linalg.matrix_rank(pts[1:] - pts[0]) < d:
            continue
        P = ConvexHull(pts)
        D = ConvexHull(np.vstack([pts, rng.uniform(-box, box, size=(3, d))]))
        inside = lambda H: (L @ H.equations[:, :-1].T + H.equations[:, -1] <= 1e-9).all(1)
        n = (inside(D) & ~inside(P)).sum()
        bad += n > factorial(d) * (D.volume - P.volume) + 1e-9
report("sites in D\\P at most d!(|D|-|P|)", bad == 0)

# ---------------------------------------------------------------- stability
x = np.linspace(-0.999, 0.999, 20001)
c1 = ((1 + x)**-.5 + (1 - x)**-.5) / 2 - 1 - 3 * x * x / 8
de = np.linspace(1e-9, 0.5, 20001)
c2 = 1 + 8 * de - (1 - de)**-2
y = np.linspace(0, 1, 2001)
c3 = 1 + 7 * y - (1 + y)**3
c4 = 94 * de**.25 - 4 / np.ceil(de**-.25) - 40 * de**.5 * np.ceil(de**-.25) - 10 * de**.5
report("elementary inequalities in the stability proof",
       min(c1.min(), c2.min(), c3.min(), c4.min()) > -1e-12)
print("ALL PASS" if ok else "SOME FAILED")
raise SystemExit(0 if ok else 1)
