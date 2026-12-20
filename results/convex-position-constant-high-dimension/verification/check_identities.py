#!/usr/bin/env python3
"""Numerical tests of identities used in "The convex-position constant in high
dimension".  Deterministic (fixed seed), runs in under a minute.

THIS SCRIPT IS EVIDENCE, NOT PROOF.  It tests
  [1] the normalization of the local constant against the planar value e^2/4;
  [2] the passage from the logarithmic form to the stated expansion (Stirling);
  [3] the angular moments of the squared simplex determinant;
  [4] the law of the empty-paraboloid simplex, by direct simulation;
  [5] the limiting mark law, the cost r-gamma and the Gumbel mean;
  [6] the Poisson contact identity and the change-of-measure inequality in toy cases;
  [7] the exponential integral in the lower bound, and the feasibility threshold;
  [8] the numerical bases in the variance estimate, and the cover count.
Requires numpy and scipy.  Run:  python3 check_identities.py
"""
import math
import numpy as np
from scipy import integrate, optimize, special

rng = np.random.default_rng(20261220)
EG = np.euler_gamma
fails = []


def report(name, got, want, tol):
    ok = abs(got - want) <= tol
    if not ok:
        fails.append(name)
    print(f"  {'ok  ' if ok else 'FAIL'} {name}: got {got:.6g}, expected {want:.6g} (tol {tol:.2g})")


def check(name, cond, info=""):
    if not cond:
        fails.append(name)
    print(f"  {'ok  ' if cond else 'FAIL'} {name} {info}")


g = lambda s: np.exp(-np.exp(-s))
lg = special.gammaln

print("[1] planar normalization")
n = 10**7
# Valtr: P_n(triangle) = 2^n (3n-3)! / ((n-1)!^3 (2n)!);  A(T)^3 = 54 |T|
lp = n * math.log(2) + lg(3 * n - 2) - 3 * lg(n) - lg(2 * n + 1)
report("triangle: n^2 P^{1/n} / 54", n**2 * math.exp(lp / n) / 54, math.e**2 / 4, 1e-4)
# convex chains: labelled volume |T|^n 2^n/(n!(n+1)!), affine length 2|T|^{1/3}
lc = n * math.log(2) - lg(n + 1) - lg(n + 2)
report("chains: n^2 V^{1/n} / 8", n**2 * math.exp(lc / n) / 8, math.e**2 / 4, 1e-4)
# Monte Carlo of the chain formula for n=2 (value 1/3): triangle with vertices (0,0),(1,0),(0,1),
# chain from (1,0) to (0,1), convex towards (0,0)
N = 400000
p = rng.random((N, 2, 2))
fl = p.sum(2) > 1
p[fl] = 1 - p[fl]
idx = np.argsort(p[:, :, 0], axis=1)
p = np.take_along_axis(p, idx[:, :, None], 1)
pts = np.concatenate([np.tile([[[0., 1.]]], (N, 1, 1)), p, np.tile([[[1., 0.]]], (N, 1, 1))], 1)
d = np.diff(pts, axis=1)
cr = d[:, :-1, 0] * d[:, 1:, 1] - d[:, :-1, 1] * d[:, 1:, 0]
report("chain probability n=2 (MC)", (cr > 0).all(1).mean(), 4 / (2 * 6), 4e-3)

print("[2] expansion")


def logom2q(q):  # log omega_q^{2/q}
    return (q * math.log(math.pi) / 2 - lg(q / 2 + 1)) * 2 / q


for q in (1e3, 1e4, 1e5, 1e6):
    c = 0.5 * math.exp((4 * math.log(q) - 2 * math.log(2) - 2 * EG) / q - logom2q(q))
    tgt = q + 5 * math.log(q) + math.log(math.pi / 4) - 2 * EG
    report(f"4 pi e c - expansion, q={q:.0e}", 4 * math.pi * math.e * c - tgt, 0, 20 * math.log(q)**2 / q)
    ub = 2 / q * math.log(q**2 / (2 * math.e)) + (1 - EG) / (q / 2)
    report("   upper parameter choice gives same exponent", q * ub,
           4 * math.log(q) - 2 * math.log(2) - 2 * EG, 1e-9)
# ball corollary: lim n^{2/(d-1)} P_n(B^d)^{1/n} = c_d (d om_d)^{(d+1)/(d-1)}/om_d
for q in (1e4, 1e5):
    d_ = q + 1
    lomd = d_ * math.log(math.pi) / 2 - lg(d_ / 2 + 1)
    lc = math.log(0.5) - logom2q(q) + (4 * math.log(q) - 2 * math.log(2) - 2 * EG) / q
    val = math.exp(lc + (d_ + 1) / (d_ - 1) * (math.log(d_) + lomd) - lomd)
    report(f"ball corollary, d={int(d_)}", 2 * val - d_ - 5 * math.log(d_), math.log(math.pi / 2) - 2 * EG,
           30 * math.log(d_)**2 / d_)

print("[3] squared simplex determinant (Monte Carlo)")
for q in (3, 5):
    N = 600000
    b = 0.6 + 0.8 * rng.random(q + 1)
    u = rng.standard_normal((N, q + 1, q))
    u *= np.sqrt(b)[None, :, None] / np.linalg.norm(u, axis=2, keepdims=True)
    D2 = np.linalg.det(np.concatenate([np.ones((N, q + 1, 1)), u], 2))**2
    want = math.factorial(q) / q**q * np.prod(b) * np.sum(1 / b)
    report(f"E Delta^2, q={q}", D2.mean() / want, 1, 0.012)
    dots = np.einsum('ni,ni->n', u[:, 0], u[:, 1])
    report(f"E[u0.u1 | Delta^2 weight], q={q}", (D2 * dots).mean() / D2.mean(), -2 / (q * np.sum(1 / b)), 5e-3)
    ell = rng.dirichlet(np.ones(q + 1), N)
    c2 = np.sum(np.einsum('ni,nij->nj', ell, u)**2, 1)
    report(f"E[r|c|^2], q={q}", q / 2 * (D2 * c2).mean() / D2.mean(),
           q / ((q + 1) * (q + 2)) * (b.sum() - (q + 1) / np.sum(1 / b)), 6e-3)

print("[4] direct simulation of the simplex over the origin")
for q, mu, a, reps in ((2, 1.0, 1.0, 2500), (3, 1.0, 1.0, 2500)):
    r = q / 2
    om = math.exp(q * logom2q(q) / 2)
    Mf = lambda H: mu * om * integrate.quad(lambda s: ((H - s) / r)**r * g(s), -a, H)[0]
    Hmax = optimize.brentq(lambda H: Mf(H) - 22, -a + 1e-6, 60)
    Rad = 2.2 * math.sqrt((Hmax + a) / r)
    G, lsq, res = [], [], []
    for _ in range(reps):
        k = rng.poisson(mu * om * Rad**q * (Hmax + a))
        y = rng.standard_normal((k, q))
        y *= (Rad * rng.random(k)**(1 / q) / np.linalg.norm(y, axis=1))[:, None]
        s = -a + (Hmax + a) * rng.random(k)
        keep = rng.random(k) < g(s)
        y, s = y[keep], s[keep]
        lift = s + r * (y**2).sum(1)
        sol = optimize.linprog(lift, A_eq=np.vstack([y.T, np.ones(len(s))]), b_eq=np.r_[np.zeros(q), 1.0],
                               method='highs-ds')
        I = np.where(sol.x > 1e-12)[0]
        if len(I) != q + 1:
            continue
        co = np.linalg.solve(np.hstack([y[I] * 2 * r, np.ones((q + 1, 1))]), lift[I])
        c, H = co[:q], co[q] + r * co[:q] @ co[:q]
        G.append(Mf(H))
        lsq.append((sol.x[I]**2).sum())
        res.append(sol.x[I] @ (r * (y[I]**2).sum(1)) - (H - sol.x[I] @ s[I] - r * c @ c))
    G = np.array(G)
    e = math.sqrt((q + 1) / len(G))
    check(f"simplex found in all runs, q={q}", len(G) == reps)
    report(f"mean of M(H), q={q}", G.mean(), q + 1, 4 * e)
    report(f"variance of M(H), q={q}", G.var(), q + 1, 0.5)
    report(f"mean of sum l_i^2 (uniform weights), q={q}", np.mean(lsq), 2 / (q + 2), 0.02)
    report(f"cost identity residual, q={q}", np.abs(res).max(), 0, 1e-8)

print("[5] marks and cost at large q")
gm = integrate.quad(lambda s: s * math.exp(-s - math.exp(-s)), -6, 60)[0]
report("int s e^{-s} g(s) ds", gm, EG, 1e-7)
for q in (1e3, 1e4, 1e5):
    r, a = q / 2, 2 * math.log(q)
    muom = q / math.e

    def mom(H, j, k):
        f = lambda s: s**k * math.exp((r + j) * math.log1p((H - s) / r - 1)) * g(s) if s < H else 0.0
        return muom * integrate.quad(f, -a, min(H, 80.0), limit=400, points=[-2, 0, 3, 10])[0]
    H = optimize.brentq(lambda H: mom(H, 0, 0) - q, r, r + 2)
    report(f"H - r at M(H)=q, q={q:.0e}", H - r, 1, 0.3 * math.log(q)**2 / q)
    mean = (mom(H, -1, 1) / mom(H, -1, 0) + q * mom(H, 0, 1) / mom(H, 0, 0)) / (q + 1)
    report(f"cost - r, q={q:.0e}", H - mean - 1 - r, -EG, 0.3 * math.log(q)**2 / q)

print("[6] toy cases of the Poisson comparison")
# class {c*phi : 0<=c<=1} on D=(0,1), phi = 1+y, W = phi.  E exp(lam*int f) must be 1+lam*int phi.
lam, Phi = 3.0, 1.5
tot = 0.0
N = 200000
k = rng.poisson(lam * 2, N)            # points in D x [0,2]
cmin = np.ones(N)
own = np.repeat(np.arange(N), k)
yy, tt = rng.random(k.sum()), 2 * rng.random(k.sum())
np.minimum.at(cmin, own, tt / (1 + yy))
report("contact identity (MC)", np.exp(lam * Phi * cmin).mean() / (1 + lam * Phi), 1, 0.01)
# change of measure with two sites, class c*(phi1,phi2), functional Lam*c
for Lam, L, aa in ((2.0, 2.0, 0.5), (6.0, 3.0, 1.0), (0.5, 4.0, -1.0)):
    ph = np.array([1.0, 1.7])
    m1 = 1500
    t = (np.arange(m1) + .5) * L / m1
    T1, T2 = np.meshgrid(t, t, indexing='ij')
    cc = np.minimum(1, np.minimum(T1 / ph[0], T2 / ph[1]))
    lhs = math.log(np.exp(Lam * cc).mean())
    ga, ha = np.exp(-np.exp(aa - t)), np.exp(aa - t)
    m = ga.mean() * L
    w = ga / ga.sum()
    cst = 2 * (math.log(m / L) + (w * ha * (1 + t)).sum())
    sup = np.maximum(0, Lam - ha[:, None] * ph[0] - ha[None, :] * ph[1])
    rhs = cst + (w[:, None] * w[None, :] * sup).sum()
    check(f"change of measure Lam={Lam}", lhs <= rhs + 1e-6, f"log Z={lhs:.4f} <= {rhs:.4f}")

print("[7] lower bound")
z, wz = np.polynomial.hermite_e.hermegauss(80)
wz = wz / wz.sum()
psi = lambda x: (1 + x * x) * special.ndtr(-x) - x * math.exp(-x * x / 2) / math.sqrt(2 * math.pi)
for t0 in (-1.0, 0.0, 1.5):
    v = integrate.quad(lambda a: math.exp(a) * psi((a + t0) / math.sqrt(2)), -60, 40, limit=400, points=[-5, 0, 5])[0]
    report(f"int e^a Psi_1((a+t)/sqrt2) da, t={t0}", v, math.exp(1 - t0), 1e-6)
T = 8.0
CT = integrate.quad(g, -T, 0)[0] + integrate.quad(lambda t: float(g(t)) - 1, 0, 50)[0]
report("C_T for T=8", CT, -EG, 1e-6)
q, T = 100, 1.0
r = q / 2
AT = 1 - math.exp(-math.exp(T))
thr = 1 / (2 * math.e * AT)
m = integrate.quad(g, -T, r)[0]


def feasible(beta, vmax=4.5):
    # sites in base annulus with a+t <= vmax (least favourable own height r); min norm x with sqrt(q) u.x <= b
    dmax = math.sqrt(1 + 2 * (vmax + T) / q)
    # bases and marks have intensity beta q^2 (d-measure of unit ball = 1) times g(t)/m on [-T,r]
    k = rng.poisson(beta * q * q * dmax**q * (r + T) / m)
    dd = dmax * rng.random(k)**(1 / q)
    t = -T + (r + T) * rng.random(k)
    keep = rng.random(k) < g(t)
    a = r * (dd**2 - 1)
    keep &= (a + t <= vmax)
    dd, b = dd[keep], ((a + t) / (math.sqrt(2) * dd))[keep]
    u = rng.standard_normal((len(b), q))
    u *= math.sqrt(q) / np.linalg.norm(u, axis=1, keepdims=True)
    A = np.vstack([-u.T, -b[None, :]])
    e = np.zeros(q + 1)
    e[-1] = 1
    al, rn = optimize.nnls(A, e, maxiter=20000)
    res = A @ al - e
    if rn < 1e-9:
        return math.inf
    x = -res[:q] / res[q]
    return float(np.linalg.norm(x))


lo = [feasible(0.35 * thr) for _ in range(5)]
hi = [feasible(3.0 * thr) for _ in range(5)]
check("tilt feasible well below threshold (q=100)", max(lo) < 1, f"norms {np.round(lo,2)}")
check("tilt infeasible well above threshold (q=100)", min(hi) > 1, f"norms {np.round(hi,2)}")

print("[8] numerical bases")
b0 = 1.02
check("0.8 b0^2 < 1", 0.8 * b0**2 < 1, f"{0.8*b0**2:.5f}")
v = b0**3 * math.sqrt(b0**2 - 0.16)
check("b0^3 sqrt(b0^2-0.4^2) < 1", v < 1, f"{v:.5f}")
prev = math.inf
for q in (1e2, 1e3, 1e4):
    Th = 1 + 4 * (1 + q * math.log(8 * q**1.5))
    eps = 1 / (100 * q**4)
    J = (2 * q + 1) * math.log(40 * math.sqrt(q) / eps)
    cost = q * 2 * math.e / q**7 * (Th * J + 5 * q * (1 + math.log(1 + Th / (5 * q)) + J))
    check(f"q * (log cover count)/n decreasing, q={q:.0e}", cost < prev, f"{cost:.3g}")
    prev = cost

print("\nRESULT:", "all checks passed" if not fails else f"FAILURES: {fails}")
raise SystemExit(bool(fails))
