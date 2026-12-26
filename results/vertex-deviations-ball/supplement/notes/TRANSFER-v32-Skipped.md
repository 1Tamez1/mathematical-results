# TRANSFER T32 · A skipped vertex count in the solid three-ball

26 December 2026. Take N iid volume-uniform points in the closed unit three-ball. Write \(p_j=\Pr(V_N=j)\) for their hull vertex count distribution and \(G_N(z)=\sum p_j z^j\). Let \(v_j\) be the maximum ordinary volume of the hull of j points of this ball. The reference volume is \(v=4\pi/3\).

## 1. Statements

There is a strict obstruction at thirteen vertices. For all sufficiently large N,
\[
 \boxed{
     v_{13}^2<0.9995\,v_{12}v_{14},\qquad
                   \frac{p_{13}^2}{p_{12}p_{14}}<e^{-N/2500}.
 }                                                                    \tag{1}
\]
Thus the full distribution fails log-concavity. The first inequality also disproves the concavity of maximum inscribed volume as a function of vertex number in this ball.

Put \(s_*=\tfrac12\log(v_{14}/v_{12})>0\) and \(t_N=(p_{12}/p_{14})^{1/2}\). Then \(t_N=\exp(-Ns_*+O(\log N))\). For any fixed \(H>0\) and some \(b>0\),
\[
 \boxed{\quad
  \frac{G_N(t_N z)}{p_{12}t_N^{12}}=z^{12}(1+z^2)+O_H(e^{-bN})
                                        \qquad(|z|\le H).
 \quad}                                                               \tag{2}
\]
There are two nonreal zeros \(t_N(\pm i+O(e^{-b'N}))\) for some \(b'>0\). Under weighting by \((t_N x)^{V_N}\) with fixed \(x>0\) the count law is within \(O_x(e^{-bN})\) in total variation of masses \(1/(1+x^2),x^2/(1+x^2)\) at 12 and 14. For any positive weight \(t^{V_N}\), even one varying arbitrarily with N, the probability of 13 after normalization is at most \(\tfrac12 e^{-N/5000}\).

We use TRANSFER T1 §2 for the label identity. The geometric method has prior literature. The general upper bound in §2 is the Fejes Tóth inequality. Degree comparisons and supporting planes for cone volume in spherical angles occur in Wimmer and in [Hoehner, §§1.1, 3.12 and 6](https://arxiv.org/pdf/2611.10777#page=6), including the study of the maximizing graphs at 13 and 15. The [Sloane table](https://neilsloane.com/maxvolumes/index.html) of candidate configurations suggests the gap. We give an independent finite proof of the bounds needed here. There is no assumption on a maximizing graph or on the optimality of the tabulated configurations. For comparison, the real-rooted law of [Gusakova and Thäle, Theorems 4 and 6](https://arxiv.org/pdf/2011.04563#page=7) uses a planar triangle chain with two fixed vertices. No priority claim is made.

## 2. Universal estimate and two examples

For \(j\ge4\) compactness gives a volume maximizer. Every one of its j points must be a vertex, since a redundant one could be moved outside the hull to gain volume. Each must lie on the sphere, since extending from an interior hull point through the vertex otherwise gains volume. Also the origin is interior. If all points belong to \(0\le w\le1\) for a unit linear coordinate w, apply the affine change \(w\mapsto(1+\varepsilon)w-\varepsilon\) followed by isotropic division by \(\sqrt{1+\varepsilon^2}\). The squared norm increases in the first step by at most \(\varepsilon^2\), yet the determinant of the composite exceeds one for small positive \(\varepsilon\). Separation proves the assertion.

Triangulate the boundary using its vertices, and radially project to the sphere. There are \(2j-4\) spherical triangles. Write the angles of one as \(\pi A_i\), the spherical area as \(2\pi e\), and \(s_i=A_i-e\). Then \(e>0,\ s_i>0,\ \sum_i s_i=1-e\). Indeed the area is the angle excess, and the polar triangle has sides \(\pi(1-A_i)\) satisfying strict triangle inequalities. With \(S(x)=\sin(\pi x)\) the volume of the tetrahedron from the origin is
\[
             F=\frac23\, S(e)\prod_{i=1}^3 \frac{S(s_i)}{S(e+s_i)}.    \tag{3}
\]
For a verification, normalized cross products of the three unit vertex vectors in cyclic pairs have Gram matrix with off-diagonal entries \(-\cos(\pi A_i)\) at the corresponding angles. The determinant of this Gram matrix is \(4S(e)\prod S(s_i)\) by the cosine sum identities. Taking cyclic cross products of these normals recovers the original unit vertices after division by the respective \(\sin(\pi A_i)\). The absolute determinant of the recovered three columns is therefore that Gram determinant divided by the product of those three sines. Divide by six to obtain (3).

At fixed e the product is maximized at equal \(s_i\). For two arguments with fixed sum \(d<1-e\),
\[
             S(s_i+e)S(s_j+e)-S(s_i)S(s_j)=S(e)S(d+e)>0 .
\]
Thus the ratio for these two increases with \(S(s_i)S(s_j)\), greatest at equality. Consequently, with \(u=\pi(1-e)/3\),
\[
 F\le \varphi(e)=\frac{S(e)}{12\cos^3 u}
           =\frac{\tan u(3-\tan^2 u)}{12}.
\]
This is concave since \(\varphi'(e)=\pi(\tan^4 u-1)/12\) is decreasing. The areas total \(4\pi\), so
\[
                     v_j\le U_j=2(j-2)\varphi(1/(j-2)).                \tag{4}
\]
The right hand side is positive and log-concave in real \(j\ge4\), by concavity of the perspective of \(\varphi\) and monotone concavity of log.

Use both poles and two regular r-gons on the sphere at heights \(\pm t\), staggered by \(\pi/r\). At \(t\ge(1-\cos(\pi/r))/(1+\cos(\pi/r))\) the volume is
\[
 \frac r3(1-t^2)\left((1+t)\sin(2\pi/r)+2t\sin(\pi/r)\right).            \tag{5}
\]
In fact put \(a=\sqrt{1-t^2}\), \(b=\cos(\pi/r)\). For an upper edge take its horizontal bisector as unit horizontal normal, with vertical coefficient \(ab/(1-t)\) for its polar triangle or \(a(1-b)/(2t)\) for the triangle to the lower vertex on that bisector. The given condition makes both planes supporting. Reflect and rotate to get all \(4r\) triangles, and take determinants as in (3) or directly in Cartesian coordinates. Per upper edge the two absolute determinants are \(a^2\sin(2\pi/r)\) and \(t a^2(\sin(2\pi/r)+2\sin(\pi/r))\).

The following rational inequalities suffice. The last two lower bounds use \((r,t)=(5,0.447214),(6,0.443)\) in (5).
\[
 \begin{array}{c|rrrrrr}
 j&10&11&12&14&15&16\\ \hline
 10^5 U_j\ > &226170&240920&253615&274316&282858&290457\\
 10^5 U_j\ < &226180&240921&253616&274317&282859&290458
 \end{array}
 \qquad v_{12}>2.53614,\quad v_{14}>2.72096.                             \tag{6}
\]
A small exact check is included below.

## 3. Two degree inequalities

Angles \(A_i\) here and below are in units of \(\pi\). For \(n=13,15\) let \(\mu=n/[3(n-2)]\), and label each triangle corner by its vertex degree d in the triangulated sphere. For 13 use types L for \(d\le4\), M for \(d=5\), H for \(d\ge6\). Let \(l,h\) count L and H in the triangle. For 15 combine L and M and keep h. The following two inequalities hold triangle by triangle.
\[
 \begin{split}
 10^6 F &\le B+D(e-1/(n-2))-\sum_i P_i(A_i-\mu),\\
 n=13:\quad B&=120300+1010 l+760h+1000lh,\qquad D=756350,\\
      (P_{\rm L},P_{\rm M},P_{\rm H})&=(34560,0,-31416),\\
 n=15:\quad B&=108800+700h,\qquad D=891500,\quad
      P_{d\le5}=0,\quad P_{d\ge6}=-27000 .
 \end{split}                                                         \tag{7}
\]
Section 5 proves these finite inequalities with exact integer operations.

For 13 put \(X=\sum_{d\le4}(5-d)\) and \(Y=\sum_{d\ge6}(d-5)\), summing over vertices. By Euler, \(Y=X+1\). In fact \(X\ge1\). Here is a proof to exclude the exceptional degree list with twelve fives and one six.

In this list there is no separating triangle. If there are t positive vertices strictly on one side of such a triangle, its triangulated disk has \(3t\) edges other than the boundary. Since each interior degree is at least five, at least \(2t\) edges join interior vertices. This is impossible for \(t=1,2\), and \(2t\le3t-6\) forces \(t\ge6\). The two sides together would require at least fifteen vertices. Therefore every 3-cycle is facial and every edge has just two common neighbors of its endpoints.

The vertex of degree six has a chordless cycle \(v_i\) of neighbors, indexed cyclically. Let \(w_i\) be the external third vertex at \(v_i v_{i+1}\). Each \(v_i\) has just two neighbors outside the cycle and central vertex. They are the distinct \(w_{i-1},w_i\), adjacent by triangularity and the cyclic ordering. Also \(w_{i-1}\ne w_{i+1}\) since equality would give another common neighbor at \(v_i v_{i+1}\). Repetition of a w at nonconsecutive edges would make it adjacent to four distinct v and at least two distinct w, impossible for degree five. So the six w are all different, exhausting the vertices. They bound the remaining disk, with all six degrees in this disk equal to three after removal of the two incident v neighbors at each w. A triangulation of a hexagon without interior vertices has an ear of degree two, for example by taking a leaf of the tree dual to its triangles across diagonals. This contradiction proves the claim.
Summing (7), the e terms cancel and the angle sums at each vertex are two. For 13 let \(E_{\rm LH}\) be the number of edges between the two indicated types. Then \(\sum lh=2E_{\rm LH}\), \(\sum l\le4X,\ \sum h\le6Y\). The angle contribution to the loss below \(22\cdot120300\) is at least
\[
            34560\,\frac{27}{66}X+31416\,\frac{12}{33}Y .
\]
Indeed at low degrees use \(2-13d/33\ge(27/66)(5-d)\) for \(d=3,4\), and at high degrees use \(13d/33-2\ge(12/33)(d-5)\). Subtract \(4040X+4560Y+2000E_{\rm LH}\) for the other terms. For \(X\ge2\) take \(E_{\rm LH}\le4X\), leaving a loss at least \(24788\). For \(X=1\) there is a single low vertex of degree four and at most two high vertices, so \(E_{\rm LH}\le2\). Use \(14/33\) instead of \(27/66\) there, leaving a loss above 20349. For 15 the analogous \(Y\) is at least three. Use \(5d/13-2\ge (4/13)(d-5)\) for \(d\ge6\), so the loss below \(26\cdot108800\) is at least \(3(27000\cdot4/13-4200)\). This proves
\[
                           v_{13}<2.626251,\qquad v_{15}<2.816477.     \tag{8}
\]

## 4. Count probabilities and the two dominant terms

Equations (6) and (8) prove the first inequality of (1). Put \(q=\sqrt{v_{14}/v_{12}}\), so \(1.0357<q<1.0401\). Of the sequence \(v_j q^{-j}\) for all integers \(j\ge4\), precisely 12 and 14 attain the maximum. At 13 this follows from (1), and at 15 use \(2.816477<2.72096\cdot1.0357\). At 11 and 16 use \(2.40921\cdot1.0401<2.53614\) and \(2.90458<2.72096\cdot1.0357^2\). The remaining terms are controlled by (4) and log-concavity of \(U_j\), since \(U_{11}/U_{10}>1.0401\) and \(U_{16}/U_{15}<1.0357\).

At each fixed \(j\ge4\),
\[
                      \log p_j=N\log(v_j/v)+O_j(\log N).                \tag{9}
\]
Indeed T1 §2 integrates the \((N-j)\)th power of the volume fraction over j-point vertex lists, times \(\binom Nj\). For the upper bound simply use \(v_j\). Conversely take the j vertices of a maximizer contracted about zero by \(1-2/N\), and a ball of radius \(1/N\) about each. All perturbed configurations still have the j vertices for large N by strict separation in finitely many exposing directions. Their hulls have volume at least \(v_j-O_j(1/N)\) by support comparison since the maximizing hull contains a fixed ball around zero. The joint probability of these neighborhoods is \(N^{-3j}\). This proves (9).

We obtain (1) since \(\log(0.9995)<-1/2500\). Equation (9) gives \(t_N^{1/N}\to q^{-1}\) and the asserted logarithmic precision. Each fixed index other than 12 and 14 then contributes exponentially little to (2) by the strict comparison of \(v_j q^{-j}\). To justify summation, for any fixed H and all sufficiently large N use \(t_N\max(1,H)\le e^{-Ns_*/2}\). The denominator in (2) is at least \(e^{-C N}\) for a fixed C by (9). Hence the sum at \(j\ge J\) is exponentially small for \(J>2(C+1)/s_*\) since \(\sum p_j=1\). This proves (2) with a fixed b, the two retained coefficients both exactly one after normalization.

On circles of radius \(e^{-bN/2}\) about \(i,-i\), the modulus of \(z^{12}(1+z^2)\) is at least a constant times the radius. Rouché's theorem applied to (2) gives the two asserted zeros. For a fixed positive x the same positive-term estimate proves the total variation assertion. For arbitrary positive t the sum of just the terms at 12 and 14 is at least \(2\sqrt{p_{12}p_{14}}\,t^{13}\). Apply (1) to obtain the last bound.

## 5. Proof and reproducible certificate for (7)

For each of the ten and four unordered label patterns, it suffices to assign larger P to larger angles by rearrangement, which minimizes the right side. Hence write \(p\ge q\ge r\) for the three P values in that order. Use variables
\[
 s_3=s,\quad s_2=s+d,\quad s_1=1-e-2s-d,\qquad
 e,s,d\ge0,\quad e+3s+2d\le1.
\]
Let L be the right side of (7) divided by \(10^6\). It is affine and nondecreasing in each variable. With \(a=3(n-2)\) its coefficients in order constant, e, s, d, multiplied by \(a\,10^6\), are
\[
     aB-3D-(a-n)p+n(q+r),\quad a(D-q-r),\quad a(2p-q-r),\quad a(p-q).
\]
Thus \(L\ge0.00584+0.687 e\). If \(e\ge1/4\) this exceeds \(1/6\), a determinant upper bound. If \(e\le1/256\), \(F\le2\pi e/3\) suffices by the pairwise product comparison of §2. For the remaining e and \(s\le1/1024\), use \(F\le 8\pi s/3\). To see this in (3),
\[
 \frac{S(e)}{S(e+s)}\le1,\qquad
 \frac{S(e+2s+d)}{S(e+s+d)}\le2,\qquad
 \frac{S(s+d)}{S(2s+d)}\le2.
\]
The first uses \(e+s<1/2\), the second concavity from zero, the last \(2s+d\le2/3\) and monotonicity up to \(1/2\). These suffice since \(0.00584+0.687/256>8\pi/(3\cdot1024)\).

The remaining test after multiplying through by the positive denominator is
\[
 H=L S(2s+d) S(e+s+d) S(e+s)
      -\tfrac23 S(e) S(e+2s+d) S(s+d) S(s)\ \ge0.                     \tag{10}
\]
The code below covers \([0,1/4]\times[0,1/2]^2\) by dyadic cubes, dropping the already handled regions and cubes outside the domain. For each cube tested, all sine arguments are in \([0,1]\). The first test uses lower and upper sine bounds on the full argument intervals, by the endpoints and the possible maximum at \(1/2\). The second test uses corner values. On this covering box \(0<L<1\) and each first derivative of L is bounded by one. In either sine product the sums of absolute argument slopes along e, s, d are at most \(2,4,2\), respectively. Thus for slope sum bound m the absolute second derivative of H in that coordinate is at most \((5/3)(m\pi)^2+2m\pi\) by the product rule. Trilinear interpolation on a cube of side w has error bounded by the sum of the three pure second derivative bounds times \(w^2/8\), less than \(64w^2\). This follows by successively applying one-variable linear interpolation, whose operator norm is one. Hence a corner lower bound \(64w^2\) suffices on the entire cube. The estimates hold also on box portions outside the ordered triangle domain.

All arithmetic in the check is integer. The constants Q and U are the value and coordinate denominators. For a sine argument \(x/U\), reflect at \(1/2\) and round the radian argument downward to \(y/Q\) as in the code, at cost at most \(2/Q\). The Taylor series through degree 19 has error at most \((\pi/2)^{21}/21!<1/Q\). Each iterative scaled power term at \(y/Q\) differs from its unrounded value by at most three units, by induction with recurrence multiplier at most \(1.571/i\) at step i and the first term exact. The sum of the ten odd terms is therefore within 64 units of the true scaled sine, including the argument and tail errors. The test compares lower bounds for \(3 C Q^4 H\), with C the denominator of L. The variable w in the code is the integer side length, so the corner test includes the factor \(U^2\).

The following are complete Python 3 checks. The first confirms (6) and the bounds on \(\pi\) by the alternating arctangent series and Machin's identity \(\pi=16\arctan(1/5)-4\arctan(1/239)\). The second verifies (10). The domain is finite and a cube unresolved at the last mesh raises an exception. Assertions must be enabled.
```python
from fractions import Fraction as R
from math import factorial
lo=R(314159265358979,10**14)
hi=lo+R(1,10**14)
def alt(n):
    def series(k):
        return sum((-1)**j*R(1,(2*j+1)*n**(2*j+1)) for j in range(k))
    return series(14),series(15)
a,b=alt(5)
c,d=alt(239)
assert lo<16*a-4*d<16*b-4*c<hi
def sinq(q):
    assert 0<q<=R(1,2)
    l,u=lo*q,hi*q
    pos=lambda t:sum(t**j/factorial(j) for j in range(1,20,4))
    neg=lambda t:sum(t**j/factorial(j) for j in range(3,20,4))
    return pos(l)-neg(u),pos(u)-neg(l)+u**21/factorial(21)
for n,L,H in ((10,226170,226180),(11,240920,240921),(12,253615,253616),(14,274316,274317),(15,282858,282859),(16,290457,290458)):
    l,u=sinq(R(1,n-2))
    ll,uu=sinq(R(1,2)-R(n-3,3*(n-2)))
    assert R(L,10**5)<R(n-2,6)*l/uu**3<R(n-2,6)*u/ll**3<R(H,10**5)
for r,t,L in ((5,R(447214,10**6),253614),(6,R(443,1000),272096)):
    lower=R(r,3)*(1-t**2)*((1+t)*sinq(R(2,r))[0]+2*t*sinq(R(1,r))[0])
    assert lower>R(L,10**5)
print("table passed")

from functools import lru_cache
from itertools import product,combinations_with_replacement
Q=10**14
U=2**19
pi0=314159265358979
@lru_cache(None)
def sin0(x):
    assert 0<=x<=U
    y=pi0*min(x,U-x)//U
    t=Q
    z=0
    for i in range(1,20):
        t=t*y//(Q*i)
        if i%2==1: z+= t if i%4==1 else -t
    return z
def sinlo(x):
    return max(0,sin0(x)-64)
def sinhi(x):
    return min(Q,sin0(x)+64)
def run(n,t):
    p,q,r=t
    if n==13:
        b=120300+1010*t.count(34560)+760*t.count(-31416)+1000*t.count(34560)*t.count(-31416)
        l=756350
    else:
        b=108800+700*t.count(-27000)
        l=891500
    a=3*(n-2)
    C=a*10**6*U
    F=(a*b-3*l-(a-n)*p+n*(q+r))*U
    E=a*(l-q-r)
    S=a*(2*p-q-r)
    D=a*(p-q)
    R=3*Q
    T=2*C
    K=64*3*C*Q**4
    def vertex(e,s,d):
        return (R*(F+E*e+S*s+D*d)*sinlo(2*s+d)*sinlo(e+s+d)*sinlo(e+s)-
            T*sinhi(e)*sinhi(e+2*s+d)*sinhi(s+d)*sinhi(s))
    def lo(a,w):
        return min(sinlo(a),sinlo(a+w))
    def hi(a,w):
        if 2*a<=U<=2*(a+w):return Q
        return max(sinhi(a),sinhi(a+w))
    stack=[(0,i*U//4,j*U//4,U//4) for i in range(2) for j in range(2)]
    count,dep,tn=0,0,0
    while stack:
        e,s,d,w=stack.pop()
        count+=1
        if e+3*s+2*d>U or e+w<=U//256 or s+w<=U//1024:continue
        dep=max(dep,(U//w).bit_length()-1)
        if e+2*s+d+4*w<=U:
            if (R*(F+E*e+S*s+D*d)*lo(2*s+d,3*w)*lo(e+s+d,3*w)*lo(e+s,2*w)
                >= T*hi(e,w)*hi(e+2*s+d,4*w)*hi(s+d,2*w)*hi(s,w)):continue
            if all(vertex(a,b,c)*U**2>=K*w**2 for a,b,c in product([e,e+w],[s,s+w],[d,d+w])):
                tn+=1
                continue
        if w==1:raise Exception((t,e,s,d,w,count))
        w//=2
        for a,b,c in product([e,e+w],[s,s+w],[d,d+w]):stack.append((a,b,c,w))
    print(n,t,count,dep,tn,flush=True)
if __name__=="__main__":
    for n,ps in [(13,[34560,0,-31416]),(15,[0,-27000])]:
        for t in combinations_with_replacement(ps,3):run(n,t)
```

Replay in the order printed. For each pattern the last three columns count boxes visited, maximum active dyadic depth and boxes settled by the interpolation test.

```text
table passed
13 (34560, 34560, 34560) 24708 10 5717
13 (34560, 34560, 0) 39612 10 15133
13 (34560, 34560, -31416) 49660 10 18046
13 (34560, 0, 0) 88852 11 49206
13 (34560, 0, -31416) 120700 10 66107
13 (34560, -31416, -31416) 168604 10 79938
13 (0, 0, 0) 60780 12 32736
13 (0, 0, -31416) 88692 11 51724
13 (0, -31416, -31416) 69124 10 30725
13 (-31416, -31416, -31416) 29860 10 8661
15 (0, 0, 0) 71964 12 39076
15 (0, 0, -27000) 120092 11 69492
15 (0, -27000, -27000) 88596 10 40702
15 (-27000, -27000, -27000) 36436 10 10862
```
