# TRANSFER T58 · Limiting-coefficient equivalents for small fixed fractional deviations

26 December 2026. A one-dimensional Legendre transform now yields relative probabilities, including the curvature and prescribed-input corrections. In three dimensions both corrections are of constant order for fixed small positive displacement. The formula also resolves the lattice factor on approach to the central regime.

## 1. Statements

Use the solid unit ball in **dimension \(d=2,3,4\)** with volume-uniform positions. Let V count vertices of N iid positions or of a Poisson sample of mean N. Write
\[
  p=(d+1)/(d-1),\quad T=N^{1/p},\quad S=N/T,\quad
  \eta=1/S,\quad m=d-1,\qquad
  \alpha_m=\begin{cases}1/2&m=1,\\1&m\ge2.\end{cases}
\]
Use the limiting analytic functions \(\Lambda,C\) from T54 and T57. They are specified independently by the flat patches of T53 and T57. In particular \(\Lambda(0)=C(0)=0\), \(\mu=\Lambda'(0)>0\) and \(\Lambda''(0)>0\). Put
\[
     B_{\rm P}(s)=C(s),\qquad
     B_{\rm i}(s)=C(s)-\Lambda(s)^2/(2p^2)
\]
for the Poisson and iid laws respectively. There exists \(\delta>0\) such that uniformly for all integer counts with \(x=k/T\), \(|x-\mu|\le\delta\), one can take the unique small real s with \(\Lambda'(s)=x\). Write
\[
       I(x)=s x-\Lambda(s),\qquad \sigma_0^2=T\Lambda''(s),\qquad
       b_k(B)=\frac{\exp\{-T I(x)+T\eta B(s)\}}{\sqrt{2\pi}\sigma_0}.
\]
This I agrees with the full rate of T51. For some fixed power A put
\[
                E_N=T^{-1}+\eta+ T\eta^{1+\alpha_m}(\log S)^A=o(1).
\]
Using B of the chosen model,
\[
 \boxed{\quad
               \Pr(V=k)= b_k(B)(1+O(E_N)).
 \quad}                                                               \tag{1}
\]
For \(\varepsilon\in\{-1,1\}\) with \(\varepsilon s\ge0\), either choice at \(s=0\),
\[
 \boxed{\quad
   \Pr(\varepsilon(V-k)\ge0)= b_k(B)
       \sum_{j\ge0}\exp\left(-|s|j-\frac{j^2}{2\sigma_0^2}\right)
              (1+O(E_N+T^{-1/2}+\eta\sqrt T)).
 \quad}                                                               \tag{2}
\]
The relative error concerns the whole sum. The two additional errors tend to zero in the specified dimensions. For s separated from zero on either side the sum may be replaced by \(1/(1-e^{-|s|})\). The counts and input size in the expressions are the actual values. In particular for integer N the two laws satisfy
\[
 \frac{\Pr_{\rm i}(V=k)}{\Pr_{\rm P}(V=k)}
         =\exp\left(-\frac{T^2}{2p^2N}\Lambda(s)^2\right)(1+O(E_N)),    \tag{3}
\]
and the same equivalent for the tails with the error of (2). In dimension three \(T^2/N=1\). In dimension four that factor tends to infinity, so even near the mean band one must retain the input correction at fixed separated s.

For the three-ball,
\[
        \mu=\frac{35}{8}\sqrt{\pi/3},\qquad C'(0)=-52/9 .              \tag{4}
\]
This identifies a nonzero curvature effect for sufficiently small nonzero s. The mean expansion is used as a check on the normalization. The expected number of facets and the expected number of vertices for balls have classical formulas, for example [Random polytopes in a ball](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/random-polytopes-in-a-ball/35C9530881B0C052B51A8F38E0B88FF0) and [the uniform ball mean expansion](https://cris.tau.ac.il/en/publications/the-expected-value-of-some-functions-of-the-convex-hull-of-a-rand/). We rederive the values here and make no priority claim.

Inputs are T51 (1) and convex duality there, T53 (2) at the flat limit, T54 (1)–(2), T55 (1)–(3) and its tilted concentration estimate in §3, and T57 (1), (4)–(5). The mean calculation below uses no asymptotic for higher cumulants.

## 2. Replacing the finite saddle

T54 and T57, with \(K(z)=\log E e^{zV}\), give
\[
   K(z)=T\Lambda(z)+T\eta B(z)
                 +O(T\eta^{1+\alpha_m}(\log S)^A)
\]
on a fixed small real interval with fixed derivatives through at least order two. Also \(K''\asymp T\) there. T51 gives convexity of \(\Lambda\) globally on the real line. Thus the local maximizer defining I here attains the full supremum, and T54 gives the required local inversion. For the finite saddle t at \(K'(t)=k\) and \(\sigma_t^2=K''(t)\),
\[
   |t-s|\le C\eta,\qquad
   \sigma_t^2=\sigma_0^2(1+O(\eta)),\qquad
   K(t)-tk=-T I(x)+T\eta B(s)+O(T\eta^2+T\eta^{1+\alpha_m}(\log S)^A).
\]
Indeed \(K'(s)-k=O(T\eta)\) gives the displacement by the mean value theorem, and the change in \(K(z)-kz\) between t and s is \(O(T\eta^2)\). In these dimensions \(T\eta^2=S^{m/2-2}=o(1)\). Formula (1) follows from T55 (1). Dividing gives (3). One can recover \(\Lambda'\) as \(\lim_R P_R(0,s,0)\) by T53 and T54, with error \(O(e^{-cR})\) as in T57 §6. The same kind of limit in T57 (5) gives \(C'\). The two functions are then specified by integration from zero.

## 3. The moving cutoff sign

In (2) the sign is determined by the limiting pressure at the actual count ratio. Put \(v=|s|\), \(u=\varepsilon t\), so \(|u-v|\le C\eta\). Even if these two tilts differ in sign, the exact expression is
\[
    \Pr(\varepsilon(V-k)\ge0)
     =e^{K(t)-tk}\sum_{j\ge0}e^{-u j} P_t(V=k+\varepsilon j).
\]
For \(j>\sigma_t\log T\) the contributions after the common factor are smaller than every inverse power of T by T55 §3, since \(e^{-u j}\le e^{C\eta j}\) and \(\eta\sqrt T=o(1)\). In the remaining range the absolute scaled errors of T55 (3) at order \(3\) are summable with these weights. Indeed \(\exp(C\eta\sigma_t\log T)\) is bounded, and the sum of \(\exp(-v j)\) up to this cutoff is \(O((1+\log T)(1+\min(\sqrt T,1/v)))\). In the Gaussian terms one can absorb \(\exp(C\eta j)\) into half the Gaussian with a bounded factor. Thus (4) of T55 bounds every polynomially weighted Gaussian sum by a constant times the leading sum in (2). All positive-order Hermite terms together have relative cost \(O(T^{-1/2})\).

Changing \(u\) to v in the leading sum costs \(O(\eta\sqrt T)\) relatively by \(|e^{-(u-v)j}-1|\le C\eta j e^{C\eta j}\). Changing \(\sigma_t\) to \(\sigma_0\) costs \(O(\eta)\) by the same weighted Gaussian estimate and the mean value theorem. The prefactor can be replaced as in (1). This proves (2). When v is bounded below by a positive constant, dropping the Gaussian incurs relative error \(O(1/T)\) by summing \(j^2 e^{-v j}/(2\sigma_0^2)\).
## 4. Checking the three-dimensional derivative by a plane integral

Take the iid model in dimension three with \(N\ge4\). Almost surely all facets are triangles and the hull is three-dimensional. Euler's formula gives \(V=2+f_2/2\), where \(f_2\) is the facet count. For a fixed triple orient its plane by choosing either normal n with probability one half. Its signed displacement s from the origin has density
\[
                        c(1-s^2)^4,\quad |s|<1,\qquad c=315/256 .
\]
To verify this directly use a local moving orthonormal frame of the plane perpendicular to n and write the three points as \(s n+u_i\) with two-component coordinates \(u_i\) in that frame. In the nine-dimensional Jacobian the six in-plane derivatives give identity blocks. For the other three coordinates take the normal components of the three differentials, \(ds-u_i\cdot dn\), expressed in orthonormal tangent directions for n. The remaining absolute determinant has rows \((1,-u_i)\). The change of variables counts each noncollinear triple twice, a constant removed by normalization. Integrating over the three disks of radius \(\sqrt{1-s^2}\) contributes the sixth power of that radius from the coordinates and the second from the determinant. This gives the stated density since \(\int_{-1}^1(1-s^2)^4 ds=256/315\).

The cap of height \(h=1-s\) has volume fraction \(u(h)=h^2(3-h)/4\) by integrating sections. The two sides of the plane give disjoint facet events up to null sets. By symmetry and the count relation,
\[
                 EV=2+c\binom N3\int_0^2
                      (2h-h^2)^4(1-u(h))^{N-3}\,dh .                  \tag{6}
\]
Put \(J_j=\int_0^\infty y^j e^{-3y^2/4}\,dy\). With \(h=y/\sqrt N\) one gets
\[
    EV=2+\frac{16c}{6}\left[\sqrt N J_4 - 2J_5+\frac14 J_7
                                  +O(N^{-1/2})\right].
\]
Indeed \(u(h)\ge h^2/4\) makes the part \(y>\log N\) negligible to every algebraic order. On the remaining part, after removing \(16 y^4/N^2\) and \(e^{-3y^2/4}\), the two factors expand respectively as \(1-2y/\sqrt N+O(y^2/N)\) and \(1+y^3/(4\sqrt N)+O((1+y)^8/N)\). These errors are integrable against the displayed Gaussian weight. Now \(J_4=4\sqrt\pi/(3\sqrt3), J_5=64/27,\ J_7=256/27\). Substituting gives the two constants in (4), since T57 (1) differentiates at zero and the prescribed-input correction there has vanishing first derivative. This also shows that both \(B_{\rm P}\) and \(B_{\rm i}\) have nonzero slope at zero. The statement concerns the ordinary solid ball, with no analogue here for arbitrary sampling laws.
