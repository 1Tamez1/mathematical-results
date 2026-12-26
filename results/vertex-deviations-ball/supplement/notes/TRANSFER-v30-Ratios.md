# TRANSFER T30 · Local changes of vertex count under a volume power

26 December 2026. Take the solid unit three-ball with volume probability. Use the constants and laws of TRANSFER T17 and T18. In particular
\[
 P_j=\Pr(V_j=j),\quad L_j(p)=E[U^p\mid V_j=j],\quad
 d_*=12\pi c_3/e,\quad R=k^{1/3},\quad z=k^2/d_*,\quad h=k^{-1/2},
\]
where \(L_j\) uses the j-point experiment and U denotes covered volume fraction. Take an integer k tending to infinity. In the successful grand law with count factorials at this z, use \(Z=k(1-U)\), \(W=-k\log U\) and scalar charge \(e^{-aZ}\). Use \(F_a=F(k,ka), x_a=E_a M,\ y_a=E_a Z\) in this grand law with M the count. Write
\[
 \kappa=9h_*/2,\quad g(a)=\kappa((1+a)^{2/3}-1),\quad
 B(a)=\tfrac{\kappa}{6}(a-1)(1+a)^{-1/3},\qquad
 D_a=2(x_a-k-R B(a))+y_a-Rg'(a).
\]
Thus \(D_a=O_\epsilon(k^\epsilon)\) by T17 (1). All estimates below allow arbitrary fixed \(\epsilon>0\). All orders and compact intervals are fixed.

## 1. Statements

Put \(a\in I\) for any compact interval in \((-1,\infty)\), \(N=k(1+a)\) real and
\[
                  A_j=\frac{P_j L_j(N-j)}{j!}.
\]
For \(j=k+s,\ |s|\le H\sqrt k\), H fixed, these moments exist for large k. There are smooth functions \(G(v,a)\), depending on k and chosen precision, such that for any fixed \(p,J\ge1\)
\[
 \boxed{
 \begin{split}
 \log(z^s A_{k+s}/A_k)&=G(sh,a)+O(k^{-J}),\qquad G(0,a)=0,\\
 G(v,a)&=-v^2+O_{C^p}(k^{-1/6}),\quad |v|\le H,\\
 G_v(0,a)&=h[2(x_a-k)+y_a-\tfrac12]+O_\epsilon(k^{-5/6+\epsilon}),\\
 G_{vv}(0,a)&=-2+O_\epsilon(k^{-2/3+\epsilon}),\\
 G_{vvv}(0,a)&=2h+O_\epsilon(k^{-5/6+\epsilon}).
 \end{split}}                                                        \tag{1}
\]
The first error is at the indicated integers s and is valid also with up to p charge derivatives. The second uses all mixed derivatives up to p. The last three errors allow up to p charge derivatives as well.

For integer N with \(1\le m=N-k\le A k\) for any fixed \(A>0\), let \(p_j=\Pr(V_N=j)\), \(a=m/k\). Uniformly
\[
 \boxed{
 \begin{split}
 \log\frac{p_{k+1}}{p_k}
     &=\log\frac{d_*m}{k^2}+
        \frac{\kappa(1+a)^{2/3}}{3k^{2/3}}
        +\frac{D_a-3/2}{k}+O_\epsilon(k^{-4/3+\epsilon}),\\
 \log\left(\frac{\Pr(V_N\ge k)}{p_k}-1\right)
     &=\log\frac{p_{k+1}}{p_k}+\frac{d_*(m-1)}{k^2}
                                     +O_\epsilon(k^{-5/3+\epsilon}).
 \end{split}}                                                        \tag{2}
\]
In particular at \(N=2k\) the first relative correction to \(d_*/k\) in either ratio inside a logarithm is \(\kappa 2^{2/3}/(3k^{2/3})\). The term involving \(D_a\) uses current means. No limiting value for that term is required.

For \(\Delta f_j=f_{j+1}-f_j\), keep N fixed in taking differences, including for the signed powers in \(A_j\). Then
\[
 \boxed{
 \begin{split}
       \Delta^2\log A_k&=-2/k+O_\epsilon(k^{-5/3+\epsilon}),\\
       \Delta^3\log A_k&=2/k^2+O_\epsilon(k^{-7/3+\epsilon}).
 \end{split}}                                                        \tag{3}
\]
Consequently the vertex distribution is strictly ultra log-concave throughout every fixed proportional upper range \(c N\le j\le N\), \(0<c<1\), for N sufficiently large. Here the assertion is strict log-concavity of \(p_j/\binom Nj\) at interior indices of this range. We do not infer a property at the typical count.

Use T1 §2, T10 (2), T14 (2)–(3), T17 (1)–(3) with §§3–5, and T18 (1) with §§2–3. We keep the same activity in comparing all the counts. In particular the arbitrary precision interpolation below uses the current cumulants in T14.

## 2. A smooth count approximation with charge derivatives

For \(c\) in a slightly larger compact subinterval of \((-1,\infty)\), set \(\delta_c=(k-x_c)h\). Write
\[
    \pi(v,c)=\sqrt k\,\Pr_c(M=k+s),\quad v=sh,\qquad
    B_l(v,c)=E_l^M(v+\delta_c)
\]
where \(E_l^M\) is the inverse in T14 (2) with the grand count cumulants at c. For any fixed derivative order q and accuracy exponent D, with l sufficiently large and fixed, T17 yields
\[
              \pi(v,c)=B_l(v,c)+O_{C^q(c)}(k^{-D})
                       \qquad(|v|\le H,\ v=sh).                       \tag{4}
\]
Indeed the error in value is \(O_\epsilon(k^{-(l+1)/6+\epsilon})\). The rth charge derivative of the mass after scaling costs \(O_r(k^{r+1/2})\) by the quotient rule with \(0\le Z\le k\). All fixed derivatives of the inverse on this region stay bounded by T17 §4 and the positive lower bound on the variance. Interpolate with step \(k^{-2}\) as in T17 §5, to degree \(r-1\) for \(r>D+2q+2\), taking \((l+1)/6>D+2q+2\). The Taylor error for every derivative through q is then \(O(k^{-D})\) on the original compact. The same proof works on a small enlargement by first taking a larger one.

On the full real v interval the smooth inverse is bounded below for all large k. In fact with \(\xi=v+\delta_c\),
\[
 \log B_l(v,c)=-\tfrac12\log\pi_{\rm num}-\xi^2
                   +h(\xi^3/3-\xi/2)
                   +O_{C^q,\epsilon}(k^{-2/3+\epsilon}),              \tag{5}
\]
where \(\pi_{\rm num}\) is the circle constant and here the derivative bound is joint in v and c for any fixed q. To see this, T17 (2) and §4 give for \(X=(M-x_c)/\sqrt k\) variance \(1/2+O_\epsilon(k^{-2/3+\epsilon})\), third cumulant \(h/4+O_\epsilon(k^{-5/6+\epsilon})\) and fixed higher cumulants \(O_\epsilon(k^{-1+\epsilon})\), all with the corresponding derivative bounds. The single third cumulant in T14 (2) gives the correction \((h/24)(8\xi^3-12\xi)\) after division by the limiting Gaussian. All other terms apart from the Gaussian are \(O_\epsilon(k^{-1+\epsilon})\). More precisely we may keep the actual variance V and third cumulant T, writing
\[
 \log B_l=-\tfrac12\log(2\pi_{\rm num} V)-\frac{\xi^2}{2V}
       +\frac T6\left(\frac{\xi^3}{V^3}-\frac{3\xi}{V^2}\right)
                  +O_{C^q,\epsilon}(k^{-1+\epsilon}).                 \tag{6}
\]
These estimates follow by the finite sum and smooth logarithm on this compact. Also \(\delta_c\) with all fixed derivatives is \(O(k^{-1/6})\) by T17 (1), §4.
## 3. Smooth conversion to power weights

Let \(j=k+s\) as in §1. Under the grand law at c given \(M=j\) the list law is \(Q_j\), the j-point successful law, tilted by \(e^{-cZ}\). Use \(E_{j,c}\) for its expectation with Z and W still scaled by k. We construct a smooth \(K(v,c)\) satisfying at these lattice arguments
\[
  \log E_{j,c}e^{-c(W-Z)}=K(v,c)+O_{C^p(c)}(k^{-J}),
  \qquad
  K=O_{C^{p+4},\epsilon}(k^{-1/3+\epsilon}),\qquad
  K_v=O_{C^{p+3},\epsilon}(k^{-5/6+\epsilon}).                           \tag{7}
\]
The two bounds on K are over the real interval. To apply T18 §2 at count j use there \(c'=ck/j\) and its variables \(Z_j=jZ/k,\ W_j=jW/k\). The new parameter is still in a fixed compact of \((-1,\infty)\) and \(j/k=1+O(k^{-1/2})\). Thus the contributions from \(W>R(\log k)^C\), with C sufficiently large, to the power and exponential weights under \(Q_j\), even times any fixed polynomial in W and k, are negligible after division by \(E_{Q_j} e^{-cZ}\ge e^{-O(R)}\). Here negligible means smaller than every inverse polynomial. This justifies differentiating on the original band.

Truncate both the series
\[
             W-Z=\sum_{i\ge2}\frac{Z^i}{i k^{i-1}}
\]
and the outer exponential \(e^{-c(W-Z)}\) after degree d sufficiently large depending on J and p. On the retained interval the two value errors, with explicit derivatives of c through p, are \(O(k^{-(d+1)/3}(\log k)^{C_d})\) as in T18 §3. Differentiating the tilted conditional law costs at most \(O_p(k^p)\). Take \((d+1)/3>J+p+2\) and restore the discarded domain for each polynomial at negligible cost. Apart from one the resulting terms are bounded smooth coefficients in c times
\[
                    k^{r-i} E_{j,c}Z^i,\qquad
                  1\le r\le d,\quad 2r\le i\le dr,                    \tag{8}
\]
with r counting factors from the inner series.

The conditional cumulants of Z of orders \(b\ge1\) equal
\[
               (-1)^b\partial_c^b(F_c+\log\pi(v,c)).
\]
Here \(F_c\) denotes the pressure at c, without differentiation in its subscript. For (8) replace these cumulants by
\[
                 H_b(v,c)=(-1)^b\partial_c^b(F_c+\log B_l(v,c))
\]
in the finite moment partition formula. By (4) and the uniform lower bound the replacement error is \(O_{C^p(c)}(k^{-J-1})\) with l large enough. Indeed take \(q\ge p+d^2\) and \(D>J+2d^2+p+4\) there. Each factor in the moment formula with its fixed derivatives costs \(O(R)\) by T17 (1) and (5). Moreover
\[
          \partial_v H_b(v,c)=O_{C^{p+3}}(k^{-1/6}),\quad b\ge1
\]
for each fixed b. The term in (5) linear in v after one v derivative of the quadratic has c-independent slope, and all positive c derivatives of \(\delta_c\) are \(O(k^{-1/6})\). This proves the bound, using (5) with sufficiently many derivatives.

In (8) the smooth replacements cost \(O(k^{r-i}R^i)=O(k^{-r/3})\). A v derivative saves at least \(k^{-1/6}/R=k^{-1/2}\), including arbitrary further fixed derivatives up to the stated orders. The resulting sum including one is positive and uniformly bounded below. Its logarithm gives (7).

## 4. Differentiating the approximation

Take \(c=a-vh\), so \(ck=N-j\) on the lattice. By the definition of the grand mass
\[
       z^j A_j=\frac{e^{F_c}}{\sqrt k}\,
                       \pi(v,c) E_{j,c} e^{-c(W-Z)}.
\]
Use for \(G(v,a)\) the difference between
\[
               F_{a-vh}+\log B_l(v,a-vh)+K(v,a-vh)
\]
and its value at \(v=0\). This proves the lattice statement of (1). By T17 (1) all positive fixed derivatives of \(F_c\) cost \(O(R)\), so the differenced pressure costs \(O_{C^p}(hR)=O_{C^p}(k^{-1/6})\). Equations (5) and (7) prove the second line of (1).

For the first derivative at zero the pressure contributes \(h y_a\). The quadratic \(-\xi^2\) contributes \(-2\delta_a+O(k^{-5/6})\) because \(d\xi/dv=1-h\partial_c\delta_c\). The cubic correction in (5) contributes \(-h/2+O(k^{-5/6})\). Use (6) to control the rest. In the first derivative replacing V by \(1/2\) costs \(O_\epsilon(k^{-5/6+\epsilon})\) because the spatial derivative is proportional to \(\delta_a\), and a c derivative brings h. The third cumulant replacement already has this precision. Equation (7) gives the same bound on the K contribution. This proves the third line of (1).

For the second derivative use (5). The pressure contributes \(O(h^2R)\), the cubic correction \(O(h k^{-1/6})\), and the quadratic differs from \(-2\) by \(O(h k^{-1/6})\). For the third derivative use (6) again. The pressure contributes \(O(h^3R)\). Any term from the Gaussian has a c derivative and either a differentiated variance error with the factor h or a differentiated shift with at least two factors h. The cubic term gives \(2h+O_\epsilon(k^{-5/6+\epsilon})\). In each case derivatives of K cost \(O_\epsilon(k^{-5/6+\epsilon})\) by (7). The argument is unchanged with any specified number of extra a derivatives. This proves (1).

## 5. Ratios and curvature

Use (1) at \(s=1\) with sufficiently many derivatives and \(J\ge3\). Taylor expansion gives
\[
        \log(z A_{k+1}/A_k)=
               \frac{2(x_a-k)+y_a-3/2}{k}
                                    +O_\epsilon(k^{-4/3+\epsilon}).
\]
Here the third Taylor term costs \(O(k^{-2})\) using (1) at zero and the bounded fourth derivative. Use
\[
           2B(a)+g'(a)=\tfrac{\kappa}{3}(1+a)^{2/3}.
\]
For \(j\le N\) in the integer experiment, \(p_j=N! A_j/(N-j)!\) by T1 §2. Hence \(p_{k+1}/p_k=m A_{k+1}/A_k\), giving the first assertion of (2). For \(m>1\) repeat at \(k+1\), where the next ratio is \(d_*(m-1)/k^2+O_\epsilon(k^{-5/3+\epsilon})\). Beyond that the remaining tail changes the factor after \(p_{k+1}\) by \(O(k^{-2})\), by T10 (2) or iteration of the uniform ratio. At \(m=1\) there is no further term. Take logarithms to conclude.

Finally use the second and third forward differences with step h in (1), with \(J\ge4\). They equal the integrals of the corresponding derivatives over sums of respectively two and three arguments from \([0,h]\) with product Lebesgue measure. Use (5) for the fourth derivative. Its pressure contribution is \(O(h^4 R)\), its Gaussian and cubic contributions have at least one factor h from differentiation in c, and (7) bounds the K term. In particular the fourth derivative is \(O_\epsilon(k^{-1/2+\epsilon})\) throughout. The change in the third derivative is therefore \(O_\epsilon(k^{-1+\epsilon})\), sufficient. The second derivative changes by \(O(k^{-1})\). The linear term from \(\log z\) cancels, proving (3). For the stated normalization multiply \(A_j\) by \(j!\), adding \(\log((k+2)/(k+1))=1/k+O(k^{-2})\) to the second difference. The remaining term is strictly negative for all sufficiently large k uniformly in the stated range.
