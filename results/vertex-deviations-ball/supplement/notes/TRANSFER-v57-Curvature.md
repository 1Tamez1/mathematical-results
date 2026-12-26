# TRANSFER T57 · The first curvature term of the ordinary vertex pressure

26 December 2026. A thin layer at the bottom of a tangent patch suffices to compute the first correction to the pressure at small real charges. The count used in the patch is independent of the curvature parameter. The main quantitative issue is that sites near a tie can change the weighted count discontinuously. Integration along the curved wall controls this effect without dividing by the slope or determinant of a random simplex.

## 1. Statement

Use \(d\ge2,\ m=d-1,\ r=(d+1)/2,\ p=(d+1)/(d-1)\) and
\[
           S=N^{1/r},\quad T=N^{1/p}=S^{m/2},\quad \eta=1/S .
\]
In the solid unit ball use volume-uniform positions and V the number of vertices. Denote by \(F_N(z,w)\) the log transform at z of the Poisson law with mean \(Ne^w\), and by \(K_{\rm i}(z)\) the corresponding log transform of N iid positions, N integral. Let \(\Lambda\) be the small-parameter pressure of T54. Define
\[
            \alpha_m=\begin{cases}1/2&m=1,\\1&m\ge2.\end{cases}
\]
There is a real analytic function \(C(z)\) near zero, with \(C(0)=0\), such that for small fixed real intervals about zero, uniformly in z,w therein,
\[
 \boxed{\begin{split}
 \frac1T F_N(z,w)
    &=e^{w/p}\Lambda(z)+\eta e^{(d-3)w/(d+1)} C(z)
           +O\big(\eta^{1+\alpha_m}(\log S)^{C_1}\big),\\
 \frac1T K_{\rm i}(z)
    &=\Lambda(z)+\eta\left(C(z)-\frac{\Lambda(z)^2}{2p^2}\right)
           +O\big(\eta^{1+\alpha_m}(\log S)^{C_1}\big).
 \end{split}}                                                          \tag{1}
\]
The bounds hold also after any fixed number of real parameter derivatives on smaller intervals, with the log exponent allowed to increase. Thus all fixed cumulants have this expansion. In particular for \(d=3\) the second terms of the two unscaled logarithms are \(C(z)\) and \(C(z)-\Lambda(z)^2/8\), up to a vanishing remainder. The statements identify a coefficient without requiring it to be nonzero.

The function C is specified below using flat Poisson patches and single insertions at their bottom. Use T52, in particular its proof of (9), T53 (1)–(4) and T54 (1), (5). The method applies only in a neighborhood of the ordinary, untilted Poisson and iid laws.

## 2. Formula using a flat patch

Use the construction of T53 with \(D=100(1+m)\), coordinates \((x,b)\), \(G(x)=(1-16|x|^2)_+^2\) and
\[
                    A(\eta)=a_d^{-1}\int_{|x|\le1/4}
                       G(x)(1-\eta |x|^2)^{-1/2}\,dx ,
                    \qquad a_d=d v_d .
\]
Here \(v_d\) is the unit ball volume. For \(R\ge2\) use the cylinder of T53 restricted to
\[
            |x|\le B_0 R,\quad b\le D^2 R^2,\qquad
                   B_0=20\sqrt m+5 .
\]
Its lower boundary is \(b=b_\eta(x)\), where
\[
 b_0(x)=|x|^2/2,\qquad b_\eta(x)=\frac{1-\sqrt{1-\eta |x|^2}}{\eta}
            =b_0(x)+\eta q(x)+O(\eta^2 R^6),\qquad q(x)=|x|^4/8 .      \tag{2}
\]
Always take \(0\le \eta m D^2R^2\le 1/100\). The upper root of the ball constraint is then above the cylinder, and \(b_\eta(x)\) is below its top here. Omitting the rest of the cylinder has no effect on the count W in T53 (1), including any tests for its competitors, by the bound in T53 §2. Explicitly we count i if \(|x_i|_\infty\le R\) and for some \(v\in[-10R,10R]^m\) the value \(b_i-v\cdot x_i\) is strictly below \(10R^2\) and all the corresponding values of the other points. The same test applies to any list in the cylinder.

Let \(E\) denote expectation for a Poisson sample \(\omega\) of intensity \(dx\,db/v_d\) between \(b_0\) and the top. Put
\[
 Z=E e^{zW(\omega)},\quad
 \langle U\rangle=E[U(\omega)e^{zW(\omega)}]/Z,\qquad
 \langle U\rangle_y=E[U(\omega+y)e^{zW(\omega+y)}]/Z .                  \tag{3}
\]
Here \(\omega+y\) includes an inserted point. In particular \(\langle1\rangle_y\) need not be one. Use the source sums
\[
   J_0=\sum_{\rm counted}G(x_i),\qquad
   J_1=\sum_{\rm counted}\nabla G(x_i)\cdot x_i\,(b_i-|x_i|^2/2).
\]
With \(y_0(x)=(x,b_0(x))\), define
\[
 \begin{split}
  L_R(z)=\frac1{A(0)}\bigg(&\langle J_1\rangle-
                    \frac{A'(0)}{A(0)}\langle J_0\rangle\\
      &-\frac1{v_d}\int_{|x|\le B_0 R}q(x)
           \big(\langle J_0\rangle_{y_0(x)}
                        -\langle J_0\rangle\langle1\rangle_{y_0(x)}\big)\,dx
                        \bigg).
 \end{split}                                                           \tag{4}
\]
For real z in a fixed small interval we will prove
\[
        C(z)=\int_0^z \lim_{R\to\infty} L_R(t)\,dt,\qquad
        |L_R(z)-C'(z)|\le C_2 e^{-cR}.                                 \tag{5}
\]
One may equivalently use limits from above for the inserted depths in (4), for almost every x. Throughout, constants may depend on fixed dimension, fixed derivative orders and a sufficiently small upper bound on the real charge.

## 3. Bounds on inserted configurations

Write \(R^{O(1)}\) for a polynomial upper bound, with constants allowed. We first prove the following useful consequence of the proof of T52. For any fixed integer L there is a small disk of z, independent of R, on which
\[
        \left|\frac{E\exp(z W(\omega+\boldsymbol y))}{Z}\right|
                         \le C_L                                       \tag{6}
\]
for lists of at most L deterministic distinct inserted points inside the flat cylinder above the lower graph. Points exactly on the graph may also be taken by limits as specified below. We use only a fixed L depending on d.

First work at \(0<\eta\) in T53, with the matched sample size \(N=\eta^{-r}\), arbitrary real. Insert at most L deterministic sites in the cylinder within the ball. Revisit the expansion of T52 with the masks giving W as in T53 §2. With the insertions fixed, each node still uses only the random process in its own enlarged neighborhood together with the fixed inserted sites there. Its active step still supplies a cap empty of random points, so the very same proof of T52 (5) applies. In T52 (6), the sum of the numbers assigned to a specified family of nodes is at most the random count in the union of their neighborhoods plus L. The extra factor \(e^{\epsilon L}\) is absorbed into a constant per nonempty node set there. The bounds of T52 (7)–(9) follow with constants depending on L. All comparisons use strict winners in finite lists. One can take interior insertions, so the last doubled height includes every strictly exposed point.

Delete all nodes whose neighborhoods contain some inserted site from both expansions. The remaining products are identical pointwise on the same random input. At a given scale there are at most \(C_d L\) deleted nodes by angular packing with the fixed enlargement. Summing the log increment estimate T52 (9) over deleted nodes and then over scales gives a bounded difference of logarithms. This proves (6) at positive curvature with the corresponding process and denominator. For fixed R and inserted points strictly above the flat graph, take \(\eta\downarrow0\). The mask W in the affine coordinates is identical on each fixed list independently of \(\eta\), and the region tends in volume to the flat region. Dominated integration of the Poisson series gives (6) since the denominator stays nonzero by T53 (4). Sites elsewhere in the matched ball integrate out. This proves the claimed bound for interior insertions.

For real z, (6) implies uniform factorial density bounds through each of the needed fixed orders, also in the presence of a fixed insertion. More precisely, for a nonnegative function of j points summed over distinct ordered random points of \(\omega\), its expectation with weight \(e^{z W(\omega+\boldsymbol y)}/Z\) is at most its integral with respect to the j-fold intensity times \(C_L\), provided \(j+|\boldsymbol y|\le L\). Expand the Poisson series and first select the ordered points. The remaining integral is the ratio in (6) with those points also inserted. The same bound with an extra \(1+\#\omega\) costs at most \(C_L R^{O(1)}\) by separating the selected points and a possible additional point, with one more order available. We will use the statement only for nonnegative tests or for absolute bounds at real z.
## 4. A quantitative tie estimate for an inserted site

Let \(y=(x,b)\), where \(b_0(x)\le b\le b_0(x)+h\), \(0<h\le1\). In the flat law of §2, for \(U=1,J_0\) one has the integrated estimate
\[
  \int_{|x|\le B_0 R}\ \sup_{0\le s\le h}
      |\langle U\rangle_{(x,b_0(x)+s)}-\langle U\rangle_{y_0(x)}|\,dx
                       \le R^{O(1)} h^{\alpha_m}.                     \tag{7}
\]
It suffices below to have the bound uniformly for all Borel choices of the displacement s as a function of x. We give a pointwise majorant independent of s.

For a fixed list, count changes as only b varies can occur only when a bounded-size subsystem changes feasibility. Here is a precise deterministic description. For each tested site i with \(|x_i|_\infty\le R\) write the comparisons as strict affine inequalities \(\alpha_j\cdot v<\beta_j\), including the slope box and the constant ceiling. The slope box can be made open since strict comparisons persist under a small movement to its interior. Each nonconstant row \((\alpha_j,\beta_j)\) involving sites is a difference of two position vectors in \(\mathbb R^{m+1}\) or of a position vector and the fixed ceiling vector \((0,10R^2)\), with signs arranged for the strict inequality. The box rows are fixed.

The strict system is infeasible exactly when a convex combination of the \((\alpha_j,\beta_j)\) gives \((0,\beta)\) with \(\beta\le0\). One direction follows by summing. For the other, strictly separate the compact convex hull of these rows from the downward ray if they are disjoint. The coefficient on the last coordinate is nonnegative, and if zero it can be increased slightly by compactness, retaining strict separation. Normalize it to one, giving \(\beta_j-\alpha_j\cdot v>0\). When the system is infeasible choose a convex combination minimizing the last coordinate with the first m zero and of minimal support among minimizers. Its columns \((\alpha_j,1)\) are linearly independent. Otherwise perturb in a dependence, either improving the value or removing a positive weight while retaining it. Thus the support size is at most \(m+1\).

For each possible independent support the weights solving \(\sum\lambda_j(\alpha_j,1)=(0,1)\) do not depend on b. For the sign of \(\sum\lambda_j\beta_j\), choose independent coordinate rows of \((\alpha_j,1)\) giving a square invertible matrix. These rows must include the last row since the support has a dependence among the \(\alpha_j\) with sum of weights one. Replacing the last row by \((\beta_j)_j\) gives the sign numerator up to the fixed determinant sign, by the row replacement formula. Thus if any test changes, one of these numerators has a zero for some intermediate b and is nonconstant in b. This includes changes at endpoints. The determinants use at most \(m+2\) sites, including the tested site. As functions of the inserted point y they are affine. Indeed the appearances of the inserted vector in the selected rows of coordinates are a rank-one change of the matrix, including if the inserted point itself is the tested site. The signed differences all use the same coordinate selection. If no insertion is present in a determinant it is constant for this comparison.

Consequently any change requires a witness using at most \(m+2\) other sites and a choice of one among a bounded number of determinant forms for that many sites. With the other sites fixed, a determinant capable of changing sign has nonzero coefficient of b, and after division by this coefficient the condition on x is
\[
                     -h\le |x|^2/2+a\cdot x+c\le0                     \tag{8}
\]
with a,c arbitrary but independent of x. Cases where weights or their positivity conditions fail may be included in this bound. For \(m=1\) this set has length \(O(\sqrt h)\) by completing the square. For \(m\ge2\) fix the last \(m-2\) coordinates. In the first two coordinates the set is an annulus or disk of area at most \(2\pi h\) by completing the square again. Its measure inside the displayed x domain is therefore at most \(C R^{m-2} h\). These estimates are uniform even as the coefficient of b approaches zero.

For two positive displacements bounded by h compare the expressions in (3). Off the union of the witness events all statuses, W and the source \(J_0\) are identical, since this source depends only on x at a counted site. On the union bound the absolute difference by \(1+\#\omega\) times the sum of the two exponential weights divided by Z. Under each of the two weights use the factorial density bounds in §3 through order \(m+4\) or larger. For a given x the upper bound is at most \(R^{O(1)}\) times a sum of integrals over up to \(m+2\) other sites of the indicators of (8) for the finitely many determinant forms, including the possibility of no other sites. This bound is independent of the two displacements. Integrating x first gives (7) for positive displacements. For a.e. x and almost every random list no nonconstant determinant vanishes at \(b=b_0(x)\), by the same quadratic argument with \(h=0\) and ordinary Poisson integration over the witnesses. Thus the comparison with the endpoint follows by convergence of the integrals as one displacement decreases to zero, dominated at fixed R by the exponential of a constant times \(1+\#\omega\) times that count plus one. The bound also gives a version with the indicated supremum, or its measurable majorant. This proves (7). Only integrated regularity is being asserted.

## 5. Removing a thin layer

Take small real z and \(w=0\). Consider \(\eta R^{C_3}\) sufficiently small for a fixed sufficiently large \(C_3\) depending on d. The curved process is precisely the flat one conditioned to have no points of the strip \(B_\eta=\{(x,b): |x|\le B_0R,\ b_0(x)\le b<b_\eta(x)\}\). Denote its count in the flat process by n and write \(J_\eta\) for the curved source expression of T53 on a list, defined also in the strip. Since G has Lipschitz first derivative and the source denominator there is bounded away from zero,
\[
           J_\eta=J_0+\eta J_1+O(\eta^2 R^{O(1)}\#\omega).
\]
The Poisson density in the coordinates is constant. By the definition of the masked derivative,
\[
        A(\eta)P_R(\eta,z,0)
             =\frac{\langle J_\eta{\bf1}_{n=0}\rangle}
                     {\langle{\bf1}_{n=0}\rangle}.
\]
The strip volume is \(O(\eta R^{m+4})\). Use
\(0\le{\bf1}_{n=0}-1+n\le n(n-1)/2\)
and the factorial bounds of §3. They give a denominator \(1+O(\eta R^{m+4})\), and both the quadratic count errors and the mixed source and count error in the expansion are \(O(\eta^2 R^{O(1)})\). Indeed one can include one extra factor \(1+\#\omega\) in each expectation. The quotient is therefore
\[
   \langle J_0\rangle+\eta\langle J_1\rangle
       -\frac1{v_d}\int_{B_\eta}
             \big(\langle J_0\rangle_y-\langle J_0\rangle
                                     \langle1\rangle_y\big)\,dy
                  +O(\eta^2 R^{O(1)}),                                \tag{9}
\]
by selecting the single strip point in the Poisson series.

Use (7) with \(h=C\eta R^4\) inside the strip, integrating the bound over its full vertical thickness. This allows evaluating the inserted quantities at the flat bottom with error \(O(\eta^{1+\alpha_m} R^{O(1)})\). The bottom expectations have polynomial bounds a.e. by §3 and the endpoint limit in §4. Hence (2) permits replacing the thickness by \(\eta q(x)\) with error \(O(\eta^2 R^{O(1)})\). Divide by \(A(\eta)\) and Taylor expand this nonzero smooth normalization. We obtain
\[
              P_R(\eta,z,0)=P_R(0,z,0)+\eta L_R(z)
                               +O(\eta^{1+\alpha_m}R^{O(1)})           \tag{10}
\]
with exactly (4). The estimates use absolute bounds under real weights in §3. We address differentiability of the resulting expansion separately.
## 6. Passing to the infinite patch and taking derivatives

For fixed R, T53 (2) and T54 (1) imply
\[
             |P_R(0,z,0)-\Lambda'(z)|\le C e^{-cR}
\]
by letting \(N\to\infty\). For \(R'\in[R,2R]\) compare (10) at the two radii with the same \(\eta=e^{-cR/2}\), decreasing c if needed. The positive-curvature left sides differ by \(O(e^{-cR})\) by T53 (2) at the matched N, and the zero-order terms by the same amount. The remainders divided by \(\eta\) are exponentially small since \(\alpha_m>0\). Thus \(|L_R-L_{R'}|\le C e^{-c'R}\) uniformly on the fixed small real interval. Iterating by doublings and comparing intermediate radii gives a uniform limit with the error in (5).

With \(R=C_4\log S\) and sufficiently large \(C_4\), (10) and T53 give the first expansion of (1) at \(w=0\) for the z derivative, by (5). Integration in z gives (1) there with the indicated C. For real w small use the exact equality \(F_N(z,w)=F_{Ne^w}(z,0)\), rescaling T by \(e^{w/p}\) and \(\eta\) by \(e^{-w/r}\). This proves the claimed exponent since \(1/p-1/r=(d-3)/(d+1)\).

Here are details justifying the derivatives and analyticity of the coefficient without differentiating a real error bound. Regard \(\eta\) as a small positive parameter with matching real N. On a fixed complex polydisk in z,w the holomorphic functions
\[
        U_\eta(z,w)=
            \eta^{-1}\big(T^{-1}F_N(z,w)-e^{w/p}\Lambda(z)\big)
\]
are bounded by \(C/\eta\) by T52 and T54. On a fixed real rectangle about zero they converge uniformly to \(e^{(d-3)w/(d+1)} C(z)\) with error \(O(\eta^{\alpha_m}(\log(1/\eta))^{C_5})\) as just proved. We give an elementary interpolation argument.

Rescale each variable by a small fixed positive factor so the real square \([-1,1]^2\) is in this rectangle and the complex polydisk of radii four in the original analytic domain after rescaling. For adjacent \(\eta,\eta'\) with \(\eta/2\le\eta'\le\eta\), approximate \(U_\eta-U_{\eta'}\) by its Taylor polynomial truncated through degree \(L=\lceil C_6\log(1/\eta)\rceil\) in each variable. The error on the complex polydisk of radii two is \(O(\eta^3)\) by the coefficient bounds if \(C_6\) is large. The polynomial on the real square is thus \(O(\eta^{\alpha_m}(\log(1/\eta))^{C_5})\). Its expansion in products of Chebyshev polynomials \(T_l(x)=\cos(l\arccos x)\) has coefficients bounded by four times this real supremum, by cosine orthogonality. On the fixed interval \([-1/2,1/2]\) every derivative of fixed order j of \(T_l\) has size \(O_j((1+l)^j)\) by differentiating the cosine. This bounds every fixed derivative of the differences on a smaller real square by the same power of \(\eta\) times a possibly increased log power. The Taylor remainder obeys the corresponding bound by Cauchy's inequality. Dyadic summation proves the convergence of all derivatives with this rate, and uniform convergence of derivatives identifies them as derivatives of the limit.

Also, on a sufficiently small fixed complex neighborhood of \([-1/2,1/2]\), \(|T_l|\le e^{\gamma l}\) for any prescribed \(\gamma>0\) by the analytic branch of \(\arccos\) there. Choose \(2 C_6\gamma<\alpha_m/2\). The same polynomial estimates then give a summable dyadic bound on that complex neighborhood in both variables. Thus the limit is holomorphic there, giving the asserted real analyticity of C. We have proved the first line of (1) with all fixed real derivatives, including in w.

Finally T54 (5) with \(F_{N,w}(z,0)/T=\Lambda(z)/p+O(\eta)\) gives the iid line of (1), including fixed z derivatives. In detail the normalized saddle error is \(O(T^2/N^2+1/N)=O(\eta^2+\eta^{1+m/2})\), within the stated bound in every dimension. The identities of §1 follow. The proof uses the wall graph only for the ordinary ball approximation around unit activity factor. There is no claim of a comparable error for a large fixed vertex charge.
