# Note Origins. Origin changes and compactness of relative gauge differences

This note addresses two possible obstructions to comparing different enclosed affine-area maximizers. Linear Hessian mass can concentrate even where the determinant is small. A height difference normalized in affine measure need not have an a priori unweighted Sobolev bound. The change of origin below gives compactness of the difference itself with the correct weight. The resulting lemma applies to arbitrary compact convex walls tending to a ball in **dimension four**, without any regularity of the walls.

## 1. Statement

Let $`d=m+1,\ \beta=1/(m+2),\ b=m\beta`$. Denote by $`P`$ the positive homogeneous gauge of a body L about an interior origin, $`p=P|_{\mathbb S^m}`$,
$$
   A=\nabla^2_S p+pI,\qquad
   F(A)=(\det A)^\beta=f,\qquad U=\sqrt f,\qquad
           \Omega(L)=\int_{\mathbb S^m}p^{-m} f\,dS .                        \tag{O1}
$$
A is the tangent restriction of the a.e. ambient Hessian at unit radius. In compact subcharts $`x=(y,1)`$, $`\phi(y)=P(x)`$, $`r=|x|`$, the Hessian is $`r^{-1}\Pi^\top A\Pi`$, where $`\Pi`$ projects the horizontal space onto $`x^\perp`$. Hence its determinant power is $`f(x/r)/r`$, since $`|\det\Pi|=1/r`$. This verifies the equivalence to [Rigidity (H1)](Rigidity.md). We use unnormalized spherical area.

Suppose two distinct maximizers $`L_+,L_-`$ in a common wall vary along a sequence, both tending in Hausdorff distance to the unit ball (the wall need not itself tend to it). Set
$$
  D=(p_+-p_-)/2,\quad \bar f=(f_++f_-)/2,\quad
                       t^2=\int\bar f D^2 .
$$
Then $`t>0,\ t\to0`$. For $`d=4`$, on a subsequence there is $`u\in H^2(\mathbb S^3)`$ such that
$$
  U_\pm D/t\to u\quad\text{strongly in }L^2,\qquad
        \int u^2=1,\quad \int u=0,\qquad
   (U_+-U_-)/t\rightharpoonup\beta(\Delta_S+m)u\quad\text{in }L^2 .          \tag{O2}
$$
There are sets of measure tending to zero outside which $`A_\pm\to I`$ uniformly and the restrictions of $`(A_+-A_-)/(2t)`$, extended by zero, converge weakly in $`L^2`$ to $`H(u)=\nabla_S^2u+uI`$. The restrictions may be further reduced by any sets of vanishing measure. The same compactness argument works if the Hessian exponent in (O5) below is replaced by any uniform $`L^p`$ bound with $`p>m/2`$, $`p>1`$, in another fixed dimension. This note does not assume such a bound in higher dimensions.

## 2. Uniform prerequisites, including an improved Hessian bound

The standing estimates of [Rigidity](Rigidity.md) and [Hessian](Hessian.md) give $`A>0`$ a.e. for each maximizer and a $`W^{2,1}`$ gauge locally off zero. Their shear estimates (H4), (N1), (N7) have constants bounded uniformly on fixed compact subcharts when $`\rho B\subset L\subset R B`$ with $`\rho,R`$ fixed. Indeed the Lipschitz bound, comparisons with the Euclidean gauge, choice $`\gamma<1/(2R)`$, compact lower bound for the chart Hessian of the Euclidean gauge, line mass and total affine area bounds used there are all uniform. No modulus for the a.e. Hessian enters these constants.

For the sequence at hand, $`p_\pm\to1`$ uniformly, $`\|\nabla_S p_\pm\|_\infty\to0`$, by convexity and the uniform convergence of the homogeneous gauges to the Euclidean norm on a fixed annulus. Both affine areas tend to the sphere area, by the inner-ball comparison and the tangent bound
$$
             F(A)\le 1+\beta\,\mathrm{tr}(A-I),\qquad
                                 \int\mathrm{tr} A=m\int p .                \tag{O3}
$$
The tangent bound is strict except at I, and the difference grows at least linearly for large trace since $`b<1`$. Thus $`A_\pm\to I`$ in $`L^1`$, $`f_\pm\to1`$ in measure. Furthermore $`\int f_\pm^{m+2}\le C`$ by the bounded gradient images in a finite chart cover, as in [Sections §2](Sections.md). Strong $`L^j`$ convergence holds for $`j<m+2`$.

For positive definite matrices put $`J(A,B)=F((A+B)/2)-(F(A)+F(B))/2`$. We need
$$
 \begin{split}
 J(A,B)&\ge c(\sqrt{F(A)}-\sqrt{F(B)})^2,\\
      |\chi(A)-\chi(B)|^2&\le C_\chi J(A,B) ,                                \tag{O4}
 \end{split}
$$
for any smooth compactly supported scalar cutoff $`\chi`$ in the positive definite cone. The first is (H3). For the second, take A in the support. Near A use the strictly negative definite second derivative of F, which follows from $`(\mathrm{tr}X)^2\le m\,\mathrm{tr}(X^2)`$. On bounded B away from A use strictness, valid also at the semidefinite boundary by considering the positive definite open segment. As $`\|B\|\to\infty`$, $`F((A+B)/2)\to\infty`$ uniformly here and is at least $`2^{-b}F(B)`$, so the gap tends to infinity. By the two-point shear estimate (H4), $`U`$ and $`\chi(A)`$ on compact gauge charts have uniformly bounded $`H^1`$ norms, using the corresponding Euclidean chart Hessians. Smoothly changing the frame and multiplying by smooth scalar factors preserves these estimates on buffered subcharts. For cutoffs in a moving frame use (O4) at the same base point and the uniformly bounded first base derivative of the transformed cutoff.

Here is a useful consequence of (N7), in every $`m\ge2`$:
$$
      \boxed{\quad \int_{\{\|A\|>L\}}\|A\|\le C L^{-4\beta}
                      \quad(L\ge1),\qquad
               \|A\|_{L^p}\le C_p\quad (1\le p<1+4\beta).\quad}               \tag{O5}
$$
In a fixed buffered box let $`a=\partial_{ii}\phi`$, $`M`$ the average of $`D^2\phi`$ over an i-line interval of radius h, $`N`$ the average of a over the middle half, and $`Q=1-\operatorname{avg}F(D^2\phi)/F(M)`$ on the larger interval. Then $`\int NQ\le C h^{4\beta}`$ by (N7), and $`M_{ii}\le C_0/h`$ by bounded slopes. The proof of (N3) showed
$$
       \operatorname{avg}(\sqrt{a/M_{ii}}-1)^2\le C Q.
$$
When Q is small, $`M_{ii}\le C N`$ by (N3), so the average on the middle half of $`a\,1_{\{a>4 C_0/h\}}`$ is at most $`C NQ`$ by this square bound. When Q exceeds a fixed small constant the same follows from the trivial bound N. Integrate over the buffered centers to bound the actual truncated integral on the box by $`C h^{4\beta}`$. Use $`h=4C_0/L`$ for large L. A finite sum over the diagonal entries controls the matrix norm, and chart comparability gives (O5). In $`m=3`$ we may use $`p=5/3>m/2`$.

## 3. Weighted first differences

For a fixed origin the arithmetic gauge mean is feasible because both gauges dominate the wall gauge. Maximality, (O4) and Taylor expansion of $`p^{-m}`$ as in (H4) give
$$
 \int J(A_+,A_-)+\int(U_+-U_-)^2\le C t^2 .
                                                                            \tag{O6}
$$
In detail the two weight errors are bounded by $`C\int \bar f D^2+C\int|D|\sqrt{\bar f}|U_+-U_-|`$; absorb by (O4). The same comparison holds with fixed inner and outer radii and a constant depending on them.

There is also a first-derivative estimate. For ordered indices $`i,j`$ of opposite sign take the gauge
$$
        ((1-\epsilon)P_i^2+\epsilon P_j^2)^{1/2},\qquad 0\le\epsilon\le1.
$$
This is convex by the triangle inequality and remains above the wall gauge. Write $`r=p_j/p_i`$. Differentiating its value and tangential Hessian at zero gives
$$
       \dot p=p_i(r^2-1)/2,\qquad
       \dot A=rA_j-(1+r^2)A_i/2+p_i\nabla r\otimes\nabla r .
$$
The last gradient is spherical. One-sided differentiation of the integral gives
$$
  0\ge\int p_i^{-m}
       \left[\beta r f_i\,\mathrm{tr}(A_i^{-1}(A_j-A_i))
           +\beta p_i f_i|\nabla r|_{A_i^{-1}}^2
           -\tfrac12 b f_i(r-1)^2-\tfrac12 m f_i(r^2-1)\right].
$$
Indeed the Hessian at $`\epsilon>0`$ dominates $`(1-C\epsilon)A_i`$ by the composition rule for the Euclidean norm, so the integrand difference quotient is bounded below by $`-C f_i`$ and Fatou applies. Replace the first term in brackets by its concavity lower bound $`r(f_j-f_i)`$. Add both orders. The nondifferential terms cost at most $`C\int[\bar f D^2+|f_+-f_-||D|]`$ in absolute value after first-order cancellation. This is $`O(t^2)`$ by (O6). Hence
$$
  \int f_i |\nabla r|_{A_i^{-1}}^2\le C t^2,\qquad
          \|U_i\nabla D\|_{L^l}\le C t,\qquad l=\frac{2p}{1+p}.                \tag{O7}
$$
The latter follows by Hölder using (O5), since $`\nabla D`$ is a bounded multiple of $`\nabla r`$ plus $`O(|D|)`$. It holds in chart coordinates as well, including for $`(\phi_+-\phi_-)/2`$. Note $`l>2m/(m+2)`$ in dimension four.

## 4. Opposite projections control variation of the square-root density

Work now on a fixed positive chart box with two larger buffers. Until §6 use $`A_i,f_i,U_i`$ for the corresponding **chart** quantities and put $`a=\phi_+-\phi_-`$, the full height difference. All $`L^l,L^2`$ bounds above hold with these changes up to fixed factors. Write $`e`$ for a horizontal coordinate vector. Common translation of both bodies and the wall by $`\lambda e`$ changes the chart parameter by
$$
  Y_i(y)=y+\lambda\phi_i(y)e,\qquad
  \phi_i^\lambda(Y_i(y))=\phi_i(y),\qquad
  f_i^\lambda(Y_i(y))=\frac{f_i(y)}{1+\lambda \partial_e\phi_i(y)} .         \tag{O8}
$$
The gauge formula follows from the translated physical surface. The density formula follows by translation invariance of its affine element and the first formula, or by taking the determinant of the transformed Hessian. These maps are uniformly bi-Lipschitz for all sufficiently small $`|\lambda|`$ by the slope bound. The same calculation holds on the negative chart.

Uniformly for these translations, the right side in (O6) computed for the translated pair is $`O(t^2)`$. Indeed at $`Y_i(y)`$ the translated height difference is at most $`C|a(y)|`$ by Lipschitz continuity. For the global integral use the full two charts in the form
$`\int |a|^2(\phi_++\phi_-)^{-m-2}(f_++f_-)\,dy\asymp t^2`$;
the two gauge weights are comparable before and after the translation and (O8) cancels the Jacobian. Thus setting $`z=Y_j^{-1}Y_i(y)`$ and
$$
  J_{ij}=\frac{1+\lambda\partial_e\phi_i(y)}{1+\lambda\partial_e\phi_j(z)}
$$
gives $`\int |U_i(y)-\sqrt{J_{ij}}U_j(z)|^2\,dy\le Ct^2`$ on the buffered box for both orders.

For each y with $`a(y)\ne0`$ set
$$
    z=y+\tau a(y)e,\qquad
    \lambda_{ij}(y,\tau)=\frac{\tau a(y)}{\phi_i(y)-\phi_j(z)} .
$$
Use $`|\tau|\le\tau_0`$ for a fixed sufficiently small $`\tau_0>0`$. Then $`Y_j(z)=Y_i(y)`$ for that $`\lambda_{ij}`$, which has the sign of $`\tau`$ in order $`+,-`$, and opposite sign in the other order. Its magnitude is comparable to $`|\tau|`$. For fixed y the change from $`\tau`$ to $`\lambda_{ij}`$ is uniformly bi-Lipschitz. Indeed the denominator is $`\pm a(y)+O(|\tau a(y)|)`$, and differentiation gives numerator $`a(y)[\phi_i(y)-\phi_j(z)+\tau a(y)\partial_e\phi_j(z)]`$ over its square. Integrate the preceding estimates in $`\lambda`$ first, then make this change for each y. For fixed $`\tau`$ the map $`y\mapsto z`$ is uniformly bi-Lipschitz too. We can replace both $`U_i`$ by $`U=U_+`$ at cost $`O(t)`$ in $`L^2(dy\,d\tau)`$ by (O6). We have therefore proved for the two resulting J values
$$
  \|U(y)-\sqrt{J_{ij}}\,U(z)\|_{L^2(dy\,d\tau)}\le Ct,\qquad
  \|(U(y)+U(z))(J_{+-}-J_{-+})\|_{L^2(dy\,d\tau)}\le Ct.                    \tag{O9}
$$
The second inequality uses subtraction, bounded positive Jacobians and either of the first inequalities. At $`a=0`$ take $`z=y`$ and both J equal to 1.

The **opposite orders** remove the cost of the old slopes. Put $`p_i=\partial_e\phi_i`$ within this paragraph and $`s_i=p_i(z)-p_i(y)`$. The two $`s_i`$ have the same weak sign by one-dimensional convexity. We have
$$
  J_{+-}-1=c_+(\partial_e a-s_-),\qquad
  J_{-+}-1=c_-(\partial_e a+s_+),
$$
where $`c_+=\lambda_{+-}/(1+\lambda_{+-}p_-(z))`$, $`c_-=-\lambda_{-+}/(1+\lambda_{-+}p_+(z))`$ have the same sign and bounded absolute values. Consequently
$$
          |J_{ij}-1|\le C|\partial_e a(y)|+C|J_{+-}-J_{-+}|.
$$
Using $`U(y)`$ to multiply this bound, (O7) and (O9) yield
$$
 \|U(z)-U(y)\|_{L^l(dy\,d\tau)}\le Ct,\qquad
 \|(a(y)/t)(U(z)-U(y))\|_{L^2(dy\,d\tau)}=o(1).                              \tag{O10}
$$
For the last bound, the $`O(t)`$ errors cost $`O(\|a\|_\infty)`$ and the remaining term costs at most $`C\|\partial_e a\|_\infty \|aU/t\|_2`$. Both go to zero by convergence to the sphere. All pointwise derivative identities are on the full-measure sets supplied by the bi-Lipschitz changes above.

## 5. Compactness without an unweighted estimate on the normalized height

Choose a smooth nonnegative density $`\rho`$ of integral one supported in $`(-\tau_0,\tau_0)`$. For each coordinate e put
$$
        v_e(y)=\frac{a(y)}t\int U(y+\tau a(y)e)\rho(\tau)\,d\tau .
$$
By (O10), $`\|v_e-aU/t\|_2=o(1)`$. Also
$$
       \partial_e v_e=-\frac1t\int U(z)(1+\tau\partial_e a(y))
                                                \rho'(\tau)\,d\tau ,
             \qquad \|\partial_e v_e\|_l\le C .                             \tag{O11}
$$
For smooth U use the product rule and integrate in $`\tau`$, canceling the term with $`\partial_e a\,\rho`$. The identity extends by smooth $`L^2`$ approximation of U at every fixed stage by the uniform bi-Lipschitz bound in y. Subtract $`U(y)`$ inside the integral. The difference is bounded by (O10), and the constant part is $`\partial_e a(y)U(y)/t`$, controlled by (O7).

The approximations **differ with the direction**. Here is why that suffices. Localize all of them by the same smooth compact cutoff and use Fourier series on a larger periodic box. Their $`L^2`$ errors are still $`o(1)`$, and the respective derivatives are bounded in $`L^l`$ by (O11). On a dyadic frequency annulus $`|\xi|\asymp K`$ in the cone $`|\xi_e|\ge|\xi|/\sqrt m`$, the $`L^2`$ norm of the coefficients of the approximation $`v_e`$ is at most
$$
                        C K^{-1+m(1/l-1/2)} .
$$
Indeed divide its derivative coefficients by the e frequency. Their $`L^2`$ norm on the annulus is bounded by $`C K^{m(1/l-1/2)}`$ by testing against unit $`L^2`$ trigonometric polynomials there, whose sup norm is $`O(K^{m/2})`$, then interpolating to $`L^{l/(l-1)}`$. The exponent after division is strictly negative. Sum the annuli for each e, charging the $`L^2`$ approximation error just once on its full cone. All frequencies lie in one of these finitely many cones. Finite-frequency compactness and a diagonal subsequence now give local strong $`L^2`$ convergence of $`aU/t`$. A finite cover and the chart formulas give the first assertion of (O2) for the plus sign. The minus sign has the same limit by (O6) and $`\|D\|_\infty=o(1)`$. The normalization gives $`\int u^2=1`$.

## 6. Identifying the weak Hessian without dividing by the curvature on exceptional sets

We record the restriction argument since a pointwise small exceptional set alone does not permit integration by parts. Work in a chart box with the Euclidean Hessian $`A_*(y)=D^2|(y,1)|`$ as reference. For fixed small $`\delta>0`$ choose a smooth cutoff $`\chi_y`$ equal to one for $`|A-A_*|\le\delta/2`$, supported where $`|A-A_*|<\delta`$. It has a common compact support in the open matrix cone over a buffered box. For $`g_i=1-\chi_y(A_i(y))`$, (O3)–(O4) give $`g_i\to0`$ in $`L^2`$ and a bounded $`H^1`$ norm. Use rectangles aligned with any one fixed unit direction e. On each rectangle the elementary one-dimensional inequality followed by Cauchy–Schwarz gives
$$
  \int_{e^\perp}\sup_{\text{line interval}}|g_i|^2
       \le C\|g_i\|_2(\|g_i\|_2+\|\partial_e g_i\|_2)\longrightarrow0 .
$$
Use continuous representatives on a.e. such line. Except for entire lines of vanishing transverse measure, both chart Hessians are within $`\delta`$ of $`A_*`$ a.e. along the whole interval. Choose $`\delta\downarrow0`$ sufficiently slowly. Do this for finitely many buffered rectangles covering the smaller test regions, in the coordinate directions and the normalized pairwise sums.

On the retained lines in a given direction, $`(\phi_+-\phi_-)/(2t)`$ restricted there and extended by zero converges strongly in $`L^2`$ to $`r u(x/r)`$, by §5 and uniform convergence of the density there to $`1/r`$. The restriction of $`(A_+-A_-)/(2t)`$ has bounded $`L^2`$ norm there, by (O6) and strict uniform quadratic concavity on the fixed compact matrix range. For each stage integrate the ee component twice by parts along just these lines against a smooth compact test. This is legitimate by $`W^{2,1}`$ and slicing. The weak limit is the distributional ee derivative of $`r u(x/r)`$, necessarily in $`L^2`$. Restricting this bounded sequence further to the intersection of the retained sets for all directions does not change any weak limit, by absolute continuity of the squared test integral. Polarization identifies every second derivative, proving interior $`H^2`$ regularity. Returning to the sphere and using a finite cover gives the asserted weak limit $`H(u)`$ outside sets of vanishing measure. The same procedure with one integration by parts and the reflexive $`L^l`$ bound in (O7) yields, in spherical notation,
$$
                 U_i\nabla_S D/t\rightharpoonup \nabla_S u
                                        \quad\text{in }L^l.                  \tag{O12}
$$
Indeed on the retained sets one can divide by the weights uniformly, identify the unweighted weak limit, and multiply back. On the deleted sets the original weighted quantities pair to zero in the limit with every fixed $`L^{l/(l-1)}`$ test. The zeroth-order term in changing a homogeneous derivative to a spherical one is covered by §5.

On the retained sets in spherical variables, Taylor expansion between $`A_-`$ and $`A_+`$ in the function $`\sqrt F`$ identifies the weak limit of $`(U_+-U_-)/t`$ as $`\beta\,\mathrm{tr}H(u)`$. This holds globally by (O6) with the same test-integral argument. Finally subtract the two equal areas and divide by $`2t`$. The mean weight multiplying $`(U_++U_-)(U_+-U_-)/(2t)`$ tends uniformly to 1, and the sum of the U's tends strongly in $`L^2`$ to 2. The remaining term tends to $`-m\int u`$ by §5 applied to $`\bar f D/t`$ as a sum of products. Therefore
$$
                  0=\int[\beta(\Delta_S+m)u-mu].
$$
Since $`b<m`$ and the Laplacian integrates to zero, $`\int u=0`$. This finishes (O2).

## Boundary and reproduction

(O2) is a conditional compactness statement for pairs, preparatory to a contradiction. It does not show two such maximizers exist. The essential strict threshold for the frequency estimate as written is $`p>m/2`$. A dimension-free substitution of $`p=1`$ fails. The restrictions in §6 are applied to first or second derivative **tests**, never to a differentiated moving cutoff. Translation in (O8) is common to both bodies and their whole wall. Shifting one body independently need not preserve maximality. To check the argument, confirm (H1), (H3)–(H4), (N3), (N7) and the chart determinant integral at the following versions, then apply (O9) in the two opposite orders before summing the frequency annuli. This is an analytic proof, with no machine-verification claim.

Inputs: Note [Rigidity](Rigidity.md), Note [Hessian](Hessian.md), Note [Sections](Sections.md).
