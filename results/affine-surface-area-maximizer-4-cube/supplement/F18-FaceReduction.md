# Note F18. A scalar comparison on the closed simplex of weights

## 1. Scope and conclusions

Keep the original four-cube $`[-1,1]^4`$, generalized affine area and zero volume term. The sufficient comparison Note [F14](F14-PressureError.md) (2) quantifies over three reference weights, three rival weights and six independent rival matrix entries, with some weight ratios unbounded. Here we give an equivalent test with no matrix choices and no uniform constant to find. It uses pointwise strict tests, including their lower dimensional versions on faces. We also show that a strict test on one trial persists under the type of perturbation required in Note [F16](F16-TrialContinuation.md), without control of third derivatives of the changed gauges. The size of the allowed perturbation in this result is existential.

Use a reference of Note [F14](F14-PressureError.md) §1. Recall $`\alpha=4/5,\ \beta=1/5,\ k=12/5,\ a=1/5,\ B=7/10,\ \delta=2/25`$. All data in the test are specified in §2 below. We use $`\mathcal G,\mathcal D`$ in [F14](F14-PressureError.md) (4)–(5) at its shift $`a`$, including the correction in (5).

**F1.** At every nonvertex point of the closed simplex, let $`I`$ be the set of positive weights, $`h=4-|I|,\ n=3-h`$ and $`\nu=1-h\delta`$. Thus $`n`$ is the dimension of that face, possibly three. Use the active weights $`w_I`$, and every positive probability vector $`v`$ on $`I`$ satisfying
$$
  (z_i/z_l)^{7/12}\le v_i/v_l\le (z_i/z_l)^{7/2}
                  \quad (i,l\in I,\ z_i\ge z_l).                          \tag{1}
$$
In particular a tie of active exponentials requires a tie of these target weights. Omitting any largest weight $`w_j`$, compute the scalars $`m(v)`$ and, when $`m(v)>0`$, $`\Lambda(v)`$ in §2. The following test is equivalent to [F14](F14-PressureError.md) (2) for some uniform $`\gamma>0`$:
$$
 \boxed{
 \begin{split}
       &m(v)>0\quad\text{for all (1)},\\
       &\Lambda(v)<0\quad\text{for all (1) with } v\ne w_I,\\
       &-D^2_v\Lambda(w_I)>0 .
 \end{split}}                                                            \tag{2}
$$
The Hessian acts on the full $`n`$-dimensional space of changes of sum zero, even at ties. The function there is defined locally without the constraints (1) and has value and first derivatives zero at $`w_I`$. Use all nonvertex points, or omit the neighborhoods of the vertices already covered by [F14](F14-PressureError.md) F2. These are pointwise requirements on the remaining continuum. In particular (2) at just finitely many weights does not suffice.

**F2.** At a nonvertex boundary point the minimum comparison with specified limiting active data is exactly the reduced one in (5) below. All bounded transverse ratios can be minimized out, with no residual feasibility restriction on the active data besides (1). For ratios escaping to infinity the sharp bound is
$$
   \liminf\frac{\mathcal G}{\sum_{i\notin I}\bar w_i/w_i}\ \ge\ 1/75        \tag{3}
$$
as the reference tends to this point through strictly ordered data, the denominator tending to infinity. This holds for the full rival matrix interval. Sharpness concerns this algebraic test, without requiring the simultaneous realization of the data by maximizing bodies.

**F3.** Suppose a trial $`q`$ of [F16](F16-TrialContinuation.md) §1 passes (2). For some $`d_0,\gamma_0>0`$, all the relative Hessian changes $`p=q+u`$ of [F16](F16-TrialContinuation.md) (3) with $`d\le d_0`$ pass the algebraic inequality [F14](F14-PressureError.md) (2) with $`\gamma_0`$, using the data of [F15](F15-TrialInverse.md) (7), (14) at $`p`$. This only tests the data in the open simplex, with no assertion that every such $`p`$ has all the regularity of an F14 reference. A stationary root in that neighborhood therefore forces equality of every pair of global maximizing bodies by [F14](F14-PressureError.md) F3. The existence of such a root, the tests (2) for a specific trial, and an effective neighborhood sufficient for the continuation remain open.

## 2. Formula for the test

Write $`H=\sum w_i\log w_i,\ F`$ for the log support, and $`G_0=F-H/2`$. Use the continuous derivatives of $`G_0`$ through nonvertex faces. In the chart omitting $`w_j`$, set $`g_i=\partial_i G_0`$ for $`i\ne j,\ g_j=0`$. For all four labels put
$$
    \chi_i=\frac{\exp(g_i/B)}{\sum_l w_l\exp(g_l/B)},\qquad z_i=w_i\chi_i .
$$
Thus $`\chi_i`$ is the extended $`z_i/w_i`$. Products of these ratios below include the vanishing labels.

Use [F14](F14-PressureError.md) (4) in dimension $`n`$ on the active labels. In detail let $`u=(w_i)_{i\in I\setminus\{j\}}`$, $`\bar u=(v_i)_{i\in I\setminus\{j\}}`$,
$$
 \begin{split}
   P&=\operatorname{diag}(u)-uu^t,\quad
   J=I_n-\sqrt u\sqrt u{}^t,\quad A=J^{-1/2}\operatorname{diag}(u^{-1/2}),\\
   U&=P^{-1}/2+D^2_{u}G_0,\quad L=(U+aP^{-1})^{-1},\quad
   T=(ALA^t)^{-1}-aI_n,\quad \Pi=\pi(T),\\
   B_*&=J^{-1/2}\operatorname{diag}\big(\sqrt{v_i/w_i}\big)_{i\in I\setminus\{j\}}\bar J^{1/2},\qquad
   \bar J=I_n-\sqrt{\bar u}\sqrt{\bar u}{}^t,\\
   \bar P^\#&=B_* B_*^t,\quad \bar L^\#=B_*l(Y)B_*^t,\qquad
   \bar L=A^{-1}\bar L^\# A^{-t},\qquad Z=A(\bar u-u) .
 \end{split}
$$
Here $`Y`$ is a formal symmetric $`n`$ by $`n`$ variable. Complete $`L,\bar L`$ by the omitted row and column with row sums zero, and denote their active diagonals by $`L_i,\bar L_i`$. Use [F14](F14-PressureError.md) §2 for $`Q,R,\pi,l,f,\mathfrak f,K,c_*,b_i^*,\kappa`$, retaining $`1/4`$ and the original constants in every dimension. In particular $`l(Y)=(aI_n+Y)/(a(1+a))`$, $`f(y)=y^\beta(1-y)^\alpha,\ \mathfrak f(Y)=\det f(Y)`$ and $`\pi_t=1/7`$ is the transverse reference value.

With $`s_i=1-w_i,\ \bar s_i=1-v_i,\ d_i=\bar s_i/s_i`$ for $`i\in I`$, compute the affine function
$$
 \begin{split}
    c_i&=c_* \left(\prod_{\text{all }l}\chi_l\right)^\delta
           \frac{z_i^2(1-z_i)^\kappa}{\mathfrak f(\Pi)f(\pi_t)^h},\\
    \nu (\ell_0+D:Y)
       & =1-3\delta+Q(T):\bar P^\#+R(T):\bar L^\#
                             +(Q(T)-kR(T))[Z,Z]\\
       &\quad+\sum_{i\in I}c_i\left\{ K(d_i)[b_i^*+k(v_i-1/4)]
                 +d_i K'(d_i)\left(\frac{\bar L_i}{\bar s_i}
                                  -\frac{L_i}{s_i}\right)\right\},\\
    C_v&=\left(\frac{\prod_{i\in I}(v_i/w_i)^\delta}
                                    {\mathfrak f(\Pi)}\right)^{1/\nu}.    \tag{4}
 \end{split}
$$
Here $`D`$ is symmetric. The reduced comparison before matrix elimination is
$$
             \mathcal G_{\rm red}(v,Y)
                 =\nu\{\ell_0+D:Y-C_v\mathfrak f(Y)^{1/\nu}\},
                       \qquad 0\le Y\le I_n .                              \tag{5}
$$
In particular for $`h=0`$ this is [F14](F14-PressureError.md) (5).

Let $`b_i`$ now denote the eigenvalues of $`D`$, for $`1\le i\le n`$. Put
$$
    m=\ell_0+\sum_i \min(b_i,0).
$$
When $`m>0`$, take the unique positive solution $`t`$, with $`0<y_i<1`$, of
$$
 \frac{\beta-y_i}{y_i(1-y_i)}=\frac{\nu b_i}{t},\qquad
     t=\ell_0+\sum_i b_i y_i,\qquad
 \Lambda=\log C_v+\nu^{-1}\sum_i\log f(y_i)-\log t .                       \tag{6}
$$
In (6) only the first two relations determine the solution. The last defines $`\Lambda`$. For each $`t>0`$ the first relation is scalar and quadratic or linear. The test $`\Lambda<0`$ may equally be made by products of rational powers with no logarithms.

At $`v=w_I`$, if $`\pi_i`$ are the eigenvalues of $`\Pi`$,
$$
          m=1-\nu^{-1}\sum_i\left\{
                       (1-\beta/\pi_i)_++((\beta-\pi_i)/(1-\pi_i))_+
                                  \right\}.                              \tag{7}
$$
Indeed at those weights $`K(1)=K'(1)=0,\ \ell_0+D:\Pi=1`$ and
$`\nu D=(\beta I_n-\Pi)\Pi^{-1}(I_n-\Pi)^{-1}`$
by [F14](F14-PressureError.md) §2 or by differentiating (5) at equality. Thus $`\Lambda(w_I)=0`$ when the first test holds, using $`t=1`$ and the eigenvalues of $`\Pi`$ in (6).

## 3. Limits on faces and elimination of the vanishing weights

Fix a nonvertex limit, keep the same omitted largest index along a subsequence and order coordinates so that the active ones precede the others. In the full calculation the matrices $`T,\Pi`$ of F14 converge to $`T\oplus I_h/2,\ \Pi\oplus\pi_t I_h`$ in the notation of §2. Indeed the full $`U`$ is $`P^{-1}/2+D^2G_0`$ with the full $`P`$, and $`T=A^{-t}U A^{-1}`$. The factors of $`\operatorname{diag}\sqrt u`$ in $`A^{-1}`$ kill the inactive entries of the bounded second derivative, and $`J`$ converges blockwise. The positive spectral bounds persist on the active block. The expression for $`\chi`$ follows by differentiating $`F+aH`$. Thus the four correction coefficients $`A_i/\widehat\Phi`$ of F14 tend to $`c_i`$ on $`I`$ and to zero elsewhere.

For any admissible target the inactive $`\bar w_i`$ tend to zero by the lower exponent $`7/12`$ in (1), and active entries stay positive uniformly along the sequence by the upper exponent. All $`\bar s_i,s_i`$ stay bounded below. Hence the corrections are bounded, since $`0\le L_i/s_i,\bar L_i/\bar s_i\le1/a`$ in the full calculation.

First write $`r_i=\bar w_i/w_i,\ H_*=\sum_{i\notin I}r_i`$ and suppose $`H_*\to\infty`$. The determinant term in [F14](F14-PressureError.md) (5) is $`O((1+H_*)^{h\delta})=o(H_*)`$. In the full notation there,
$$
            |A(\bar u-u)|^2=O(1)+O\left(\sum_{i\notin I}\bar w_i r_i\right)
                    =o(H_*) .
$$
The full $`\bar P^\#/H_*`$, up to a subsequence, tends to zero on the active block and a nonnegative diagonal of trace one on the other block, by (4) of F14. Also $`\bar P^\#/(1+a)\le\bar L^\#\le\bar P^\#/a`$. On that limiting transverse block $`Q=-2/25`$ and $`R=14/125>0`$. This proves (3), since $`-2/25+(14/125)/(1+a)=1/75`$. Taking the full target matrix zero attains this limiting coefficient whenever $`H_*\to\infty`$. Such sequences exist, for example use all target weights proportional to $`z_i^{7/12}`$, approaching the face with distinct weights.

Now take bounded ratios and pass to limits, denoting the transverse limits again by $`r_i\ge0`$. Write $`Y_{\rm full}`$ for the limiting target matrix in [F14](F14-PressureError.md) (4), $`Y`$ for its active compression, $`y_i`$ for its transverse diagonal. The full $`B_*`$ in that formula converges to the direct sum of the active $`B_*`$ and $`\operatorname{diag}\sqrt{r_i}`$. The vector $`A(\bar u-u)`$ has zero transverse limit. In the active $`\bar L_i`$'s even the omitted diagonal has no transverse contribution, since $`A^{-1}`$ cancels the transverse rows. Thus the exact limiting expression for $`\mathcal G`$ is
$$
  \nu(\ell_0+D:Y)+\sum_{i\notin I} r_i C(y_i)
       -\frac{\prod_{i\in I}(v_i/w_i)^\delta\prod_{i\notin I}r_i^\delta}
                    {\mathfrak f(\Pi)f(\pi_t)^h}\mathfrak f(Y_{\rm full}),
    \qquad C(y)=\frac{1+35y}{75} .                                       \tag{8}
$$
Here $`C(y)=Q(1/2)+R(1/2)l(y)`$.

By applying the block determinant bound to $`Y_{\rm full}`$ and $`I_3-Y_{\rm full}`$,
$`\mathfrak f(Y_{\rm full})\le\mathfrak f(Y)\prod_{i\notin I} f(y_i)`$.
The bound follows by Schur complementation for positive definite blocks and continuity at the boundary. Also $`f(y)/C(y)^\delta`$ is maximized strictly at $`\pi_t`$, with strictly negative second derivative there, and $`C(\pi_t)=\delta`$, by [F14](F14-PressureError.md) §5. Set
$$
       H_i=r_i C(y_i)/\delta,\qquad
       H_0=C_v\mathfrak f(Y)^{1/\nu}.
$$
It follows from weighted arithmetic and geometric means that (8) is at least
$$
   \nu(\ell_0+D:Y)+\delta\sum_{i\notin I}H_i
                        -H_0^\nu \prod_{i\notin I}H_i^\delta
           \ \ge\ \mathcal G_{\rm red}(v,Y).
$$
Achieve the last value by $`Y_{\rm full}=Y\oplus\pi_t I_h,\ r_i=H_0`$ for all inactive labels, including when $`H_0=0`$.

For attainability in limits, the active $`v`$'s in (1) can all be approximated. Indeed $`w,z`$ have the same ordering, strictly on unequal labels by strict convexity of $`F+aH`$ and permutation symmetry. This also applies on active subfaces by restriction. Perturb active weights to be distinct without reversing strict inequalities. For successive active labels in decreasing order, write $`\log(v_i/v_l)`$ as $`\xi\log(z_i/z_l)`$ with $`7/12\le\xi\le7/2`$, choosing any such $`\xi`$ at ties. Use the same exponents on the perturbed active labels and renormalize them to their assigned total. For $`h>0`$ choose successive inactive reference weights $`\epsilon,\epsilon^2`$ as needed, and scale the active ones by their remaining mass. Give the inactive target weights the specified positive constant multiples of their reference weights, using $`1/|\log\epsilon|`$ as the multiple when the desired limit is zero. At each successive gap involving an inactive label the exponent ratio tends to one since $`\chi_i`$ tend to positive constants. The constraints for all pairs follow by summation of successive log gaps. This realizes even arbitrary finite nonnegative transverse ratios in the limit. The matrix variable is independent. This proves F2.

## 4. Local strictness and its scalar form

Use ordinary active probability coordinates with $`v_j`$ dependent, the transverse ratios $`r_i`$ and the symmetric entries of the full target matrix as variables for (8). Without (1) the full expressions for nearby references converge with two derivatives in these variables near their equality data. Indeed put $`\bar w_i=v_i`$ on the independent active labels, $`\bar w_i=w_i r_i`$ on inactive ones and determine $`\bar w_j`$ by the sum. In $`A(\bar u-u)`$ the transverse factors then involve $`\sqrt{w_i}(r_i-1)`$. Formula [F14](F14-PressureError.md) (4) has $`\sqrt{\bar w_i}=\sqrt{w_i}\sqrt{r_i}`$ there. The square roots of $`J,\bar J`$ and inverses stay in their regular range, as do the arguments of $`f,K`$ and the ratios used in the correction near equality. This proves the claimed convergence. The discrepancy $`\mathcal D`$ converges as well, and is uniformly comparable near equality to squared distance to equality in these variables. In particular (8) has value and first derivatives zero at equality by [F14](F14-PressureError.md) (5).

The following two properties of (8) are equivalent to the corresponding properties of (5).

* The value is strictly positive on all the indicated data satisfying (1) except equality, meaning $`v=w_I,\ Y=\Pi`$ and, when present, transverse ratios one and full matrix $`\Pi\oplus\pi_t I_h`$.
* The unrestricted Hessian at equality is positive definite.

For strict positivity, use the actual minimum in §3. At active equality its value is zero, $`H_0=1`$, and each of the inequalities in §3 must be an equality to attain zero. All $`H_i`$ must then be one, $`y_i=\pi_t`$, and the determinant bound forces all off-block entries zero. For the Hessian, the minimizing choice in §3 depends smoothly on the active variables near equality, so full positivity implies reduced positivity by restriction. In the other direction the gap over (5) bounds below, near equality, a positive constant times
$$
        \sum_{i\notin I}\big\{(H_i-H_0)^2+(y_i-\pi_t)^2\big\}
            +\|Y_{\rm full}-(Y\oplus\operatorname{diag}(y_i))\|^2,            \tag{9}
$$
where the norm denotes distance to the block diagonal matrix $`Y\oplus\operatorname{diag}(y_i)`$. Indeed the arithmetic-geometric mean gap has positive Hessian in the $`H_i`$'s at $`H_i=H_0=1`$, namely $`\delta I_h-\delta^2\mathbf1\mathbf1^t`$. The scalar $`f/C^\delta`$ gives the second squares. For the matrix part, $`\log\mathfrak f`$ has strictly negative definite Hessian in the open matrix interval by differentiating the two log determinants, and at block diagonal data its first derivative on the discarded entries is zero. All multiplicative factors in these gap estimates stay positive and bounded below locally. The terms of (9) together with the active distance squared control the full distance squared by $`r_i=\delta H_i/C(y_i)`$ and smoothness of $`H_0`$. This proves the equivalence.

Here is the scalar reduction of these properties for (5), adapting Note [F12](F12-WeightTest.md) §4. The minimum of the affine part $`\ell=\ell_0+D:Y`$ is $`m`$ and can always be achieved at a projection by diagonalizing $`D`$. Thus $`m>0`$ is necessary for the stated strict positivity, since projections are never the interior reference $`\Pi`$. When $`m>0`$, maximize
$$
                 \log C_v+\nu^{-1}\log\mathfrak f(Y)-\log\ell
$$
on the open matrix interval. Its maximum is interior since it tends to minus infinity at the boundary. In an eigenbasis of $`D`$, retaining only the diagonal entries of $`Y`$ increases it strictly unless the matrix is already diagonal, by the determinant bounds in §3. Every maximum therefore satisfies (6). The left hand fraction there is strictly decreasing onto $`\mathbb R`$. For the resulting $`y_i(t)`$ the function
$$
 W(t)=\ell_0+\sum_i b_i y_i(t)-t
$$
has $`W(0+)=m,\ W(+\infty)=-\infty`$, and
$$
 W'(t)=-1+\nu^{-1}\sum_i
                  \frac{(\beta-y_i)^2}{(\beta-y_i)^2+\alpha\beta}.
$$
This follows by implicit differentiation. Each nonconstant summand decreases as $`t`$ increases. Thus $`W`$ has exactly one positive root, with strictly negative derivative there. The maximizing matrix is unique, including on repeated eigenspaces.

The Hessian in the matrix variable of the displayed log ratio is strictly negative definite there. On the diagonal variables it is minus the diagonal with entries
$`(\beta/y_i^2+\alpha/(1-y_i)^2)/\nu`$, plus the rank-one term $`bb^t/t^2`$. The condition that this term have relative operator norm below one is precisely $`W'(t)<0`$ using (6). The off-diagonal part has no mixed terms with these variables and is strictly negative definite by the log determinants. This proves smoothness of the maximizing matrix and of $`\Lambda`$ in the active target variables near equality, by the implicit function theorem in matrix entries. At equality the full first derivatives of (5) vanish by the smooth minimizing choice of §3. Hence $`\Lambda`$ has first derivative zero. The Hessian of (5) at equality is positive definite exactly when $`-D_v^2\Lambda(w_I)`$ is positive definite, by completing the square in the matrix variables. Indeed (5) is $`\nu\ell`$ times one minus the exponential of the expression being maximized, with $`\ell=1`$ at equality. These arguments prove that the two stated properties are precisely (2).

## 5. Uniformity and stability of the test

Suppose [F14](F14-PressureError.md) (2) holds. Pass to the limits constructed in §3. The limiting discrepancy vanishes only at the full equality data. Its Hessian is positive definite there. For each strictly ordered reference the target weight constraints are strict at equality, because $`F,H-F`$ are strictly convex under a coordinate transposition, as in Note [F15](F15-TrialInverse.md) §1. Thus the comparison with the discrepancy gives the unrestricted Hessian inequality at equality along the approximating sequence. The two-derivative convergence in §4 gives the full Hessian assertion at the limit, including tied active weights. This proves the necessity of (2).

Conversely, assuming (2), a failure of a uniform positive margin would give a sequence of strict reference orders and allowed target data with $`\mathcal D>0`$ and $`\limsup\mathcal G/\mathcal D\le0`$. Pass to a limiting reference point. At vertices use [F14](F14-PressureError.md) F2. Away from the vertices unbounded ratios are excluded by (3) and $`\mathcal D=O(1+\sum r_i)`$. With bounded ratios, take limits of the targets. The limiting data satisfy (1) on active labels, including ties, so §4 forces equality in the limit. The strict unrestricted Hessian there and two-derivative convergence give a uniform positive multiple of $`\mathcal D`$ near equality by Taylor's formula at the moving equality data. This contradiction proves F1.

For F3 argue by contradiction with $`d\to0`$ and such a sequence using the changed jets. In a physical chart at a largest coordinate $`j`$ use $`X_i\in(0,1]`$ for the other coordinates, $`R=|X|`$. To distinguish the two sets of data write a subscript on the weights. Then
$$
 \frac{w_{p,i}}{w_{q,i}}=1+O(d),\qquad
 \frac{z_{p,i}}{z_{q,i}}=1+O(d),\qquad
 T_p=T_q+O(d),\qquad (c_*)_p/(c_*)_q=1+O(d) .                             \tag{10}
$$
For $`i\ne j`$ use $`w_{p,i}=X_i\partial_i p/p`$, $`|\partial_i u|\le d\partial_i q`$ by integrating $`|\partial_{ii}u|\le d\partial_{ii}q`$ from the mirror, and [F16](F16-TrialContinuation.md) (4). The largest coordinate gives a largest weight by symmetry and convexity, hence that weight stays bounded below. For $`z`$ use $`z_{p,i}/z_{p,j}=X_i^{1/B}(w_{p,i}/w_{p,j})^{a/B}`$, and for $`c_*`$ use [F15](F15-TrialInverse.md) (14). To see the matrix estimate write
$$
        T_p^{-1}=I_3+
           J_p^{-1/2}\operatorname{diag}(X_i/\sqrt{w_{p,i}})
           \frac{D^2p}{p}\operatorname{diag}(X_i/\sqrt{w_{p,i}})J_p^{-1/2}
$$
by [F15](F15-TrialInverse.md) (7). The trial version of the second term is bounded and bounded below by a positive multiple of $`I_3`$ by the reference bounds. The two outside factors change by relative $`O(d)`$ in operator norm after composing with the inverse trial factors, since $`J_p,J_q\ge I_3/4`$. The central Hessian changes by relative $`O(d)`$ in the sense of forms by [F16](F16-TrialContinuation.md) (3). This proves (10).

At nonvertices (10) gives exactly the same limits and local target derivatives as in §§3–4, using the corresponding limiting trial data, even when some weights vanish. In particular $`\chi_i`$ have the same limits. The arguments for bounded and unbounded ratios therefore still apply. At a vertex $`j`$, write $`s=1-w_{p,j}`$ and $`y_i=w_{p,i}/s`$ for $`i\ne j`$. The ratios in (10) apply to the sums $`s,1-z_{p,j}`$ as well. Hence $`T_p`$ differs by $`o(1)`$ from $`T_0`$ of [F14](F14-PressureError.md) §4 with $`n`$ there equal to $`\sqrt y`$. The coefficient $`A_j/\widehat\Phi`$ tends to one and the other coefficients to zero, using (10) in [F14](F14-PressureError.md) (5) and the trial limits of [F14](F14-PressureError.md) §4. Also $`\bar s_j\to0`$ for all admitted targets by (1) in the open simplex. Consequently the comparison differs from [F14](F14-PressureError.md) (14) by $`o(1+\sum_{i\ne j}r_i)`$, with two derivatives of the error tending to zero near equality in $`r_i`$ for $`i\ne j`$ and the matrix variable. Indeed the affine matrix terms use (10) and the $`B_*`$ estimates of [F14](F14-PressureError.md) §4. In the $`j`$ correction the factors $`K(d_j), d_jK'(d_j)`$ are $`O(1+d_j)`$, $`d_j=\sum_{i\ne j}y_i r_i`$, and $`\bar L_j/\bar s_j=(1-\bar s_j)l(\bar n^tY\bar n)`$ as there. This uses exactly the model estimates in [F14](F14-PressureError.md) §§4–5. Its uniform quadratic comparison excludes unbounded ratios and all bounded limits off equality. Near equality, the second derivative bound of that model applies by the same Taylor argument, since the expression is tangent at the changed data as well. This proves F3.

## 6. Inputs and remaining checks

* Note [F14](F14-PressureError.md) §§1–6. Full comparison, cap limit, scalar $`f/C^\delta`$, discrepancy and global transfer at stationarity.
* Note [F12](F12-WeightTest.md) §4. Scalar elimination method. The changed exponents and strict tests are verified here, independently of its earlier shift range.
* Note [F15](F15-TrialInverse.md) §§1–2 and §5. Ordering, physical formulas, trial normalization and leading coefficient.
* Note [F16](F16-TrialContinuation.md) §1. Relative Hessian neighborhood, chart changes and criterion.

The constrained weight comparison is separate from energy coercivity at solutions in F16. No numerical trial, positive uniform margin for the particular cube problem, or absence of distinct global maximizers has been proved here.
