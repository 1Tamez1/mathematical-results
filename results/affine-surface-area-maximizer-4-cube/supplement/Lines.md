# Note Lines. Relative compactness in all dimensions by directional curvature

The conclusions (O2), (O12) of [Origins](Origins.md) and the necessary condition (Y8) of [FourWall](FourWall.md) hold in **every fixed $`d=m+1\ge3`$**. In particular, if distinct same-wall maximizing pairs approach a common unit ball, a subsequence of their normalized gauge differences has a nonzero mean-zero $`H^2`$ limit. The limit must pass every affine and translation test in (Y8). This improves the dimension restriction in the compactness argument, leaving the independent cubic obstruction to that test in $`d\ge5`$.

## 1. Substitution for the frequency estimate in Origins §5

Keep (O1)–(O11), all of which up to and including the formula in (O11) used only $`p>1,\ p<1+4/(m+2)`$ for the Hessian bound. Here p as an integrability exponent is separate from the spherical gauge. In a buffered chart use $`U=U_+`$, $`a=\phi_+-\phi_-`$, $`t^2=\int\bar f D^2`$ in the original sphere normalization, and $`A_+=D^2\phi_+`$. For a horizontal unit vector e let
$$
             \omega_e(y)=1+e^\top A_+(y)e .
$$
The **first** estimate of (O7), prior to using Hölder, implies
$$
                 \int \frac{|U\,\partial_e a|^2}{\omega_e}\le C t^2.         \tag{I1}
$$
Indeed for $`r=\phi_-/\phi_+`$, the derivative of a is $`(1-r)\partial_e\phi_+-\phi_+\partial_e r`$. The first term uses $`\int U^2a^2\le C t^2`$. For the second use $`|\partial_e r|^2\le(e^\top A_+e)|\nabla r|^2_{A_+^{-1}}`$. Under chart changes the inverse-Hessian gradient pairing for this degree-zero ratio changes by a smooth positive factor bounded above and below on the buffered chart, by the congruence in (O1).

With $`z=y+\tau a(y)e`$, the pointwise Jacobian estimate immediately after (O9) gives
$$
     |U(z)-U(y)|\le C U(y)|\partial_e a(y)|+R_e(y,\tau),
                 \qquad \|R_e\|_{L^2(dy\,d\tau)}\le Ct.                    \tag{I2}
$$
Explicitly, bound the difference by a constant times $`|U(y)-\sqrt{J_{+-}}U(z)|+U(y)|J_{+-}-1|`$, and take the terms with the first absolute value and $`U(y)|J_{+-}-J_{-+}|`$ into $`R_e`$. The near-identity change of variables is bi-Lipschitz in the two orders even for negative values of a. Use the same convention as (O9) at its zeros. Put
$$
   v_e(y)=\frac{a(y)}t\int U(y+\tau a(y)e)\rho(\tau)\,d\tau,\qquad
   v(y)=a(y)U(y)/t .
$$
Then $`\|v_e-v\|_2=o(1)`$ by the second estimate of (O10), valid in every dimension by $`\|a\|_\infty+\|\nabla a\|_\infty\to0`$. Subtract $`U(y)`$ in the exact derivative formula (O11) and bound the difference by (I2). The scalar term and the term with $`\partial_e a`$ have exactly the weight in (I1). Cauchy–Schwarz in $`\tau`$ bounds the remaining term. Hence
$$
                 \int |\partial_e v_e|^2/\omega_e \le C .                   \tag{I3}
$$

On almost every line in direction e the integral of $`\omega_e`$ over the buffered interval is bounded by the interval length plus twice the uniform Lipschitz bound on $`\phi_+`$. This follows by one-dimensional convexity. The function $`v_e`$ is absolutely continuous on a.e. such line locally, by the weak directional derivative formula and (I3). For any sufficiently short signed h, Cauchy–Schwarz along the segment from y to $`y+he`$, followed by integration in y, yields
$$
 \begin{split}
 \int_D |v_e(y+he)-v_e(y)|^2\,dy
 &\le C\int_D\int_{[0,h]}|\partial_e v_e(y+se)|^2/\omega_e(y+se)\,|ds|\,dy\\
 &\le C |h| .                                                               \tag{I4}
 \end{split}
$$
Use the smaller box D and the larger buffered box in these two lines. Either orientation gives the same estimate. Replacing $`v_e`$ by v costs $`o(1)`$ in $`L^2`$ uniformly in h. Telescope arbitrary small translations along the coordinate directions inside the buffer. This gives
$$
             \limsup_n\sup_{|z|\le h}\|v_n(\cdot+z)-v_n\|_{L^2(D)}
                         \le C\sqrt h .
$$
Here n indexes the sequence of pairs. Local strong compactness follows, for instance by comparison with the means on a finite grid of cubes and then sending the mesh to zero. This argument uses a different approximation for each direction without differentiating any of them in a transverse direction.

The remaining steps of Origins §§5–6 apply as written, using $`l=2p/(1+p)>1`$. In particular the matrix restrictions are on whole lines for integration by parts. The conclusion is strong square-root weighted $`L^2`$ compactness, with $`\int u^2=1`$, not merely weak compactness with a possibly vanishing limit.

## 2. Integrability check for the transformed comparison

Take
$$
       p=1+\frac{3}{m+2},\qquad p_0=1+\frac{2}{m+2},
            \qquad l=\frac{2p}{1+p}.
$$
(O5) gives uniform $`L^p`$ integrability and strong $`L^{p_0}`$ convergence of the Hessians to I via (O3). The square roots of the densities have uniformly bounded $`L^{2(m+2)}`$ norm and converge strongly in every smaller positive exponent at least one. In place of the two dimension-specific dual pairs used at (Y5), note
$$
        \frac{p_0}{p_0-1}=\frac{m+4}{2}<m+2,\qquad
        \frac{l}{l-1}=\frac{2(m+5)}3<2(m+2).
$$
Thus all gradient pairings in (Y5) hold. (Y3) uses $`W^{1,p}`$ for the composed gradients and (Y4) uses the uniform $`H^1`$ bounds from (O4). No other dimension-dependent embedding enters (Y6)–(Y8). Consequently the limit obeys the necessary condition (Y8) in every fixed dimension under the same hypotheses.

## 3. What is left

By (Y9), a hypothetical nonuniqueness sequence near a ball in $`d\ge5`$ must retain a positive fraction of its normalized difference in the finite span of degrees $`j\ge3`$ with $`q(j(j+m-1))\le0`$. Indeed the positive coefficients are bounded below by a positive constant, and the negative coefficients are bounded in magnitude. The zero modes of that polynomial, if present, must be included in this span. In dimension five $`q(18)=-20/9,\ q(28)>0`$, so only degree three obstructs the argument. If every allowed difference is even, it is excluded. In particular this proves uniqueness for all sufficiently near-ball walls in $`\mathbb R^5`$ invariant under all five coordinate sign changes, by [Projection](Projection.md). The reflection property is needed for each maximizer separately. Central symmetry of a wall by itself has not been used to infer it. The conclusion transfers under a common invertible affine map.

For reproduction check first (O7) before Hölder, then the Jacobian difference term in (O9), then the uniform line bound at (I4). Bounding the mass of $`\omega_e`$ only on the entire box would not justify (I4). The sign test in dimension five uses the exact polynomial (Y9). These are analytic implications, without a machine-verification claim.

Inputs: Note [Origins](Origins.md), Note [FourWall](FourWall.md), Note [Projection](Projection.md).
