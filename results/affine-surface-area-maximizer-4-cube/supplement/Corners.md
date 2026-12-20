# Note Corners. Corners, small sections and regularity through dimension five

Let K be any compact convex body with interior in fixed dimension $`d=m+1\ge3`$, and M maximize $`\Omega=\int\kappa^{1/(d+1)}\,dS`$ among its convex subsets. Then

* in $`d=3,4,5`$, $`\partial M`$ is $`C^1`$;
* in any d, in the coordinates below a corner forces the section estimates
$$
           c\,a^{m/2}\ \le\ V(a)\ =\ o(a^{1+4/m})\quad(a\downarrow0).       \tag{C10}
$$

Here a corner means a point with two different supporting hyperplanes, including points on a nonsmooth ridge. The lower bound in (C10) invokes [Sheng, Trudinger and Wang, Lemma 3.2, (3.6)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=8) for the determinant bound on a graph cap with affine boundary values. Their [Theorem 1.1](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=1) already gives the stronger $`C^{1,\alpha}`$ conclusion in d=3. The upper estimate in (C10) and the mass estimate (C14) below use only convexity and maximality, with the shear estimates in [Rigidity](Rigidity.md) and [Hessian](Hessian.md). No Hölder exponent for normals, strict convexity in d=4,5 or $`C^1`$ conclusion in d≥6 is asserted.

## 1. A graph cap containing the entire exceptional face

Assume a corner exists, put the origin in the interior, and write P for the gauge. Among the nonempty intersections of two different support faces with distinct supporting planes, choose F of minimum dimension. Write the two supporting forms as $`\ell_1,\ell_2\le P`$, normalized to take value 1 at their contacts on M. The form $`\ell=(\ell_1+\ell_2)/2`$ exposes exactly F. Every supporting hyperplane at **any** $`p\in F`$ contains all of F. Otherwise its intersection with the support face of $`\ell`$ would give a nonempty proper subface, contrary to minimal dimension.

Choose $`p_0\in F`$, use $`p_0`$ as vertical unit vector, and take horizontal coordinates in $`\ker\ell`$. This nonsingular linear change preserves the maximizing question by affine covariance. In the new coordinates F lies in $`z=1`$, $`p_0=(0,1)`$, and on the upper gauge chart
$$
      \phi(y)=P(y,1)\ge1+c|x|,\qquad \phi(0)=1,\qquad y=(x,z')\in\mathbb R^m,    \tag{C11}
$$
where the horizontal direction x is chosen along the difference of the two forms and $`c>0`$. Define $`S_a=\{\phi<1+a\}`$, $`V(a)=|S_a|`$. They are bounded uniformly for $`0<a<1`$, and shrink to the horizontal copy of F.

At every point of F every outward unit normal has vertical component uniformly positive. Indeed the supporting plane also contains $`p_0`$, so the component equals the positive support value there, bounded below by the interior ball radius in these coordinates. By compactness and closedness of the normal graph the same strict transversality holds on a neighborhood of F. In particular its projection lies in the interior of the projected body. The upper boundary near F is a Lipschitz graph $`z=u(y)`$. For sufficiently small fixed $`s>0`$, the region $`u>1-s`$ has closure in that projection interior by compactness, is convex by concavity, and $`1-u`$ is a convex graph with constant boundary value s there. Reflecting and translating turns this into a lower graph if needed. This is the setting of (3.6) cited above. Its interior bound gives bounded a.e. determinant on the smaller cap $`u\ge1-s/2`$. We need only the upper bound for the a.e. density. In particular the a.e. Gauss curvature is bounded there. Passing back to the radial chart by Rigidity (H1), with the two Lipschitz chart Jacobians bounded on this compact patch, gives
$$
      f=(\det D^2\phi)^{1/(m+2)}\le C\quad\text{a.e. on } S_a
                                             \text{ for small }a.            \tag{C12}
$$
No assumption of a unique contact, of smoothness of the outer wall, or of differentiability at the corner was used to fit the graph hypothesis. The determinant estimate itself is an external analytic input.

## 2. A local lower bound from a quadratic competitor

Set $`\beta=1/(m+2), b=m\beta`$. For any small a choose a matrix T with columns in $`\overline S_a`$ maximizing $`|\det T|`$. It is invertible, $` |\det T|\le m! V(a)`$ by the simplex with vertex 0, and $`|T^{-1}y|_\infty\le1`$ on $`S_a`$ by replacing one column. On $`S_a`$ replace $`\phi`$ by its maximum with
$$
             Q_a(y)=1+a\left(\tfrac14+|T^{-1}y|^2/(8m)\right).
$$
The two functions being compared are convex there, and the new maximum agrees with the old gauge near the edge since $`Q_a\le1+3a/8`$ on the closure. Use the homogeneous extension on the positive cone of this patch and leave the gauge unchanged elsewhere. The result is convex by local convexity on each line away from the origin, the perspective formula inside the cone, and nonnegativity plus homogeneity on lines through zero. It gives a feasible body inside M.

On $`(1/8)S_a`$ the new chart equals $`Q_a`$ since $`\phi(0)=1`$. Its Hessian determinant is at least $`c_m a^m/V(a)^2`$. All weights $`\phi^{-m}`$ on the patch, old and new, are bounded above and below by positive constants. Maximality and the unchanged exterior therefore give
$$
           \int_{S_a} f\ \ge\ c_m a^{m\beta} V(a)^{1-2\beta}.                \tag{C13}
$$
Combined with (C12) this proves $`V(a)\ge c a^{m/2}`$. In particular no full Monge–Ampère measure bound, or estimate of its singular part, is needed.

## 3. Small mass at a fixed slope jump

We prove independently of (C12) that
$$
                               \int_{S_a} f=o(a^2).                          \tag{C14}
$$
Here is a localized strengthening of Hessian (N5) for any fixed $`\tau>0`$. Use that notation for shifts along x, put $`h>0,\ t=\tau h`$, and form W there with $`\gamma|\cdot|\le P/2`$. Then
$$
                   \sum_\pm\int w W J_h=o(h^2),\qquad w=\phi^{-m}.             \tag{C15}
$$
For details, write $`E_h=\{W>0\}`$ in each chart. Since $`D_h\le C h`$ and on this set $`D_h>\tau h(\bar\phi_h-\gamma\psi)\ge\tau h\phi/2`$, the sets stay in a common compact box and $`D_h\ge c_\tau h`$ on them. By (N2) the x-line curvature measure has mass at least $`c'_\tau>0`$ in $`[x-h,x+h]`$ at these centers. Thus on each such line the enlargement of $`E_h`$ in x by $`2h`$ has length $`O_\tau(h)`$, by integrating the mass of intervals of radius $`3h`$ and using bounded total line curvature. On almost every line this enlargement is eventually empty, since the curvature measure is absolutely continuous there by Hessian §4. All sets may equivalently be measured using the open superlevel defining $`E_h`$.

As in Projection §2, the supremum of $`f=U^2`$ taken using line representatives in the buffered box is integrable in the transverse variables, by Rigidity §2. Hence $`\int_{E_h}\bar f_h=o(h)`$ by the length bound and dominated convergence. The first cost in the proof of (N5), with the original factor W retained, is therefore $`o(h^2)`$. For the symmetrized second cost of (N6) the integrand is zero if both $`W,W_s`$ vanish. On the enlargement by h,
$$
               \mathbb E_s\int w|U_s-U|^2\,1_{E_h+[-h,h]e_x}=o(h^2).
$$
Indeed the line difference is bounded in square by $`|s|`$ times the integral of $`|\partial_x U|^2`$ over the joining interval. Integrate and enlarge once more by h. The derivative square is locally integrable and the enlarged sets have volume $`O_\tau(h)`$. The second factor in the Cauchy–Schwarz step (N6) remains $`O(h)`$ by (N4) and (N1). Thus the signed cost is $`o(h^2)`$, proving (C15) since $`F(M_h+t\gamma B)-\bar f_h\ge J_h`$. Retaining the local factor in the first cost is essential.

Now let Z be the transverse projection of $`S_a`$. For $`z'\in Z`$ we have $`\phi(0,z')\le1+C a`$ by (C11) and the uniform Lipschitz bound. The same holds for $`|x|\le a`$ after enlarging C. By (C11) the line curvature measure $`\mu=(\phi(\cdot,z'))''`$ has mass at least c on $`[-L a,L a]`$ for a fixed sufficiently large L. Indeed the secant slopes from 0 to $`\pm L a`$ differ by at least $`2c-2C/L`$. Choose $`h=R a`$ for a large fixed R, in particular $`R>2(L+1)`$. On the strip
$$
                          |x|\le a,\qquad z'\in Z,
$$
the kernel (N2) gives $`D_h\ge c' h`$, so $`W=1`$ for sufficiently small fixed $`\tau`$, as the positive-chart denominators are bounded above on this strip.

On the same strip $`J_h\ge c'' F(M_h)\ge c''\bar f_h`$ a.e. To see the first inequality, the distinguished interval $`[-La,La]`$ contains a fixed positive fraction of the full mass on $`[x-h,x+h]`$ by bounded total slopes. Its fraction of the length is $`L/R`$, which we can make smaller than half that positive fraction. Therefore the relative total variation from the constant measure of the same mass is bounded below. Apply (N3) with its scale parameter $`h/2`$, which uses exactly the larger interval of radius h. All constants here are independent of a. Finally for every $`z'\in Z`$ the slice of $`S_a`$ lies in $`|x|<a/c`$. Taking R also larger than $`1+1/c`$, the integral of $`\bar f_h`$ over the strip is at least $`R^{-1}\int_{S_a}f`$ by Fubini. Now (C15) implies (C14).

## 4. Consequences and boundary of the proof

In (C13) the two powers $`m\beta`$ and $`1-2\beta`$ both equal b. Therefore (C14) gives $`V(a)=o(a^{2/b-1})=o(a^{1+4/m})`$. This contradicts the lower bound in (C10) exactly when $`m\le4`$, including the equal exponents at $`m=4`$. Thus there is a unique supporting hyperplane at every point in the stated dimensions. Continuity of the unit outward normal follows by compactness and closedness of the normal graph. Local boundary graphs are consequently $`C^1`$.

**Reproduction and dependencies.** Check the simultaneous transversality over the minimum-dimensional face before applying [Lemma 3.2](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=8). Then verify (C13) on the shrunk section and the relative variation test in (C14) on its full transverse projection. Replacing the little-o in (C15) by big-O leaves an exponent tie in dimension five. Above five the two section inequalities are compatible, so this test alone cannot give the same conclusion. The affine graph estimate from the literature and the internal analytic steps are distinguished above. None of these claims has been Lean-checked.

Inputs: Note [Rigidity](Rigidity.md), Note [Hessian](Hessian.md), Note [Projection](Projection.md).
