# TRANSFER T59 · Strong convexity and joint Fourier estimates at all finite vertex tilts

26 December 2026. A positive supply of independent switches survives any fixed finite count tilt and any fixed subcritical weight of the missing volume. To handle large parameters we first certify a large annulus around many small regions. On such an annulus the cost of resampling the center is bounded locally, uniformly over distant configurations. This argument also separates the lattice coordinate from a continuous volume fluctuation.

## 1. Statement

Use the solid unit ball in fixed dimension \(d\ge2\) with volume probability \(\mu_B\). Take N iid positions, or a Poisson sample of mean N and this location law. Write V for the vertex count, U for the hull volume fraction, setting both zero on the empty sample. Define
\[
  p=(d+1)/(d-1),\quad m=d-1,\qquad
  T=N^{1/p},\quad S=N/T,\quad D=N(1-U).
\]
Use the limiting one-variable pressure \(\Lambda\) from T51. For real \(t\in\mathbb R,\ b<1\), let
\[
          K_N(t,b)=\log E e^{t V+b D},\qquad
          P_{t,b}=e^{t V+bD-K_N(t,b)}P
\]
in the chosen model. Uniformly on every compact subset of this open parameter domain, as \(N\to\infty\),
\[
 \boxed{\quad T^{-1}K_N(t,b)\longrightarrow
        \Psi(t,b)=(1-b)^{1/p}\Lambda(t-\log(1-b)).\quad}                \tag{1}
\]
On each such compact set there are positive \(c,C\) such that, for all large N, in both models
\[
 \begin{split}
 \nabla^2 K_N(t,b)&\ \succeq c T\,{\rm Id}_2,\\
       |E_{t,b} e^{i\theta V+i sD}|
          &\le e^{-c T(\sin^2(\theta/2)+\min(s^2,1))}+e^{-c T}
                    \qquad(\theta,s\in\mathbb R).                     \tag{2}
 \end{split}
\]
Here the first inequality is in the positive semidefinite order. There is also a geometric event G of probability at least \(1-e^{-cT}\) under these tilts, on which a subprobability transform has integrable tails,
\[
   \left| E_{t,b}\big[{\bf1}_G e^{i\theta V+i sD}\big]\right|
            \le (C/|s|)^{c T},\qquad |s|\ge C,\quad\theta\in\mathbb R. \tag{3}
\]
G can be taken as the event of at least \(c' T\) disjoint active caps with a high switch in the construction of §3. The event using the same centers with fixed slightly smaller boxes and a slightly larger region required empty off the boxes also has this probability bound with the same threshold after decreasing \(c'\). The estimate does not require the full distribution to have an integrable transform. In the Poisson case there can be an atom at \(D=N\).

Consequently \(\Psi\) is strongly convex on compact convex subsets of the domain, and \(\Lambda\) is strongly convex on compact real intervals. Thus \(I=\Lambda^*\) from T51 is continuously differentiable with locally Lipschitz derivative on \((0,\infty)\), though differentiability of \(\Lambda\) everywhere is not needed.

Use CELL G167 (7) for label separation, T51 (1), (10) and the pressure bounds there, and T54 §3 for the geometry of the small switches. The Poisson change of parameter in (1) is an elementary identity. For comparison see [Beermann and Reitzner, Theorem 4.1](https://arxiv.org/pdf/1407.5792#page=6) on marginal transforms. We prove the needed joint version directly.

## 2. Change of intensity and transfer of exponential losses

For j vertices in the Poisson sample, the probability measure on their unordered list, written via a symmetric integral on ordered lists, is
\[
            \frac{N^j}{j!}{\bf1}_{\rm convex}\,
                       \exp(-N(1-U))\, d\mu_B^j .                      \tag{4}
\]
This follows by summing the label separation CELL G167 (7) over the number of remaining positions, all required inside the hull. It holds also on lower-dimensional hulls with the corresponding zero volume and the empty-list convention. Thus with \(u=1-b>0\),
\[
 E_{\rm P} e^{tV+bD}
                   = E_{{\rm P},Nu} e^{(t-\log u)V}
\]
where the right law has Poisson mean \(Nu\). Apply T51 (1) with \(T\) multiplied by \(u^{1/p}\), uniformly by compact convergence there. This proves (1) in the Poisson case.

For both \(V,D\ge0\), on a compact tilt set the Poisson tilted probability of \(V+D>A T\) is at most \(e^{-c A T}\) for A sufficiently large. Use a fixed small positive simultaneous increase of t and b staying below \(b=1\) and the pressure bound. On \(j\le A T,\ D\le A T\) the ratio of the iid vertex measure to (4) is
\[
        \frac{(N)_j}{N^j} U^{N-j}e^{N(1-U)}
                             =\exp(O_A(T^2/N))=\exp(o(T)) ,           \tag{5}
\]
by label separation at fixed N and expansion of the logarithms. This gives the lower bound in (1) for the iid sample. The upper bound follows from conditioning on the total input \(M=N\) in the original Poisson law, costing \(O(\sqrt N)\) by Stirling's formula. Equivalently under the tilted Poisson law
\[
                      P_{t,b}(M=N)=\exp(-o(T))                         \tag{6}
\]
uniformly on the compact set. Thus every tilted exceptional probability \(e^{-\Omega(T)}\) proved for the Poisson model transfers to iid, possibly with smaller exponent. This argument concerns events of the original input, not just the vertex list.

A second useful estimate is that any event of untilted Poisson probability \(\le e^{-A T}\) has tilted probability at most \(e^{-cA T}\) when A is sufficiently large, depending on the compact tilt set. Indeed use Hölder with a fixed factor \(q>1\) so that \(qb<1\) uniformly, and (1) at \((qt,qb)\) and \((t,b)\). We will use this only for events with a controllably large exponential cost.

## 3. Small switches, including their effect on volume

At a chosen pole use coordinates \(y=(x/\sqrt S,1-h/S)\), with \(x\in\mathbb R^m\) and \(2h\ge |x|^2+h^2/S\). The original probability volume element is \(dx\,dh/(Nv_d)\), where \(v_d\) is unit ball volume. Use a cap \(h\le B\) with B sufficiently large and fixed, and the boxes from T54 §3. Specifically put small disjoint product boxes about
\[
     (u_i,1)\quad(0\le i\le m),\qquad (0,4),\qquad
                   (0,1/5),\quad(0,2),
\]
where the \(u_i\) form a regular simplex centered at zero with unit circumradius. Take equal widths in the last two boxes. Activate a cap if it contains one point in each ring box, one in the deep box, one in the union of high and low boxes, and no others. As in T54 §3 the low point is interior to the ring and deep simplex, a high point is strictly exposed, and the switch from low to high adds precisely one vertex, independent of all exterior positions.

We recall the needed stronger geometric detail. A high point H matching or beating the ring in a unit normal n forces \(n_d>0\) and \(v=\sqrt S n'/n_d\) bounded by a fixed constant. This is because the projected ring surrounds \(H_x\) with a fixed margin, while the ring depths are strictly larger than \(H_h\). In these slopes the deep site and every exterior site have \(h-v\cdot x\) strictly above the minimum on the ring by the small boxes and large B. The ring sites themselves remain strictly exposed in either state by slopes \(2u_i\). The ring spans a supporting facet before adding H, since the slope making all ring values equal is bounded and close to zero. This facet is visible from H. No other facet can be visible, since any such normal must have all maximizing old sites on the ring, and the facet must contain at least d affinely independent sites. The old hull is full dimensional by the deep point. Adding H therefore adds exactly the pyramid over that facet. This follows also by extending segments from H until they meet the old hull, which covers the difference by cones over the visible facets up to lower-dimensional faces.

Let A denote the m-dimensional Euclidean volume of the projected ring simplex in x coordinates and \(h_{\rm ring}(x)\) its affine height. The decrement in D is
\[
        L(H)=\frac{A}{d v_d}\big(h_{\rm ring}(H_x)-H_h\big).
\]
It is bounded above and below by positive constants, and so is the modulus of its derivative in \(H_h\). The volume follows from the coordinate Jacobian and the vertical height over the projected simplex. The low point contributes zero increment. These count and volume differences add for simultaneous disjoint active caps by changing one at a time, since each comparison is independent of every exterior position. Their input counts are unchanged.
## 4. Many usable caps under a large tilt

Use the Poisson model first. Introduce a fixed large parameter R. Around each small center use a larger cap \(h\le A_0 R^2\), with \(A_0\) a sufficiently large constant depending only on the geometry and d. The region \(h\le B\) is the small cap, called the core. In the annulus \(B<h\le A_0 R^2\) impose two conditions.

* For each \(u_i\) there is a site in the box \(|x-Ru_i|_\infty\le c_0 R,\ |h-R^2|\le c_0 R^2\).
* The total count in the annulus is at most \(A_1 R^{m+2}\).

Choose \(c_0>0\) sufficiently small. For fixed large R and then sufficiently large N these boxes are in the ball, since \(2h>|x|^2+h^2/S\), and in the annulus. The first condition fails with probability at most \(C e^{-cR^{m+2}}\) by their volumes. The annulus mean is at most \(C_{A_0}R^{m+2}\) since \(|x|\le\sqrt{2h}\). Taking \(A_1\) sufficiently large gives the same failure estimate for the second condition by the Poisson exponential moment.

We verify that the annulus shields the other sites from arbitrary changes in the core. Choose one guarding point from each large box for the geometric argument. The projected guarding simplex surrounds **every** core projection with margin \(cR\) because \(|x|\le\sqrt{2B}\) there. The guarding depths are larger than B and at most \(2R^2\). If a core site matches or beats all guards in a unit normal n, comparison with these guards forces \(n_d>0\) and \(|v|=|\sqrt S n'/n_d|\le C R\). Indeed
\[
           \sqrt S\,n'\cdot(x_i-x_{\rm core})
                              \le n_d(h_i-h_{\rm core})
\]
for every guard. Taking a convex combination at the core projection gives the positive vertical sign, with the zero case excluded by the margin, and maximizing the left gives the asserted slope bound. The minimum guard value of \(h-v\cdot x\) is at most \(C'R^2\). Any point with \(h>A_0 R^2\), even a point of the ambient ball, has \(h-v\cdot x\ge h-CR\sqrt{2h}> C'R^2\) by choosing \(A_0\) large in terms of these constants. They do not depend on \(A_0\).

Compare a configuration having no core sites with one having j arbitrary core sites. Any old vertex outside the larger cap keeps its strictly exposing normal, because a core point matching or beating the old maximum there would contradict the preceding comparison. Adding points cannot create a new vertex among old nonvertices. Thus \(|\Delta V|\le A_1 R^{m+2}+j\). Any point of the new hull outside the old hull is separated strictly from the old hull by some normal. A core point must then beat the guards there, and the same slope estimate places the separated point inside the larger cap. It follows that \(|\Delta D|\le C R^{m+2}\) by the cap mass. These bounds are uniform over all other cores and exterior sites.

Pack \(n_R\ge c T R^{-m}\) disjoint larger caps, also \(n_R\le C T R^{-m}\), by the sphere packing and covering argument in T54 §3. Choose disjointness with room for a fixed slight enlargement of B within each larger cap. The annuli are independent under the original Poisson law. The probability that at least half the annuli fail is at most
\[
         2^{n_R}(C e^{-c R^{m+2}})^{n_R/2}
                                \le e^{-c' R^2 T} .
\]
Fix R large enough for the final estimate of §2 to transfer this to an exponentially small probability on the entire compact tilt set. Only after fixing this R do we let N tend to infinity.

Condition on all the annuli and the region outside the larger caps. For each good annulus the tilted conditional probability of an active core, even given every other core, is bounded below by \(c_R>0\) uniformly. Indeed in the original independent Poisson core law its probability has a fixed positive lower bound from the fixed boxes and cap mass. Relative to the weight for the empty core, the change in \(e^{tV+bD}\) is between \(\exp(\pm C_K(A_2 R^{m+2}+j))\), meaning the lower and upper exponent choices respectively, for compact parameter set K. The active event fixes j, and the expected upper bound over the Poisson core is finite uniformly in N by the bounded mean. This gives the conditional lower bound, also for the event of an active core with a high switch.

For any good annulus the same lower bound holds after conditioning on only a subset of other cores by conditional expectation. Consequently, given the exterior data and at least \(n_R/2\) good annuli, the number of active high cores is less than \(c_R n_R/4\) with probability \(e^{-\Omega_R(n_R)}\). For example reveal them successively and multiply conditional upper bounds \(1-c_R(1-e^{-s})\) on the negative exponential moment of each indicator, then take a sufficiently small fixed \(s>0\). Since R is fixed this is \(e^{-\Omega(T)}\). The argument works with smaller boxes strictly inside the original ones and an increased core height \(B+\Delta\) for any sufficiently small fixed \(\Delta>0\), using the annulus outside that larger core in the repeated proof. The same centers and packing work by taking R and the separation large enough initially. Use the smaller of the two success thresholds. This proves the claimed supply of both kinds of switches. Equation (6) transfers these probabilities to the iid tilted model.

## 5. Conditional covariance and Fourier bounds

For either input model reveal which of the small caps are active and all data except for the choices in the high or low union at each active cap. In particular the ring positions are revealed. Under the original model each such choice is an independent uniform site in the union. This remains the description on conditioning the original Poisson count to equal N because every choice contributes one input site. Under the tilt the choices are still independent after this reveal by the additive increments in §3. Their two-dimensional increments are either \((0,0)\) or \((1,-L(H))\), with weights proportional to 1 and \(e^{t-b L(H)}\) against the original choice law.

Both probabilities are bounded below uniformly. Conditional on the high choice and its horizontal position, the depth has a truncated exponential density on a fixed interval, with parameters in a bounded set. The affine slope of \(L(H)\) is bounded away from zero and infinity. Consequently the increment covariance matrix has a positive uniform lower bound. Indeed for any coefficients a,c the variance of \(a{\bf1}_{\rm high}-c L(H){\bf1}_{\rm high}\) is at least a fixed positive constant times
\[
               c^2+(a-c E[L(H)\mid{\rm high}])^2 ,
\]
which bounds \(a^2+c^2\) from below up to a constant. Its characteristic function is bounded in modulus by
\[
               \exp\{-c_3(\sin^2(\theta/2)+\min(s^2,1))\}.             \tag{7}
\]
To see this take \(-\pi\le\theta\le\pi\) by periodicity. Near \((0,0)\) use the covariance lower bound and uniformly bounded third moments. At large \(|s|\) the high conditional phase has expectation \(O(1/|s|)\) by integration of a bounded exponential density on an interval, uniformly also in horizontal position. On the compact remainder strict inequality from one is uniform by continuity over compact sets of ring choices and parameters. Equality would require a constant phase almost surely, forcing \(s=0\) from the conditional interval and then \(\theta=0\) in the period. The same verification applies to fixed closed boxes chosen sufficiently small, up to their null boundaries.

By §4 the number of active caps exceeds a positive multiple of T except with exponentially small probability. Conditional covariance followed by total covariance gives the first assertion of (2). Multiplying (7) and averaging gives the second. For (3) also reveal all high or low flags and transverse positions in the high boxes. On G at least \(c'T\) independent depth coordinates remain. Their characteristic factors are each bounded by \(C/|s|\), proving (3).

Finally pass the uniform Hessian lower bound on convex compact parameter sets to (1) by subtracting a fixed positive quadratic before taking the convex limit. For each x in a compact subinterval of \((0,\infty)\), T51 (10) restricts all maximizing parameters in the definition of I to a fixed compact interval. Strong convexity there gives a unique maximizer \(t(x)\). If \(x_i\in\partial\Lambda(t_i)\) for these maximizers, the strong subgradient inequalities give \((x_1-x_2)(t_1-t_2)\ge c|t_1-t_2|^2\). Thus \(t(x)\) is Lipschitz there. Comparing the two maximizing affine functions at adjacent x gives \(I'(x)=t(x)\), completing the proof.
