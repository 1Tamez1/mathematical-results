# Note C3. Higher integrability and single contacts almost everywhere for pressure

## 1. Statements

Put $`\beta=1/(m+2),\ b=m\beta,\ F(A)=(\det A)^\beta`$ on positive semidefinite $`m\times m`$ matrices. We use two settings.

* Let $`M\subseteq H`$ be stationary for unnormalized generalized affine area in a wall as in Note [C2](C2-PressureAtoms.md), including any global maximizer. Here $`m=d-1\ge2`$, the bodies are compact convex with interior, and $`r_*\mathbb B\subseteq M\subseteq R_*\mathbb B`$ about zero for fixed $`0<r_*<R_*`$. Use the support pressure $`\lambda_M`$ and incident lifts of Note [AF3](AF3-FlowStationarity.md) F7–8. Write $`P`$ for the gauge, $`p`$ its spherical restriction, and $`h_M`$ for support.
* In the entire graph problem of Note [W6](W6-GraphPressure.md) in dimension $`m\ge3`$, let $`U`$ minimize above an obstacle $`G`$ with the model $`P_0(x)=C|x|^{m^2/2}`$. After a common vertical translation assume $`G(0)=0,\ G\le\theta P_0+K,\ 0\le\theta<1`$. Use the slope pressure $`\nu_U`$ and positional pressures of Note [W6](W6-GraphPressure.md).

In the body case take $`A=(\nabla^2_Sp+pI)_{\rm ac}`$ and in the graph case $`A=D^2_{\rm ae}U`$. Write
$$
             f=F(A),\qquad T=f\operatorname{tr}(A^{-1}).
$$
These Hessians are positive definite a.e. Constants in the body setting depend only on $`m,r_*,R_*`$. In the graph setting they may depend on $`m,C,\theta,K`$ and the bounded observation region for local estimates.

**C1.** There is an $`\eta>0`$ with
$$
                 \int \big(\|A\|^{1+\eta}+T^{1+\eta}\big)\le C_1 .          \tag{1}
$$
The integral uses ordinary spherical area for the body, and Lebesgue measure on any fixed ball for the graph. The corresponding primal functions $`p,U`$ therefore belong to $`W^{2,1+\eta}`$ on the sphere and locally in the graph space, respectively. No such Sobolev assertion is needed for the dual functions.

**C2.** Define the closed caps
$$
 \begin{split}
 C_r(\xi)&=\{Y\in M:h_M(\xi)-\xi\cdot Y\le r\},
                       &&\xi\in\mathbb S^m,\\
 C_r(v)&=\{x:U(x)+U^*(v)-v\cdot x\le r\},
                       &&v\in\mathbb R^m ,
 \end{split}
$$
where the star denotes ordinary Legendre transform. For some $`\delta>0`$, uniformly for all sufficiently small $`r>0`$,
$$
 \int\operatorname{diam}(C_r(\xi))^{2+2\delta}\,d\lambda_M(\xi)
      \le C_2 r^\delta,\qquad
 \int\operatorname{diam}(C_r(v))^{2+2\delta}\,d\nu_U(v)
      \le C_2 r^\delta.                                                    \tag{2}
$$
The body assertion allows all walls satisfying the stated conditions, including sequences of polytopes with arbitrarily many facets. For the graph assertion the constants in (2) do not require a separate observation region.

**C3.** Consequently the body support function is differentiable at $`\lambda_M`$-almost every direction, and the graph conjugate is differentiable $`\nu_U`$-almost everywhere. Every incident lift in Note [AF3](AF3-FlowStationarity.md) F8 is the same, carried by the unique support points at almost every pressure direction. The positional pressure at $`U`$ in Note [W6](W6-GraphPressure.md) is unique and equals $`(\nabla U^*)_\#\nu_U`$. These assertions include diffuse pressure. They do not give differentiability at every point of the topological support.

The proof adapts the section selection in [De Philippis, Figalli and Savin, Lemmas 3.1–3.3](https://cvgmt.sns.it/media/doc/paper/1777/W21eps.pdf#page=4) to a problem without their pointwise Monge–Ampère bounds. We use centered sections as in [Jhaveri and Savin, Lemmas 2.8–2.10](https://yash-jhaveri.github.io/degeneratedensities.pdf#page=7) and Note [RD3](RD3-WeightedSections.md) §2, the latter with a variable-height extension. The key additional step for (2) is to center a section a short distance along a chord, so that even an endpoint at a pressure contact is covered.

## 2. Centered sections

In a rotated body chart let $`u(y)=P(e+y)`$, $`y\in e^\perp,\ |e|=1`$. In the graph case let $`u=U`$. In these coordinates write $`A=D^2_{\rm ae}u,\ f=F(A),\ T=f\operatorname{tr}(A^{-1})`$. On any fixed bounded body chart, these two scalar Hessian quantities $`\|A\|,T`$ are comparable with their spherical counterparts, and chart volume is comparable with spherical area. Indeed the Hessian is obtained by restricting the degree-one homogeneous Hessian to $`e^\perp`$, equivalently by pulling back the spherical matrix by orthogonal projection to $`(e+y)^\perp`$ and dividing by $`|e+y|`$. Both the projection and its inverse have bounded norms on bounded charts.

Use centers $`x`$ in a fixed bounded set and heights $`0<h\le h_0\le1`$. For each center and height take a bounded section
$$
 S=\{u<\ell\},\qquad \ell(y)=u(x)+h+a\cdot(y-x),
                  \qquad x=|S|^{-1}\int_S y\,dy.                          \tag{3}
$$
For gauges, existence and the uniform location bounds are Note [RD3](RD3-WeightedSections.md) §2. For the graph the same construction minimizes $`\int(\ell-u)_+`$ in $`a`$, finite by superlinear growth and coercive by integration in a ball near $`x`$. Differentiation gives (3) since the zero set of the gap is the boundary, of measure zero. Graph values and slopes are bounded uniformly on fixed balls by Note [W2](W2-Obstacle.md), and growth is uniformly superlinear by Note [W5](W5-GraphHessian.md) §2. Hence the minimizing slopes are uniformly bounded, as are all the sections. The same slope bound for gauges follows from their linear growth. In both cases each section contains $`B_{c h}(x)`$ by the slope and Lipschitz bounds.

The minimizing slope is unique. Equality at a mixture of two slopes forces their positive-gap sets to agree up to null sets by the equality test for the positive part. The open convex sections then agree, so the two affine functions agree on the entire boundary and hence everywhere. Conversely (3) is the stationarity condition in this convex minimization problem. For fixed $`x`$, sections depend continuously on $`h>0`$ in Hausdorff distance of their closures. Indeed along a convergent sequence of positive heights with positive limit, extract converging slopes. Uniform boundedness, the strict gap at $`x`$ and concavity give convergence of the closed sections to the closure of the limiting positive set, by contracting toward $`x`$. Barycenters pass to the limit and uniqueness identifies the slope.

Use affine coordinates $`y=x+L z`$, with
$$
    B_1\subseteq D=L^{-1}(S-x)\subseteq B_{C_m},\qquad
                 \sup_{\mathbb R^m}(\ell-u)\le C_m h .                      \tag{4}
$$
The normalization in Note [C2](C2-PressureAtoms.md) §2 followed by recentering at the barycenter works, since the barycenter in normalized coordinates has a fixed positive distance from each supporting plane by integrating the distances over the inner ball. The upper height bound follows by concavity on a chord through the center and a point of maximum gap. Denote by $`\rho S`$ a dilation about $`x`$.

We need the following covering rule. Given one section of the indicated type at each desired center, also at varying heights, there is a countable subcollection with disjoint $`\rho S_i`$ and with the $`\tfrac12 S_i`$ covering all the centers, for a fixed sufficiently small $`\rho>0`$. To see this, if $`\rho S_1,\rho S_2`$ meet at $`z`$ and $`h_2\le2h_1`$, then $`|\ell_1-\ell_2|\le C h_1`$ at $`z`$, and $`\ell_1-\ell_2\le C h_1`$ throughout $`S_2`$. For $`\rho\le1/2`$ the point $`z`$ has a fixed surrounding ball in the normalized coordinates of $`S_2`$. The affine difference is therefore bounded in absolute value by $`C' h_1`$ throughout $`S_2`$. This gives $`u-\ell_1\le C'h_1`$ there. Contracting toward the center of $`S_1`$ by convexity puts $`S_2`$ into $`S_1`$ after a fixed contraction. Thus in the normalized coordinates of $`S_1`$ both sections have bounded diameter, and the centers are within $`C''\rho`$ of each other. In particular $`x_2\in\tfrac12 S_1`$ for a fixed small $`\rho`$. Work by decreasing dyadic height bins, at each step keeping a maximal disjoint family of small copies among the available ones. Each bin adds only finitely many by the location and inner ball bounds. Any rejected section meets one of at least half its height in these small copies. This proves the rule.

## 3. Two integrals on each section

Let $`R=\operatorname{diam}S,\ w`$ be the minimum width of $`S`$ between parallel supporting planes, and set
$$
  \zeta=h^b |S|^{-2\beta},\qquad
             K_A=h/w^2,\qquad K_T=\zeta R^2/h .                            \tag{5}
$$
Uniformly on these sections we claim
$$
 \begin{split}
 \int_S f&\le C \zeta |S|,\\
 \int_{\frac12 S}\|A\|&\le C K_A |S|,\qquad
 \int_{\frac12 S}T\le C K_T |S| .
 \end{split}                                                              \tag{6}
$$
Moreover in the small copy $`\rho S`$ there is a measurable set $`E_S`$ of volume at least $`c|S|`$ on which
$$
                      \|A\|\asymp K_A,\qquad T\asymp K_T.                  \tag{7}
$$

In the coordinates of (4) put $`v=(u-\ell)/h,\ B=D^2_{\rm ae}v=L^t A L/h`$. The function $`v`$ has bounded oscillation and vanishes on the boundary of $`D`$. By the boundary layer proof in Note [C2](C2-PressureAtoms.md) §2 (4), $`\int_D F(B)\le C`$. This estimate uses bounded oscillation on the normalized domain, with no restriction on the location of the minimum. The integral of $`\operatorname{tr} B`$ on $`\tfrac12 D`$ is bounded by the interior gradient bound and a cutoff. We show also
$$
                    \int_{\frac12 D}F(B)\operatorname{tr}B^{-1}\le C .      \tag{8}
$$
Choose a quadratic $`\phi`$ with $`D^2\phi=c_m I>0,\ -1/4\le\phi\le-1/8`$ on $`D`$. Use
$`v_t=(1-t)v+t\max(v,\phi)`$
there, $`0<t\le1/2`$. This is an upward convex change with unchanged collar, and $`\phi>v`$ on $`\tfrac12 D`$ since $`v(0)=-1`$.

Undo the normalization. For the graph, Note [W2](W2-Obstacle.md) §2 implies the integral of the change in $`f`$ is nonpositive by compact agreement and upward feasibility. For a body, homogeneous extension gives a gauge as in Note [C2](C2-PressureAtoms.md) §3. Apply (5)–(6) there, i.e. Note [AF3](AF3-FlowStationarity.md) F8 in the chart. The integral of the change in $`f`$ with weight $`u^{-m}`$ is at most $`C t h\int_S f`$, since the change of $`u`$ is between 0 and $`C t h`$ and this makes the incident term nonpositive. Both weights (one in the graph case) are bounded above and below by positive constants on all sections under consideration. Divide by the common scaling factor $`h^b|\det L|^{1-2\beta}`$ and by $`t`$. We obtain a uniform upper bound for the weighted integral of the determinant-power difference quotient on $`D`$. Pointwise this quotient is bounded below by $`-C F(B)`$, since the varied Hessian is at least $`(1-t)B`$ a.e. On $`\tfrac12 D`$ the limit is $`\beta F(B)(c_m\operatorname{tr}B^{-1}-m)`$ by positive definiteness a.e., already in Note [C2](C2-PressureAtoms.md) §§3,5. Fatou proves (8).

By the arithmetic-geometric mean,
$$
          F(B)\operatorname{tr} B^{-1}\ge m F(B)^{-2/m}.
$$
Thus (8) and the trace bound on $`\tfrac12 D`$ leave a fixed positive volume of $`\rho D`$ where $`c I\le B\le C I`$, by discarding a sufficiently small set for each bound. Finally
$$
 A=h L^{-t}B L^{-1},\qquad
       A^{-1}=h^{-1}L B^{-1}L^t,\qquad f\asymp\zeta F(B).
$$
Since $`\|L\|\asymp R,\ \|L^{-1}\|\asymp w^{-1}`$ by (4), this proves (6)–(7).

## 4. Higher integrability

Use $`g=\|A\|`$ or $`g=T`$ and the corresponding $`K_g`$ of (5). For any fixed center $`x`$, $`K_g`$ is continuous in positive height and uniformly bounded at the fixed initial height $`h_0`$. At every point of positive definite Alexandrov expansion, as $`h`$ tends to zero the limiting value of $`K_g`$ is comparable with $`g(x)`$, with dimensional factors. Indeed the centered sections after translation by $`-x`$ and division by $`\sqrt h`$ converge to
$`\{z:z^t A(x)z<2\}`$.
To justify the convergence, the sections first shrink to $`x`$, since any limiting segment from $`x`$ would lie in a supporting plane by (4), contradicting the expansion. Evaluating the expansion at opposite points about $`x`$ in the sections gives diameter $`O_x(\sqrt h)`$ by (4) and the bounded asymmetry. The centered-plane slope minus $`\nabla u(x)`$ is $`O_x(\sqrt h)`$ by testing the global gap bound on the ball of radius $`\sqrt h`$. On rescaling, the limiting quadratic section must have barycenter zero, hence the residual scaled slope is zero. This proves the claimed convergence and the comparison using (5).

For bodies cover the sphere by finitely many bounded chart patches, using the whole bounded extensions that contain all sections centered in those patches. Use $`g_{\rm tot}`$ for the corresponding spherical function. For graphs take a ball containing the desired observation region, large enough that on the larger bounded region of sections outside this ball the smooth exterior estimates of Note [W5](W5-GraphHessian.md) §2 give a uniform bound on both functions. In that case $`g_{\rm tot}=g`$ on the ball. In either case $`\int g_{\rm tot}\le C`$. For the Hessian this is the convex gradient bound on compact patches. For $`T`$ use the proof of Note [C2](C2-PressureAtoms.md) (7) for bodies. Its initial bound uses only the ball bounds since the total affine area is bounded there, for instance by the Hessian mass bound and $`F(A)\le C\|A\|^b`$. In the graph case Note [C2](C2-PressureAtoms.md) §5 gives the bound by the cutoff in the common exterior and Note [W5](W5-GraphHessian.md) §2.

Take $`k`$ sufficiently large. At almost every center with $`g_{\rm tot}>C_0 k`$ choose a section with $`K_g=k`$, by continuity and the comparison at zero height, taking $`C_0`$ large enough for all charts. Apply §2 to these sections in each chart. By (6), the selected half sections have $`g`$-integral at most $`C k |S_i|`$. By (7), their disjoint small copies contain subsets of volume at least $`c|S_i|`$ where $`c_1 k\le g_{\rm tot}\le C_1 k`$, transferring between bounded charts as needed. In the graph case these subsets lie in the large ball for large $`k`$ by the exterior bound. Summing and taking $`C_0>C_1`$ yields
$$
             \int_{\{g_{\rm tot}>C_0 k\}}g_{\rm tot}
                \le C\int_{\{c_1 k\le g_{\rm tot}\le C_1 k\}}g_{\rm tot}.
$$
The right integral is bounded by the difference of the tails at $`c_1 k/2`$ and $`C_0 k`$. Thus multiplication of the threshold by $`2C_0/c_1`$ reduces the tail by a fixed factor strictly below one, starting at a uniform large threshold. Summing geometric layers gives (1) for some $`\eta>0`$. The full distributional primal Hessians have no singular part by Note [AF3](AF3-FlowStationarity.md) F9 and Note [W5](W5-GraphHessian.md) W1. This gives the asserted Sobolev regularity, using the smooth chart changes for the spherical gauge.

## 5. Contacts at the endpoints of almost affine segments

Work first in either fixed chart setting on any prescribed bounded set of points. Let $`\mu`$ be a positional pressure in the graph case. For bodies take an incident lift at the chosen origin, and project its position on the open chart hemisphere to chart coordinates $`x=Y/(e\cdot Y)-e`$, giving the measure $`\mu`$ there. For each centered section of §2,
$$
          \mu\{x:\ell(x)-u(x)\ge h/4\}\le C\zeta |S|/h.                    \tag{9}
$$
Indeed replace $`u`$ by $`\max(u,\ell)`$. The graph cost change equals $`\int_S f`$, and is at least the integral of the change in $`u`$ against $`\mu`$, by Note [W6](W6-GraphPressure.md) (1). For bodies the chart expression (6) in Note [C2](C2-PressureAtoms.md) is bounded below by $`-C\int_S f`$, since the flat change is at most $`C h`$ and vanishes outside $`S`$. In Note [AF3](AF3-FlowStationarity.md) (4) the gauge increment at $`Y=(e+x)/u(x)`$ equals $`(\ell(x)-u(x))_+/u(x)`$, and $`h_M(\xi)\ge r_*`$. There is no negative gauge increment elsewhere. This proves (9) in both cases by (6) above.

Fix a closed ball of observation in chart coordinates. For $`x,y`$ in that ball call the pair eligible at scale $`r`$ when some affine support $`l`$ of $`u`$ at $`x`$ satisfies $`u(y)-l(y)\le r`$. Write $`D_r(x)`$ for the maximum of $`|x-y|`$ over eligible $`y`$. It is upper semicontinuous by compactness, since the slopes are bounded on the observation ball and their graph is closed. For each $`x`$ use any maximizing $`y`$. Place a center at
$$
             z=(1-\tau)x+\tau y,\qquad
                   0<\tau<1/2,\quad C_m\tau\le1/8
$$
using (4). Select the sections of common height $`h=8r`$ at these centers and the covering subfamily in §2. For each such $`z`$ choose a selected section $`S_i`$ with $`z\in\tfrac12 S_i`$, and write $`g_i=\ell_i-u`$. Then
$$
     g_i(z)\ge h/2,\quad
     0\le g_i(z)-(1-\tau)g_i(x)-\tau g_i(y)
                 =(1-\tau)u(x)+\tau u(y)-u(z)\le r .
$$
The last bound follows by the support $`l`$. Since $`g_i\le C_m h`$ globally, this implies $`g_i(x)\ge h/4`$ and $`g_i(y)\ge-C h`$, with a fixed constant also depending on $`\tau`$. Contracting $`y`$ toward the center of $`S_i`$ by a fixed factor puts it in $`S_i`$ by concavity. Thus $`D_r(x)\le C R_i`$, $`R_i=\operatorname{diam}S_i`$. This argument uses no segment continuation beyond $`x`$.

Set $`\delta=(1-b)\eta>0`$, reducing $`\eta`$ if necessary to use a common power in (1) on the larger bounded regions. By (5) and $`|S_i|\le C R_i^m`$,
$$
                     K_{T,i}\ge c (R_i^2/h)^{1-b}.
$$
Hence (9) and the good sets (7) give, summing over the disjoint small copies,
$$
 \begin{split}
 \int D_r^{2+2\delta}\,d\mu
    &\le C\sum_i R_i^{2+2\delta}\zeta_i |S_i|/h\\
    &= C\sum_i R_i^{2\delta} K_{T,i}|S_i|
      \ \le C' h^\delta\sum_i K_{T,i}^{1+\eta}|S_i|\\
    &\le C''h^\delta\int T^{1+\eta}\le C'''r^\delta .                      \tag{10}
 \end{split}
$$
The first integral is on the observation ball and the last on the larger region of sections. No measurable choice of $`y`$ is necessary. Pointwise the power of $`D_r`$ is bounded by the sum of the corresponding constants times $`R_i^{2+2\delta}\mathbf1_{\{g_i\ge h/4\}}`$.

## 6. Pressure on normals and slopes

For the graph all slope pressures are supported on a common bounded ball under the stated assumptions. Indeed use a positional pressure on the coincidence set by Note [W6](W6-GraphPressure.md), the uniform growth and Lipschitz bounds on compact sets by Note [W5](W5-GraphHessian.md) §2, and the common strict gap from the obstacle at infinity. For those slopes all sets $`C_r(v)`$ at $`r\le1`$ are in a fixed ball by superlinear growth. For any positional pressure the slope pushforward is $`\nu_U`$ and $`v=\nabla U(x)`$ at almost every such $`x`$, by Note [W6](W6-GraphPressure.md). The whole cap is then eligible from $`x`$ in this ball. In particular its diameter is at most $`2D_r(x)`$, yielding (2).

For bodies cover the normal sphere by finitely many caps about chart axes $`e`$, small enough that $`e\cdot Y'\ge r_*/2`$ for every $`Y'\in C_r(\xi)`$ if $`\xi`$ is in the indicated cap and $`r`$ is small. This follows by $`|Y'|\le R_*`$ and $`h_M(\xi)\ge r_*`$. For an incident $`Y`$ at $`\xi`$ use $`x=Y/(e\cdot Y)-e`$ and $`y=Y'/(e\cdot Y')-e`$. They lie in a fixed observation ball. The affine support $`l(y)=\xi\cdot(e+y)/h_M(\xi)`$ at $`x`$ satisfies
$$
            0\le u(y)-l(y)
                =\frac{P(Y')-\xi\cdot Y'/h_M(\xi)}{e\cdot Y'}
                \le C r .
$$
Also $`1-Cr\le P(Y')\le1`$. The radial map $`y\mapsto(e+y)/u(y)`$ is uniformly Lipschitz on the observation ball and sends $`y`$ to $`Y'/P(Y')`$. It follows that $`|Y'-Y|\le C(D_{Cr}(x)+r)`$. Integrate against the lift over the indicated normals and use (10) on each chart and the uniform mass bound from Note [AF3](AF3-FlowStationarity.md) F7. This proves the body estimate of (2).

Let $`r`$ decrease to zero. The nonempty zero-height caps must have diameter zero almost everywhere in the respective pressure measures. They are exactly the subgradient sets of the homogeneous support and the graph conjugate. This proves differentiability there and uniqueness of the incidence measure with the prescribed normal marginal. In the graph problem, every positional pressure is carried to the common slope measure by the gradient, and for almost every such pair $`x=\nabla U^*(v)`$ by the singleton assertion. This proves C3.

## 7. Inputs and limits

* Note [C2](C2-PressureAtoms.md), §§2–3,5 for section estimates, convex upward changes, chart coordinates and (7). Its finite-pressure conclusion alone does not address diffuse support.
* Note [RD3](RD3-WeightedSections.md), §2 for the centered gauge section construction and equal-height selection, §3 for the inward comparison method. We have checked the variable-height selection and the estimates with the stationary inequality directly.
* Note [AF3](AF3-FlowStationarity.md), F7–9 including the simultaneous lift and primal Sobolev conclusion at all interior origins.
* Note [W2](W2-Obstacle.md), W1 and §2. Note [W5](W5-GraphHessian.md), W1 and §2 for the primal graph and exterior bounds. Note [W6](W6-GraphPressure.md), W1 and §§2–4.
* The original papers linked in §1 were checked in PDF versions and respectively. Their equation-specific conclusions are not used as inputs.

The estimates do not rule out flat faces at a pressure-null set of directions or prove uniqueness of a maximizing body.
