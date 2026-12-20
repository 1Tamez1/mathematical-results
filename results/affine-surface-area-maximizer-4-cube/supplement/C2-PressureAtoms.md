# Note C2. Pressure atoms expose points and affine area maximizers in polytopes are strictly convex

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(m+2),\ b=m\beta`$ and $`F(A)=(\det A)^\beta`$ on positive semidefinite $`m\times m`$ matrices. We use generalized affine area $`\Omega`$, with a.e. generalized curvature and zero on thin compact convex sets. All bodies and walls are compact convex with interior. Say $`M\subseteq H`$ is stationary in $`H`$ if
$$
    \limsup_{V\to M,\ V\subseteq H,\ V\ne M}
                  \frac{\Omega(V)-\Omega(M)}{d_H(V,M)}\le0 ,
$$
where $`d_H`$ is Hausdorff distance. This includes every global maximizer. Use the nonnegative support pressure $`\lambda_M`$ and its incidence inequality from Note [AF3](AF3-FlowStationarity.md) F7–8. Write $`h_M`$ for support and $`P`$ for the gauge of $`M`$ at an interior origin.

**C1.** At every atom $`n`$ of $`\lambda_M`$ the exposed face $`F_M(n)`$ is a singleton. Its point is regular for both $`M`$ and $`H`$, i.e. has a unique outer unit normal there. No symmetry of $`H`$ is required.

**C2.** If the pressure is finitely supported, $`M`$ is strictly convex, with $`C^1`$ boundary. It is smooth with positive principal curvatures off the finitely many atomic contacts. In particular these conclusions hold for every stationary body in **any polytope** with interior, including every maximizing body there. In a polytope every wall contact is in the relative interior of a facet, with at most one contact per facet. The lift in Note [AF3](AF3-FlowStationarity.md) F8 is unique for finite pressure support. There is no claim that every facet is touched, or that every contact has positive mass.

**C3.** For the whole-space minimizing graphs $`U`$ of Note [W6](W6-GraphPressure.md) §1 in $`m\ge3`$, every atom $`p`$ of the slope pressure $`\nu_U`$ has a singleton contact set
$$
                   \{x: U(x)=p\cdot x-U^*(p)\}.                              \tag{1}
$$
Here the star denotes ordinary Legendre transform. For purely atomic slope pressure the compactly supported positional pressure of Note [W6](W6-GraphPressure.md) is unique. In particular finite lists of distinct positions of positive mass with zero weighted sum in that inverse problem have **distinct** supporting slopes.

The argument controlling the diameter of a section uses the integrable matrix $`F(A)A^{-1}`$, with $`A`$ the ordinary a.e. Hessian, in addition to the affine area of the section. It does not impose a bound on the eccentricity of small sections at an atom.

## 2. A section estimate

Let $`u`$ be finite convex in a neighborhood of a bounded section
$$
        S_h=\{u<\ell+h\},\qquad h>0 ,
$$
with its closure in that neighborhood, where $`\ell`$ is an affine supporting function touching in $`S_h`$. Assume for this estimate that $`A=D^2_{\rm ae}u>0`$ a.e. Write $`f=F(A)`$, $`I_h=\int_{S_h} f`$. We will have
$$
    \int_{S_h} F(D^2_{\rm ae} v)\le C_0 I_h                                \tag{2}
$$
for the upward convex replacements $`v\ge u`$ used below, equal to $`u`$ in a collar of the boundary, with $`v-u\le h`$. Then
$$
  I_h\asymp (h|S_h|)^b,\qquad
       \frac{\operatorname{diam}(S_h)^2}{h}\,I_h
                 \le C\int_{S_h} f\operatorname{tr}(A^{-1}).               \tag{3}
$$
The constants depend only on $`m,C_0`$. The right integral can be infinite in this abstract estimate.

Choose an affine normalization $`x=x_0+Ly`$ with $`D=L^{-1}(S_h-x_0)`$ between $`B_\eta`$ and $`B_1`$ for a dimensional $`\eta>0`$. For instance map a maximum-volume simplex in the closure to a fixed regular simplex. Every barycentric coordinate in the transformed set is at most one in absolute value, by replacing a vertex. Rescale and center at the simplex centroid. Thus $`|\det L|\asymp |S_h|`$ and $`\|L\|\asymp\operatorname{diam}(S_h)`$. Set
$$
   w(y)=(u-\ell)(x_0+Ly)/h,\quad B=D^2_{\rm ae}w,\quad
          I_h=(h|\det L|)^b\int_D F(B).
$$
Here $`0\le w\le1`$ on the closure and $`w=1`$ on the boundary. As in the normalized section comparison in Note [C1](C1-Contacts.md), replace $`w`$ by
$`\max(w,1/4+|y|^2/8)`$.
This is an allowed change in (2), and the quadratic prevails on a set of fixed positive volume. Indeed contract $`D`$ by $`1/8`$ about any zero of $`w`$. Consequently $`\int_D F(B)\ge c>0`$.

For every measurable $`E\subset D`$,
$$
                       \int_E F(B)\le C |E|^\beta .                        \tag{4}
$$
To see this, the boundary strip of thickness $`r`$ has volume $`O(r)`$ by contraction of $`D`$ toward its inball. At distance $`\ge r`$ all subgradients are bounded by $`1/r`$, so the integral of the a.e. determinant there is at most $`C r^{-m}`$ by the Monge–Ampère measure bound. Hölder gives $`C r^{1-\beta-m\beta}=C r^\beta`$ on each dyadic layer of depth comparable to $`r`$. Summing inside the strip of thickness $`|E|`$ and applying Hölder with the determinant bound on the rest gives (4) for small sets. The whole-domain estimate follows by the same summation from fixed depth. This gives the upper bound in (3).

By (4) a fixed positive portion of the normalized affine area is at a fixed positive distance from $`\partial D`$. On that inner set $`\int\operatorname{tr} B\le C`$. For example test the distributional trace against a cutoff to a slightly larger interior set, using the gradient bound. Thus the set there with $`\|B\|>K`$ has volume at most $`C/K`$, so by (4) it carries arbitrarily little normalized affine area for large $`K`$. On the remaining set, of normalized affine area bounded below, one has
$$
      \operatorname{tr} A^{-1}
           =h^{-1}\operatorname{tr}(L B^{-1} L^t)
                          \ge (hK)^{-1}\|L\|^2 .
$$
This proves the second estimate of (3).

In particular, suppose $`f\operatorname{tr} A^{-1}`$ is locally integrable and $`I_h\ge c_0 h`$ for arbitrarily small $`h`$ with a fixed $`c_0>0`$ and common $`C_0`$. If the sections are nested about the same supporting plane, the contact set is a singleton. Indeed this set is convex and has zero Lebesgue measure, since positive measure would give an open set of affinity against $`A>0`$ a.e. The integral in (3) therefore tends to zero and so does the diameter.

## 3. Application to the gauge of a stationary body

Use an interior origin as zero, a unit direction $`n`$, and the chart $`n+y,\ y\in n^\perp`$. Write $`u(y)=P(n+y)`$. By Note [AF3](AF3-FlowStationarity.md) F8 the lift $`\gamma`$ on incident pairs $`(\xi,Y)`$ has first marginal $`\lambda_M`$, and for any gauge $`Q`$ at zero,
$$
       \mathcal I_M(Q)\le -\int h_M(\xi)(Q(Y)-1)\,d\gamma(\xi,Y).            \tag{5}
$$
On this hemisphere, for $`v(y)=Q(n+y)`$, the part of $`\mathcal I_M(Q)`$ is
$$
          \int\left[u^{-m}\big(F(D^2_{\rm ae}v)-f\big)
                       -m u^{-m-1}(v-u) f\right]\,dy .                     \tag{6}
$$
This is the radial chart formula in Note [RD1](RD1-RadialDeterminant.md) §2 applied to the two terms in Note [AF3](AF3-FlowStationarity.md) (3), with the weight frozen at $`P`$.

We record the needed integrability. Use $`Q=P+\tau|\cdot|`$ for $`\tau>0`$. The right side in (5) is nonpositive. The integrated determinant increments in (6) and on the opposite hemisphere are nonnegative, and after division by $`\tau`$ their sum is bounded by the integrated weight term, namely $`m\int p^{-m-1}f_p\,d\omega`$ in Note [AF3](AF3-FlowStationarity.md) notation, finite by the ball bounds. On every bounded chart patch the Hessian of $`|n+y|`$ is bounded below by a positive multiple of $`I`$. A singular $`A`$ on a set of positive measure would yield an increment at least $`c\tau^{m\beta}`$ there and $`m\beta<1`$. Hence $`A>0`$ a.e. Fatou and the matrix derivative give
$$
                f\operatorname{tr}(A^{-1})\in L^1_{\rm loc}.             \tag{7}
$$

Now use $`\ell=1/h_M(n)`$, a constant. The support equation gives $`u\ge\ell`$ and its equality set is precisely the set of chart points $`y=Y/h_M(n)-n`$ for $`Y\in F_M(n)`$. For $`0<h\le1`$ the sections in §2 stay in a fixed bounded patch by the linear lower growth of the gauge. An upward convex replacement as in (2) defines a gauge $`Q`$ by homogeneous extension, leaving $`P`$ unchanged elsewhere. In fact convexity on the open half-space follows from the convex perspective formula and gluing in the collar, the change vanishes near each nonzero equatorial ray, and positivity and homogeneity give convexity on lines through zero. The same applies to the flat replacement $`v=\max(u,\ell+h)`$ on the chart, without a collar at that level.

For the comparison in (2), $`Q\ge P`$ gives $`\mathcal I_M(Q)\le0`$. The integrand (6) changes only on $`S_h`$, the two weight factors are bounded above and the first bounded below by a positive constant there, and $`v-u\le h`$. This gives (2) with a constant independent of small $`h`$.

For the flat replacement, (6) gives $`\mathcal I_M(Q)\ge-C I_h`$, since the new Hessian vanishes in $`S_h`$ and the rim is null. At every $`Y\in F_M(n)`$ we have $`Q(Y)-1=h_M(n)h`$ by homogeneity. At all other lifted positions $`Q(Y)-1\ge0`$. Thus (5) gives
$$
                    C I_h\ge h_M(n)^2 h\,\lambda_M(\{n\}).                \tag{8}
$$
At an atom this is the linear lower bound required at the end of §2. Hence $`F_M(n)`$ is a singleton. The point is regular for both bodies by Note [AF4](AF4-RegularContacts.md) F10 applied to the lift, since the incident pair has positive mass. This proves C1.

## 4. Finitely many pressure directions

Let the pressure be supported by finitely many distinct atoms $`n_i`$, and denote their points by $`Y_i`$. All incident lifts with that marginal must be $`\sum_i\lambda_M(\{n_i\})\delta_{(n_i,Y_i)}`$ by C1. The $`Y_i`$ are distinct by regularity. At any other boundary point $`X`$ the union $`S(X)`$ of the exposed faces through $`X`$ avoids every $`Y_i`$. Indeed any common support there would have to be the one with normal $`n_i`$, which exposes just $`Y_i`$.

For a global maximizer apply Note [RD1](RD1-RadialDeterminant.md) D3 directly. Its exceptional set of normals without a local $`L^m`$ pressure density is exactly $`\{n_i\}`$, so the corresponding exceptional faces are just the $`Y_i`$. The conclusion at $`X`$ gives local strict convexity and $`C^{1,\eta}`$ regularity.

For stationarity alone the same localization applies as in Note [J1](J1-Stationary.md) §2. We give the hypothesis check because D3 as stated in Note [RD1](RD1-RadialDeterminant.md) is for global maximizers. Its proof from the lift inequality (1) onward only needs that inequality at each interior origin, supplied by Note [AF3](AF3-FlowStationarity.md) F8. On any bounded gauge chart the frozen replacement inequality Note [RD1](RD1-RadialDeterminant.md) (2) follows by testing (5) on an interpolation with the changed graph and using concavity of $`F`$. The weight $`u^{-m}`$ has positive upper and lower bounds and is Lipschitz there. The positive source term is locally in $`L^{m+2}`$ since $`f^{m+2}`$ is the a.e. Hessian determinant with bounded subgradient image on compact patches. The negative part is carried by the preimages of the $`Y_i`$. These are the inputs for the approximation and interior penalty argument of Note [RD1](RD1-RadialDeterminant.md) §3 and the determinant bounds in §§4–5. To localize as in §6 there, choose an interior origin close to a regular singleton exposed point outside $`S(X)`$, and a chart directed opposite its exposing functional. Such a point exists already from (7) and the positive definite a.e. second-order gauge expansion. At a differentiable chart point of positive definite expansion there can be no physical boundary segment issuing from that point, since in the chart the corresponding slope would support on a segment. Choose such a point other than $`X`$. Its supporting functional separates it strictly from the compact $`S(X)`$, giving the required bounded chart for that entire union after moving the origin. On a buffered neighborhood of this union the negative source vanishes. Thus the two determinant estimates for the same approximants on the local dual section and the single-valuedness conclusion of Note [RD1](RD1-RadialDeterminant.md) §6 apply, giving the same regularity at $`X`$. This check does not use a symmetry assumption from Note [J1](J1-Stationary.md).

Every exposed face is consequently a singleton, and the normal is unique everywhere, including at the $`Y_i`$. Continuity of the normal follows from compactness and closedness of the normal graph. This gives strict convexity and $`C^1`$ boundary.

To obtain smoothness off the $`Y_i`$, take the wall
$$
               H_*=\{Z:n_i\cdot Z\le h_M(n_i)\ \text{for all }i\}.
$$
It is bounded. Indeed the matrix identity in Note [AF4](AF4-RegularContacts.md) (2) and positivity of $`\Omega(M)`$ imply that the $`n_i`$ span. They have a positive dependence by Note [AF3](AF3-FlowStationarity.md) F7, so positively span. The stationarity criterion of Note [AF3](AF3-FlowStationarity.md) F7 makes $`M`$ stationary in $`H_*`$. Every point off the $`Y_i`$ is now free. A sufficiently small boundary patch there is a strictly convex physical graph. For a convex graph replacement matching in a collar, mix in a fraction $`t`$ of the change. It gives convex bodies in $`H_*`$ for small positive $`t`$, by the wall slack, opposite endpoint gap and convex gluing. The Hausdorff change is $`O(t)`$. Concavity of $`F`$ gives an area gain at least $`t`$ times the full graph gain. Stationarity therefore gives affine maximality on the free patch. Apply [Sheng, Trudinger and Wang, Proposition 2.1](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=3) for smoothness and positive principal curvatures.

If the original $`H`$ is a polytope, Note [AF4](AF4-RegularContacts.md) F10 makes almost every lifted position regular for the wall. Thus the pressure is carried by the finite set of facet normals, proving applicability. Now $`M`$ is $`C^1`$, so any wall contact, charged or not, has a unique wall normal since every wall support there also supports $`M`$. Strict convexity gives at most one contact per facet. This proves C2.

## 5. Whole-space pressure atoms

Use $`u=U`$ in Note [W6](W6-GraphPressure.md) with the given slope $`p`$ and $`\ell(x)=p\cdot x-U^*(p)`$. The sections in §2 stay in a compact ball for small $`h`$ by superlinear growth. For a finite convex change $`v\ge U`$ agreeing with $`U`$ off a compact set, Note [W2](W2-Obstacle.md) §2 identifies its cost difference with the negative change of graph area, and that difference is nonnegative by the minimizing property. Thus (2) holds with $`C_0=1`$.

For (7), start with a large ball containing the sections and outside which $`U`$ is smooth with positive Hessian, by Note [W2](W2-Obstacle.md) W1. Add $`\tau(1+|x|^2)\chi`$, where $`\chi`$ is a nonnegative smooth cutoff equal to one on the ball and supported on a larger ball. For small positive $`\tau`$ this is a convex upward change, since the transition is compact in the smooth positive-Hessian region. Its area change on the transition is $`O(\tau)`$, so the nonnegative area increment on the inner ball is $`O(\tau)`$. The same positivity and Fatou argument as in §3 gives (7).

Take any positional pressure $`\mu`$ supplied by Note [W6](W6-GraphPressure.md). By that result $`U`$ is differentiable $`\mu`$-almost everywhere and $`(\nabla U)_\#\mu=\nu_U`$. Therefore the mass of (1) is $`\nu_U(\{p\})`$, since a point of differentiability belongs to (1) exactly when its gradient is $`p`$. For $`v=\max(U,\ell+h)`$, the positional pressure test Note [W6](W6-GraphPressure.md) (1) gives
$$
             I_h=\mathcal E(v)-\mathcal E(U)
                     \ge\int(v-U)\,d\mu\ge h\nu_U(\{p\}).                 \tag{9}
$$
As before, §2 gives a singleton contact at each atom. If $`\nu_U`$ is purely atomic, $`\mu`$ is forced to put all its mass at those singletons with the indicated weights. If $`\mu`$ has finite support, its points are differentiability points with slopes of positive mass, so distinct points have distinct slopes. This proves C3.

## 6. Inputs and limits

* Note [AF3](AF3-FlowStationarity.md), F7–8 at each interior origin. Note [AF4](AF4-RegularContacts.md), F10 and (2) for lift regularity and the matrix moment. Regularity of a point in F10 concerns its normal. C1 above separately controls the entire face.
* Note [RD1](RD1-RadialDeterminant.md), §2 for chart coordinates, D3 for global bodies, and proof §§2–6 downstream of (1) for the stationary extension checked in §4. Note [J1](J1-Stationary.md), §2 is the precedent for this extension in symmetric walls.
* Note [C1](C1-Contacts.md), (4)–(5) for the normalized section comparison method. The affine normalization allows eccentric sections even without the symmetry used there.
* Note [W2](W2-Obstacle.md), W1 and §2 for the smooth exterior and compact change formula. Note [W6](W6-GraphPressure.md), W1–2 and §§1–4 for the graph class and its two pressures.
* The original Sheng–Trudinger–Wang PDF used for Proposition 2.1.

With zero atom mass the linear lower bound (8) or (9) is lost. No absence of nontrivial faces at arbitrary diffuse pressure directions is asserted.
