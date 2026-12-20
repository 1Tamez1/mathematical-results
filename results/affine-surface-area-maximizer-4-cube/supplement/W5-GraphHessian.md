# Note W5. Absolute continuity of the graph Hessian and a quadratic bound for variations of slopes

## 1. Statements

Use the entire graph problem of Note [W2](W2-Obstacle.md). Put $`m\ge3,\ \beta=1/(m+2),\ \alpha=1-\beta,\ a=m^2/2,\ P(x)=C|x|^a`$ on $`\mathbb R^m`$ with $`C>0`$. The obstacle $`G`$ is finite convex with $`G(0)=0,\ G\le\theta P+K,\ 0\le\theta<1,\ K\ge0`$. Write $`U=U_G`$ for the unique minimizer above $`G`$ of
$$
  \mathcal E(Z)=c Z(0)+\int \{F(A_0)+DF(A_0):(A_Z-A_0)-F(A_Z)\}\,dx
                           +\int_{x\ne0}DF(A_0):d(D^2Z)_{\rm sing},
$$
where $`F(A)=(\det A)^\beta,\ A_0=D^2P,\ A_Z=(D^2Z)_{\rm ac}`$, and $`c`$ is Note [W2](W2-Obstacle.md) (1). Use the same expression for finite convex graphs without imposing the obstacle. Set
$$
    A=A_U,\quad f=F(A),\quad W=U^*,\quad B=A_W,\quad D=\det B ,
$$
where the star denotes ordinary Legendre transform. Bounds on fixed balls may depend on the ball, $`m,C,\theta,K`$, uniformly over these obstacles.

**W1.** We have
$$
   U\in W^{2,1}_{\rm loc},\qquad \sqrt f\in H^1_{\rm loc},\qquad
                  \int_{|x|\le R} f |A|^2\,dx\le C_R .                    \tag{1}
$$
The two local Sobolev norms have uniform bounds as well. In particular no part of the distributional Hessian of $`U`$ is singular. This strengthens the Monge–Ampère absolute continuity of Note [W2](W2-Obstacle.md).

**W2.** Both $`A`$ and $`B`$ are positive definite a.e. For fixed $`R'>R>0`$, use at differentiability points of $`W`$ in $`|p|\le R`$ the quantity
$$
  r(p)=\min\left(1,\inf_{\substack{|p'|\le R'\\p'\ne p}}
       \frac{W(p')-W(p)-\nabla W(p)\cdot(p'-p)}{|p'-p|^2}\right).
$$
Then
$$
            \int_{|p|\le R} D^\alpha r(p)^{-2}\,dp\le C_{R,R'}.            \tag{2}
$$

**W3.** For a compactly supported $`C^2`$ vector field $`V`$ and scalar $`\phi`$ on slope space, supported in $`|p|\le R`$, put
$$
  \eta=\|V\|_{C^2}+\|\phi\|_{C^2},\qquad
        U_{V,\phi}(x)=\sup_p\{(p+V(p))\cdot x-W(p)+\phi(p)\}.
$$
This graph agrees with $`U`$ outside a bounded set. For all sufficiently small $`\eta`$,
$$
 \begin{split}
 \mathcal E(U_{V,\phi})-\mathcal E(U)
     &\le \mathcal L_U(V,\phi)+C_R\eta^2,\\
 \mathcal L_U(V,\phi)
     &=\int D^\alpha\left[(2\alpha-1)\operatorname{div} V+
        \alpha\operatorname{tr}\left(B^{-1}\left(D^2\phi+
              \sum_j W_j D^2V_j\right)\right)\right]\,dp,                 \tag{3}
 \end{split}
$$
where $`W_j=\partial_j W`$. The bound is one-sided and does not require the varied graph to satisfy the old obstacle.

The methods of Note [RL1](RL1-RollingRadius.md) §§2–4 and Note [AP1](AP1-Projection.md) §4 concern bounded maximizing bodies. Here we reestablish the necessary comparisons for whole-space graphs, with a different localization and with the simultaneous transport of slopes and offsets in (3).

## 2. Interior comparisons from the exterior region

We first detail the uniformity of the bounds needed in the exterior. Note [W2](W2-Obstacle.md) gives $`\mathcal E(U)\le c(K+1)`$ by testing $`P+K+1`$, and subgradients at zero of the obstacles are uniformly bounded. Its (9) after subtracting such a slope gives
$$
           R^{-a}U(Rx)\to P(x)
$$
locally uniformly as $`R\to\infty`$, uniformly here. Indeed the estimate on annular averages gives $`L^1`$ convergence on balls by a geometric sum, then use convexity. Also the obstacles form a locally uniformly precompact family by the upper bound and the lower supporting plane at zero. All limits satisfy the same hypotheses. By Note [W2](W2-Obstacle.md) the minimizers are locally uniformly precompact, with the corresponding minimizing limits.

As in Note [W2](W2-Obstacle.md) §5 the minimizers are smooth with positive Hessian outside a common large ball. In fact at each $`x`$ there the ball of radius $`|x|/4`$ is free and the midpoint gap to each point of its boundary is strict by the uniform convergence just noted. Thus the same application of Sheng–Trudinger–Wang Lemma 2.3 and Proposition 2.1 holds. We also use uniform $`C^4`$ bounds and a positive Hessian lower bound on fixed compact subannuli there. For this, cover by smaller balls with buffered closures still in that exterior. The larger balls have a common positive modulus of convexity in the sense of Trudinger–Wang (4.5). Otherwise for some fixed positive separation, tangent gaps tend to zero on a sequence of pairs in a buffered compact set. Extract locally uniform limits including convergent points and supporting slopes. The limiting minimizing graph would have an affine segment meeting the smooth positive-Hessian exterior, impossible. Trudinger–Wang Theorem 4.2 and (4.8) now give the bounds on the smaller balls, since the free equation has zero right-hand side. Alternatively the lower Hessian bound follows by compactness in $`C^2`$ and positivity in every limit.

Fix any interior box of interest and a large ball $`B_0`$ containing it with a buffer and with boundary far inside the smooth exterior. Take a smooth cutoff $`\chi`$ equal to one on $`B_0`$, zero outside a slightly larger ball, with transition in that exterior. It will always take values in $`[0,1]`$. Fix a coordinate $`i`$, and write a bar for averaging translates by $`s e_i`$ under a centered probability law on $`[-h,h]`$, $`h>0`$ small. Define
$$
 M_h=A_{\bar U},\qquad J_h=F(M_h)-\bar f\ge0,\qquad v=\sqrt f .
$$
Indeed $`M_h\ge\bar A`$ a.e. by averaging positive Hessian measures. The graph $`U+\chi(\bar U-U)`$ is above $`U`$ by convexity and is convex. On the transition it is a $`C^2`$ change of size $`O(h^2)`$, using the centered shifts. The graph area change there is $`O(h^2)`$. By Note [W2](W2-Obstacle.md) §2 compact changes have cost equal to the negative change of graph area. Also $`\int_{B_0}(\bar f-f)=O(h^2)`$ because domain shifts use only the smooth exterior near the boundary and the first-order term averages to zero. This last assertion follows by replacing $`f`$ by a smooth function agreeing near that sphere when taking the difference of the integrals. Therefore
$$
           \int_{B_0}J_h\le C_1 h^2,\qquad
              J_h\ge(1-m\beta)\operatorname{Var}(v_s).                     \tag{4}
$$
For the second assertion use determinant-root concavity and interpolation as in Note [RL1](RL1-RollingRadius.md) (R5), with no scalar weight in the integral here. Explicitly $`F(M_h)\ge(\mathbb E f_s^{1/(m\beta)})^{m\beta}`$, and interpolation of powers $`1/2,1/(m\beta)`$ followed by weighted arithmetic-geometric mean gives
$`(2-m\beta)\bar f\le(1-m\beta)(\mathbb E v_s)^2+F(M_h)`$.
Two opposite shifts give $`\int |v_s-v|^2\le C_2s^2`$ on buffered interior boxes, also up to the sphere by smoothness there. This yields the $`H^1`$ bound in (1). The $`L^2`$ norms are bounded since $`\int f`$ is locally bounded by the local Hessian masses and $`m\beta<1`$. These masses are uniformly bounded by local Lipschitz bounds for the convex functions.

## 3. Vanishing of singular line curvature

Here we adapt the line argument Note [AP1](AP1-Projection.md) (A7)–(A9). Use uniform shifts on $`[-h,h]`$, and set $`q_h=J_h/F(M_h),\ T_h=\bar U-U`$. Positivity $`A>0`$ a.e. is Note [W2](W2-Obstacle.md) §5, so the ratio is defined a.e. On almost every line parallel to $`e_i`$ let $`\sigma`$ be the one-dimensional second derivative measure. The line measures disintegrate the distributional $`ii`$ derivative by Fubini, with a.e. density $`A_{ii}`$ by one-dimensional convexity and second differentiability a.e. For $`I=[x_i-h,x_i+h]`$ and a.e. center,
$$
 \begin{split}
 d_h=(M_h)_{ii}=\sigma(I)/(2h),\qquad
  \|\sigma-d_h\,du\|_{{\rm TV},I}&\le C_3h d_h\sqrt{q_h},\\
                     \sigma^\perp(I)&\le C_3 h d_h q_h .                  \tag{5}
 \end{split}
$$
Here $`du`$ is length along the line. To see the bounds put $`T=M_h^{-1/2}A_s M_h^{-1/2}`$. Then $`\mathbb E T\le I_m`$ and Note [W2](W2-Obstacle.md) (7) gives
$$
        q_h\ge\beta\operatorname{tr}(I_m-\mathbb E T)
             +c_1\mathbb E\min(|T-I_m|^2,|T-I_m|).
$$
In the unit direction $`M_h^{1/2}e_i/\sqrt{d_h}`$ the deficit of the mean entry from one is the singular mass fraction by the uniform convolution on this line. The mean absolute deviation of that entry from one is $`O(\sqrt{q_h})`$. This proves (5).

The one-dimensional second derivative formula gives
$$
     T_h(x)=\int\frac{(h-|x_i-u|)_+^2}{4h}\,d\sigma(u).
$$
In particular for $`|s|\le h`$, both $`T_h(x+s e_i)`$ and $`T_h(x)`$ differ from $`d_{2h}(x) h^2/6`$ by at most $`C_4 h^2 d_{2h}(x)\sqrt{q_{2h}(x)}`$, using (5) at twice the radius.

Choose $`\psi(x)=C_5-|x|^2/2\ge1`$ on a neighborhood of the larger ball of §2. For $`t>0`$ small average over $`u`$ uniform on $`[1,2]`$ and take the graph
$$
           U+\chi\max(0,T_h-ut\psi),\qquad
             H(x)=\Pr\{ut\psi(x)<T_h(x)\}
$$
on the larger ball, with no change outside. This is feasible and convex. On $`B_0`$ it is the maximum of $`U`$ and $`\bar U-ut\psi`$. In the outer collar the new branch is inactive for $`t>C_6h^2`$ by the smooth translation bound. For smaller $`t`$ take the maximum there of $`U`$ and $`U+\chi(T_h-ut\psi)`$, the latter differing in $`C^2`$ by $`O(h^2)`$. These statements hold on neighborhoods of the seams. The collar costs at most $`O(h^2)`$ in area since a.e. the Hessian is that of an active branch, even on ties by equality of the jets at density points. On $`B_0`$ ties have probability zero at each point. Thus
$$
                \int_{B_0} H[F(M_h+t I_m)-\bar f]\le C_7 h^2 .              \tag{6}
$$
Indeed optimality gives this estimate first with $`f`$ in place of $`\bar f`$, by monotonicity of $`F`$ since $`u\ge1`$. For the replacement use
$$
              |H(x+s e_i)-H(x)|\le C_8(\sqrt{q_{2h}(x)}+h)
                       \quad (|s|\le h).
$$
For small $`q_{2h}`$ use the relative bounds after (5), the smooth positive $`\psi`$, and the uniform Lipschitz bound in the log of the ratio $`T_h/\psi`$ for the displayed probability. Otherwise the trivial bound suffices. Extend $`H`$ by zero outside $`B_0`$ for the next integral. Symmetry gives
$$
      \int H(\bar f-f)=\tfrac12\mathbb E_s
                   \int (H(x)-H(x+s e_i))(f(x+s e_i)-f(x))\,dx .
$$
The boundary-crossing terms cost $`O(h^2)`$ by the bounded derivative of $`f`$ there and collar volume $`O(h)`$. For the others factor $`f_s-f=(v_s-v)(v_s+v)`$. We have $`\bar f_h\le2 F(M_{2h})`$, hence $`\int_{B_0}q_{2h}\bar f_h=O(h^2)`$ by (4). The same bound with $`f`$ follows from $`v^2\le2v_s^2+2|v_s-v|^2`$ and averaging. Cauchy–Schwarz and (4) now give $`O(h^2)`$, establishing (6) uniformly in $`t`$.

On a buffered box put $`N=d_{h/2}\le C_9/h`$. At levels $`a_0\le N<2a_0`$ use $`t=c_2 h^2 a_0`$ with small fixed $`c_2>0`$. The formula for $`T_h`$ gives $`T_h\ge c_3 h^2N`$ and thus $`H=1`$ there. Moreover
$$
  F(M_h+tI_m)-\bar f\ge q_h F(M_h+tI_m)
       \ge c_4 q_h t^{(m-1)\beta} d_h^\beta
       \ge c_5 q_h h^{2(m-1)\beta}N^{m\beta},
$$
using $`d_h\ge N/2`$. Equation (6) bounds the integral of $`N q_h`$ on this level by $`C_{10} h^{6\beta}a_0^{2\beta}`$. Summing dyadically up to $`C_9/h`$ gives $`\int N q_h\le C_{11}h^{4\beta}`$. On the middle interval of radius $`h/2`$, the singular line mass divided by $`h`$ is at most $`C_{12}N q_h`$. For $`q_h`$ bounded below this is immediate, and otherwise (5) gives $`N\asymp d_h`$ and the singular bound even on the full interval. Integrate and reverse the line integrals. The singular line mass on every smaller box vanishes in the limit. Thus the $`ii`$ derivative is absolutely continuous for each coordinate, and positivity eliminates the full singular Hessian. This proves the $`W^{2,1}`$ assertion including the uniform norm by the mass bound.

## 4. Weighted Hessian bounds and the dual radius

We detail the application of Note [RL1](RL1-RollingRadius.md) §§2.1,3. Write $`d=A_{ii}`$ and primes for a shift in direction $`i`$. Set
$$
  J_2=F((A+A')/2)-(f+f')/2,\qquad d_L=Ld/(L+d),\qquad g=f d_L .
$$
As in (R6)–(R7) there, (4) gives $`\int J_2=O(|s|^2)`$ for a shift $`s`$ on a buffered box, and
$$
   (v-v')^2+(f+f')\frac{(d-d')^2}{(d+d')^2}\le C_{13}J_2,
 \qquad |g-g'|\le C_{14}\sqrt{J_2}(v d_L+v' d_L').
$$
Indeed on normalizing the midpoint matrix to the identity, the two relative matrices are $`I_m\pm T`$ with $`|T|`$ bounded. The tangent gaps in Note [W2](W2-Obstacle.md) (7) control $`|T|^2`$ there, and the displayed relative diagonal difference is a Rayleigh quotient of $`T`$. The variance bound is (4), and truncation does not increase the relative difference. For the second estimate split the product difference when $`f,f'`$ are within a factor four. Otherwise $`v+v'\le C_{15}\sqrt{J_2}`$.

For a smooth compact cutoff $`0\le\zeta\le1`$ in this box let $`I_L=\int\zeta^2 f d_L^2`$. Then
$$
       \limsup_{s\to0}\int
      \frac{|(\zeta^2g)(x+s e_i)-(\zeta^2g)(x)|}{|s|}\,dx
                        \le C_{16}\sqrt{I_L}.
$$
Use Cauchy–Schwarz with $`\sqrt{J_2}/|s|`$ and translation continuity in $`L^2`$ of $`v d_L`$ at fixed $`L`$. The differentiated cutoff costs at most $`C_{17}\int\zeta f d_L\le C_{18}\sqrt{I_L}`$. Apply Fatou to nonnegative forward difference quotients of $`\partial_i U`$ with multiplier $`\zeta^2g`$. Moving the difference onto that multiplier and using the bounded slopes gives $`I_L\le\int\zeta^2 f d_L d\le C_{19}\sqrt{I_L}`$. Let $`L\to\infty`$, and use positivity of $`A`$ to deduce the last part of (1).

We record the local change of variables used next. At second differentiability points of a finite superlinear convex function $`Z`$ with $`A_Z>0`$, $`p=\nabla Z(x)`$ corresponds to a second differentiability point of $`Z^*`$ with gradient $`x`$ and inverse Hessian. Indeed the supporting plane touches uniquely by the positive quadratic expansion. In the conjugate supremum after changing $`p`$ by $`e`$, the maximizing point changes by $`O(|e|)`$ using the quadratic lower bound and compactness. The inverse expansion follows by maximizing the quadratic and its little-oh error. The converse follows by duality. On these sets Lebesgue measure in slope variables is the pushforward of $`\det A_Z\,dx`$. In fact Monge–Ampère measure has this density by Trudinger–Wang Lemma 2.1, and is absolutely continuous on the set under discussion. For the latter, the gradient there is Lipschitz on countably many pieces covering the set. A uniform local quadratic upper bound at a point gives a linear bound on differences of gradients from it by convexity, testing at scale twice the separation. Group by bounds, radii and compact balls. Thus a null subset has null subgradient image. This gives on corresponding positive-definite sets the change of variables
$$
                     F(A_Z)\,dx\ \longleftrightarrow\
                         (\det A_{Z^*})^\alpha\,dp .                      \tag{7}
$$
This is the whole-space version of the argument of Trudinger–Wang (7.9)–(7.10). For $`Z=U`$ the complement of the positive-definite set on the primal side is null and its subgradient image is null by the **Monge–Ampère** absolute continuity of Note [W2](W2-Obstacle.md). Every slope is attained, so $`B>0`$ a.e.

Fix the two slope balls of W2. The corresponding primal points $`x\in\partial W(p)`$ are uniformly bounded by the growth at infinity. Work on a buffered primal box. Suppose at a regular pair $`p=\nabla U(x)`$, $`x=\nabla W(p)`$, we have
$$
             W(p')-W(p)-x\cdot(p'-p)<\tau |p'-p|^2,\quad |p'|\le R'
$$
with small $`\tau>0`$. The support for $`U`$ of slope $`p'`$ misses its value at $`x`$ by less than $`\tau l^2`$, $`l=|p'-p|>0`$. In some coordinate $`i`$, the slopes differ by at least $`l/\sqrt m`$. Compare on that line at displacement $`2\sqrt m\,\tau l`$ in the appropriate sign. The secant slope differs from the derivative by at least $`l/(2\sqrt m)`$ in absolute value. Thus on the centered interval $`I`$ of that radius the line curvature satisfies
$$
      \sigma(I)=\int_I d\ge l/(2\sqrt m),\qquad
              |I|/\sigma(I)\le C_{20}\tau,\qquad |I|\le C_{21}\tau .
$$
Use here the almost-every-line conclusion of §3. Also $`v`$ has absolutely continuous representatives on almost every such line by its $`H^1`$ bound. All these assertions hold for a.e. $`x`$ simultaneously in the finitely many directions. If $`\mathscr M_i`$ is the line maximal operator on inputs extended by zero from the buffered box, then
$$
   v(x)\le \frac{\int_I v d}{\sigma(I)}+\operatorname{osc}_I v
       \le C_{22}\tau\,[\mathscr M_i(vd)(x)+\mathscr M_i(|\partial_i v|)(x)] .
$$
The sum of the brackets over the coordinates is bounded in $`L^2`$ by (1), the one-dimensional Hardy–Littlewood maximal theorem and Fubini. Let $`\tau`$ decrease to the infimum in the definition of $`r`$ where that infimum is small. This gives an $`L^2(dx)`$ bound for $`v/r(\nabla U)`$, with $`r=0`$ excluded a.e. by $`v>0`$ a.e. Where $`r`$ is bounded below use (1) directly. By (7) this proves (2).

## 5. Changing the planes

For $`\eta`$ small the map $`\Psi(p)=p+V(p)`$ is a $`C^2`$ diffeomorphism equal to the identity off the fixed ball, since $`\|DV\|_\infty<1`$. Put
$$
             W'( \Psi(p))=W(p)-\phi(p),\qquad \widehat W=(W')^{**},
$$
so $`U_{V,\phi}=(W')^*`$ and its conjugate is $`\widehat W`$. All these functions are finite with uniform superlinear growth. Indeed the primal growth in §2 bounds $`U`$ above and below by positive multiples of $`|x|^a`$ up to constants, giving analogous power bounds for $`W`$ with exponent $`a/(a-1)`$. The changed planes, with bounded slopes and bounded offsets, are inactive for all large $`|x|`$, as were the old planes in that slope ball. Thus the primal graphs agree outside a common bounded set. Their conjugates also agree outside a common bounded set by the same reasoning. Fix a ball $`B_{R_1}`$ strictly containing the slope region of change for both $`W',\widehat W`$, with a buffer and with $`R_1>R`$. By Note [W2](W2-Obstacle.md) §2 and (7),
$$
  \mathcal E(U_{V,\phi})-\mathcal E(U)
            =\int_{B_{R_1}}\left[D^\alpha-(\det A_{\widehat W})^\alpha\right]dp.
                                                                            \tag{8}
$$
To justify the cancellation, (7) holds on positive-definite sets, and elsewhere each side has integrand zero a.e. Apply it on the primal preimages of this slope ball under the two gradients. They agree up to null sets off the region of primal change, and by enlarging $`R_1`$ if needed they contain a.e. point of a ball containing that region, by uniform boundedness of the local slopes. Hence the difference of these finite integrals is the desired area difference.

Use (2) on $`B_{R_1}`$ with a still larger ball $`B_{R'}`$. At a point $`p`$ of second differentiability of $`W`$, let
$$
     x=\nabla W(p),\quad x'=(D\Psi(p))^{-T}(x-\nabla\phi(p)),\qquad
                  T=D^2\phi+\sum_j x'_j D^2V_j .
$$
Then $`|x'-x|\le C_{23}\eta`$. The tangent plane at $`\Psi(p)`$ to $`W'`$, of slope $`x'`$, is supporting if $`r(p)\ge C_{24}\eta`$ for a sufficiently large constant. In fact for $`|p'|\le R'`$,
$$
   W'(\Psi(p'))-W'(\Psi(p))-x'\cdot(\Psi(p')-\Psi(p))
                 \ge (r(p)-C_{25}\eta)|p'-p|^2
$$
by Taylor's formula for the smooth perturbations. For $`|p'|>R'`$ the left side is positive by uniform superlinear growth and bounded $`x'`$, choosing $`R'`$ large in advance. It follows that $`\widehat W=W'`$ at these transported points. At almost every one of them the Hessians also agree by second differentiability and the density theorem. In the new coordinates the Hessian is
$$
                        (D\Psi)^{-T}(B-T)(D\Psi)^{-1}
$$
by differentiating the composition. Here $`B\ge2r I_m`$ by the definition of $`r`$. Thus by taking $`C_{24}`$ large the relative perturbation of $`B`$ has norm at most $`1/2`$.

Let $`T_0=D^2\phi+\sum_j W_j D^2V_j`$. Including the Jacobian for $`p\mapsto\Psi(p)`$, on this retained set the new area density equals
$$
 \begin{split}
 (\det D\Psi)^{1-2\alpha}(\det(B-T))^\alpha
    =D^\alpha\left[1+(1-2\alpha)\operatorname{div} V
       -\alpha\operatorname{tr}(B^{-1}T_0)+O(\eta^2 r^{-2})\right].
 \end{split}
$$
Here $`|T-T_0|=O(\eta^2)`$. The error has integral $`O(\eta^2)`$ by (2). On the complementary set discard the nonnegative new density in the upper bound for (8). The integral there of $`D^\alpha(1+\eta/r)`$ is $`O(\eta^2)`$ again by (2), since $`r<C_{24}\eta`$. This proves (3). The use of a lower estimate for the new area avoids any need for an upper bound on the deformed determinant at omitted slopes.

## 6. Inputs and limits

* Note [W2](W2-Obstacle.md), W1–3, (7), (9) and §§2,5. We retain the hypotheses of that graph problem.
* Note [RL1](RL1-RollingRadius.md), §§2–4 including (R5)–(R7), line maximal estimate and retained-normal method. Note [AP1](AP1-Projection.md), §4 (A7)–(A9), the truncated inward comparison and dyadic line proof. These inputs are methods, not an application of a bounded-body theorem to an unbounded graph. We have checked the new tests and included the argument in these coordinates.
* [Trudinger and Wang, The affine Plateau problem](https://arxiv.org/pdf/math/0405541v1), Lemma 2.1, Theorem 4.2 with (4.5), (4.8), and the method of Lemma 7.1. The exterior regularity argument in Note [W2](W2-Obstacle.md) uses [Sheng, Trudinger and Wang, Lemma 2.3 and Proposition 2.1](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf), with the exponent qualification in Note [W2](W2-Obstacle.md) §5.

The conclusion $`W^{2,1}_{\rm loc}`$ in (1) is for $`U`$. We do not infer strict convexity, a classical Hessian at contacts, or an analogous Sobolev assertion for its dual $`W`$. The obstacle paper of [Liu and Zhou, Theorem 1.1 and §4](https://arxiv.org/pdf/1204.1788v1), imposes graph dimension two for strict convexity, so we do not use that assertion here.
