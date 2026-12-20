# Note F1. Finite support measurements controlling Hausdorff distance

## 1. Statements

Let $`\mathcal M`$ be the entire maximizing family for generalized affine surface area among compact convex subsets of the four-dimensional cube $`[-1,1]^4`$. Write $`D=d_H(M,N)`$, $`h_M,h_N`$ for the degree-one supports, $`a=9/2`$, $`\lambda=(9+\sqrt{249})/4`$, and $`\alpha=2\lambda/7\in(1,2)`$. In each statement the constants may depend on the fixed choices of probes or patch, but are uniform over $`M,N\in\mathcal M`$. No uniqueness or effective numerical cutoff is asserted.

**F1.** At every facet normal $`n`$, on a fixed small punctured chart $`p\in n^\perp`$,
$$
     |\partial_p^k(h_M-h_N)(n+p)|\le C_k D\, |p|^{\alpha-k}
                              \qquad(k=0,1,\dots).                         \tag{1}
$$
For $`k`$ this denotes the norm of the derivative of order $`k`$. Globally on $`\mathbb S^3`$, $`\|h_M-h_N\|_{C^{1,\alpha-1}}\le C D`$. This estimate concerns the **difference** of supports. Each individual support has a $`9/7`$ term at a pole.

**F2.** Fix one pole $`n`$ and two different tangential coordinate axes $`e_1,e_2`$. Write
$$
 b_k=n+e^{-k}\frac{e_1+k^{-1}e_2}{|e_1+k^{-1}e_2|}\quad(k\ge1).
$$
For each infinite $`I\subset\mathbb N`$ there is a finite nonempty $`J\subset I`$ and $`c>0`$ such that
$$
           c D \ \le\ \max_{j\in J}|h_M(b_j)-h_N(b_j)|\ \le\ 2D.             \tag{2}
$$
Thus $`\mathcal M`$ in the Hausdorff metric embeds bi-Lipschitzly in a finite-dimensional Euclidean space by finitely many fixed support evaluations in just one coordinate projection.

**F3.** Let $`V`$ be the plane spanned by $`e_1,e_2`$, and $`U`$ any nonempty relatively open subset of $`V\setminus\{0\}`$. There are finitely many points $`w_1,\ldots,w_m\in U`$, constants $`b,c,C>0`$, and $`s_0>0`$ such that for every $`0<s<s_0`$,
$$
      c\,s^b D \ \le\ \max_{1\le i\le m}
               |h_M(n+s w_i)-h_N(n+s w_i)|\ \le\ C\,s^\alpha D .            \tag{3}
$$
In particular the possible leading exponents of disagreement from Note [D1](D1-Difference.md) range over a finite set for this wall. No bound on $`m`$, on the largest exponent, or on $`|J|`$ is given. The assertion in (3) uses a common finite list at **all** sufficiently small scales. It does not assert a lower bound at an arbitrary prescribed point of the plane.

Here and below the case of no distinct pairs is immediate. The proof uses the Note [C1](C1-Contacts.md), W1, T1 and D1 calculations. A compact family with pairwise profile asymptotics need not have uniform asymptotics without further control. We first prove the required uniformity.

## 2. Uniform leading profile

By C1 and compactness with upper semicontinuity of affine area, $`\mathcal M`$ is compact, all members share the facet contacts and signed symmetries, and the graph patches $`u_M`$ and two-sided bounds at each facet can be taken uniform. Write $`x`$ for tangential displacement and $`z`$ for inward height. In the fixed patches $`u_M(x)\asymp |x|^a`$. On compact free patches, Hausdorff convergence of maximizers gives smooth convergence in graph and normal coordinates. Indeed the limit is a maximizer, smooth and positively curved there by W1. A fixed small graph chart with buffered domain works along the sequence by convexity and convergence to the smooth surface. More explicitly, on a cap with inward vertical coordinate the lower endpoints converge uniformly on compact subsets in the interior of the projection by convexity, interior boundedness and graph convergence. A supporting slope in the limit chart is unique, so all nearby slopes also converge there. The cap remains disjoint from the wall. The common-modulus estimate and interior bootstrap of D1 §2 on smaller balls now give smooth convergence, and the Legendre map is smoothly invertible there. Finitely many such neighborhoods cover each compact free portion.

For $`t>0`$ a small physical height, take the notation of T1 §§2–4. In this paragraph $`h=h(t,e)`$ is the support of the height section, $`e\in\mathbb S^2`$, and $`J=-h_{tt}`$, $`R=\nabla_e^2h+hI`$, $`f=\log((J/\det R)^{1/5}/h)`$. Set
$$
 L=\sqrt{h/J},\quad (p_*,d_*,q_*)=L\partial_t(\log h,f,\log t),
 \qquad
 \rho=e^{(9/22)(f+(2/3)\log t)}h^{-3/2}\sqrt{J\det R}.
$$
Define
$$
                 \mathcal F_M(t)=
       \int_{\mathbb S^2}\rho L(p_*-d_*+q_*/3)\,de .
$$
T1 (T6), tested against time cutoffs, gives
$$
        -\mathcal F'_M(t)=\int_{\mathbb S^2}\mathcal E\,\rho\,de\ge0.        \tag{4}
$$
Indeed the right side of the integrated identity there is the integral of the derivative of the squared cutoff times $`\mathcal F_M`$. The functions on a positive strip are smooth, so squared cutoffs suffice. For fixed $`t>0`$, $`\mathcal F_M(t)`$ depends continuously on $`M`$ by free smooth convergence, since the level and the positive curvatures of the level vary smoothly in these charts.

By T1 and D1 §2 the annular rescalings of each separate maximizer converge smoothly to $`u_0(x)=C|x|^a`$, with the same $`C`$. Hence $`\mathcal F_M(t)\to\mathcal F_*`$ independent of $`M`$ at zero. In fact under $`x\mapsto r^{-1/a}x,\ z\mapsto r^{-1}z`$ the section data at height $`t/r`$ preserve $`p_*,d_*,q_*`$, the density $`\rho`$ acquires the factor $`r`$, and $`L`$ the factor $`r^{-1}`$. Thus the flux at height $`t`$ equals that for the rescaled graph at height one with $`r=t`$. Monotonicity and compactness now give **uniform** convergence by Dini's theorem, first at dyadic levels, then at all levels by (4). In particular
$$
       \sup_{M\in\mathcal M}
          \int_{0<z<t} \mathcal E\,dW
       =\sup_{M\in\mathcal M}(\mathcal F_*-\mathcal F_M(t))
                    \longrightarrow0,\qquad dW=\rho\,dt\,de,               \tag{5}
$$
where the integration variable in the height integral on the left is $`z`$.

We spell out the uniformity needed to apply T1 to a changing sequence of bodies. For any $`M_i\in\mathcal M`$, $`r_i\downarrow0`$, the normalized $`v_i(y)=u_{M_i}(r_i y)/r_i^a`$ have the same two-sided bounds on expanding balls by C1. The estimates T1 (T8) apply on each compact annulus with common constants. In particular the inward quadratic replacement there is chosen using only those bounds and sits in the uniform graph patch. By (5) the normalized energy on the annulus goes to zero. Therefore T1 §5 gives homogeneous subsequential limits and determinant-root convergence in measure on compact annuli. T1 §6 uses only the resulting homogeneous superlinear growth, uniform convergence on compact sets, the common local gradient bounds and the free graph equation. This yields the limit $`C'|y|^a`$ with $`C'>0`$, including exclusion of singular determinant mass. The common modulus and interior estimate of D1 §2 apply along this subsequence, giving smooth convergence on annuli. Testing the flux D1 (5) on one such annulus forces $`C'=C`$, since all the $`M_i`$ have the same optimal value. Thus annular convergence in all orders holds uniformly over $`\mathcal M`$.

## 3. Uniform control of normalized differences

Keep $`r=|x|`$, and use $`O_*`$ for bounds preserved by arbitrary fixed orders of $`r\partial_r`$ and angular derivatives. We first obtain
$$
                     u_M-u_0=O_*(r^{a+\gamma})                            \tag{6}
$$
uniformly, for each fixed $`0<\gamma<\lambda-a`$. Repeat the record argument of D1 §4 for a sequence $`M_i`$ violating the uniform bound. Take increasing records within the corresponding single function on a fixed tail for which $`e^{\gamma t}\|Z_i(t)\|_\infty\to\infty`$, $`t=-\log r`$, $`Z_i=r^{-a}(u_{M_i}-u_0)`$, and as there move to a maximum of its remaining unweighted tail. The times must tend to infinity by compactness on bounded strips. The uniform annular convergence just proved gives the same frozen limit, and the flux for each maximizer removes its sole possible radial constant. This is the same contradiction as D1 (10). Interior estimates also give uniform derivative bounds.

For a pair $`M\ne N`$, set $`v=(u_M-u_N)/D`$. It is bounded on every fixed smaller graph patch independently of the pair. Indeed on a buffered domain both lower endpoints have bounded Lipschitz constants. A point on one graph is within distance $`D`$ of the other body, giving the desired bound by those Lipschitz constants for small $`D`$, in both directions. Larger $`D`$ is immediate. On fixed compact free patches the equation D1 (7) for this difference and uniform ellipticity give bounds in every order.

We claim that $`v=O_*(r^{a+1})`$ uniformly. If false in value, maximize $`r^{-(a+1)}|v|`$ over a fixed small punctured patch for each of a sequence of pairs with maxima tending to infinity. Each maximum is attained since (6) holds with $`\gamma>1`$ and $`D>0`$ for that fixed pair. Its radius $`r_i\to0`$ by the fixed-patch bound. Divide $`v(r_i y)`$ by the maximum on $`|x|=r_i`$. The normalized functions have supremum one on $`|y|=1`$ and are bounded by $`|y|^{a+1}`$ on expanding punctured balls. By §2 and interior estimates they have a nonzero subsequential smooth local limit solving the frozen linearized equation off zero. In each harmonic degree, the two-ended bound requires an exponent exactly $`a+1`$, absent by D1 (9). This proves the claim. As in (6) the derivative estimates follow on fixed rescaled annuli.

Finally, uniformly,
$$
                 v(x)=d_{MN}r^\lambda+O_*(r^7),\qquad |d_{MN}|\le C_0.     \tag{7}
$$
To see this apply the finite extraction of D1 §4 with the uniform bounds above. The normalized coefficients in the linear equation for $`v`$ approach the model at rate $`O_*(r)`$ by (6). In the $`r^{-a/2}`$ normalization the initial rate $`a/2+1`$ can be increased to $`\lambda-a/2-1/8`$ with no intervening allowed spectrum, then to $`7-a/2`$ extracting the one indicated mode. The cutoff on a fixed strip and the four constant-coefficient inverses in each harmonic degree have uniform bounds as in D1 §4. The coefficients of the finite homogeneous part are also uniformly bounded, for example by evaluating on the fixed cutoff strip after subtracting the uniformly bounded particular solution. This proves (7). In particular the individual radial coefficients in D1 (1) satisfy $`|d_M-d_N|\le C_0 D`$.

Take $`s=r^{a-1}`$ and $`w`$ in a compact annulus in $`n^\perp`$. For $`0\le\tau\le1`$ let $`y_\tau(w)`$ be the maximizing point of $`w\cdot y-r^{-a}u_\tau(r y)`$, with $`u_\tau=(1-\tau)u_N+\tau u_M`$. By (6), the maximizing points are in a fixed punctured annulus for small $`r`$, and converge smoothly in $`w`$ to $`y_0^*(w)=\nabla (C|\cdot|^a)^*(w)`$ uniformly over pairs and $`\tau`$. This follows by the gradient equation and the inverse function theorem on a compact annulus, or by strict convexity, convergence and differentiation of the inverse. The unique original contact and compactness give the full support at each endpoint. Consequently
$$
          \frac{(h_M-h_N)(n+s w)}{D}
                    =-\int_0^1 v(r y_\tau(w))\,d\tau .                     \tag{8}
$$
By (7) the right side is $`O(r^\lambda)`$ in every fixed derivative order in $`w`$. This proves (1) since $`r^\lambda=s^\alpha`$. Near each pole the gradient is zero for the support difference, so the first two derivative estimates imply the Hölder bound. For points separated by at least half the larger radius use their gradient bounds, and for closer points integrate the second derivative along the segment. Away from the poles the needed bounds follow by the same Legendre argument on compact free patches, using the fixed-patch estimates for normalized graph differences. For pairs whose limiting bodies are distinct one can instead divide their separate smooth bounds by a distance bounded below. This proves F1.

## 4. Limits of normalized differences and finite probes

Let $`\mathscr S`$ be the closure in $`C(\mathbb S^3)`$ of the normalized supports
$$
                            f_{MN}=\frac{h_M-h_N}{D},\qquad M\ne N.
$$
We use the same symbols for their degree-one extensions. This is a compact set of functions of sup norm one by (1), the free estimates and the Hausdorff formula for supports. All are invariant under signed permutations. The convergence of a subsequence giving an element $`f`$ can be taken smooth on compact free patches, with the two underlying bodies converging to maximizers $`M_*,N_*`$.

If $`M_*\ne N_*`$, the limit is itself a normalized difference. Otherwise put $`P=M_*=N_*`$. On any fixed smooth free graph chart for $`P`$, the corresponding normalized graph differences converge, after extraction, smoothly on compact subsets by the same argument as for $`v`$ in §3. They solve (7) of D1 divided by $`D`$ on such patches. The segment Hessians converge smoothly, so the limit solves the exact linearization at the graph of $`P`$. It is analytic by interior analytic elliptic regularity as in W1, since the base graph is analytic and its Hessian is positive. In a normal chart the limiting normalized support is minus this limiting graph difference evaluated at the inverse gradient of the base graph. This is the unscaled analog of (8) and follows by the same interpolation formula. Thus $`f`$ is analytic on $`\mathbb S^3`$ minus the eight poles. It cannot vanish on an open free patch by connectedness and its norm one.

In particular, at the chosen contact, the limit $`v_*`$ of $`v`$ is nonzero on every punctured graph neighborhood, with $`v_*=O_*(r^{a+1})`$ by §3. In the coincident case it solves the linearized equation and has signed-permutation symmetry. The mode extraction and the coupled-system argument of D1 §§4–6 apply to this linearization, as explained there for the zero midpoint error. Thus $`v_*`$ has a first term of the form in D1 statement D2, with a nonzero invariant harmonic. In particular there is no degree two, and the initial power estimate already excludes the neutral mode. Formula (8) in the limit evaluates it at the inverse gradient for $`P`$. This has the leading behavior used in D1 (17) by (6). The harmonic restriction argument of D1 §7 therefore gives $`f(b_k)\ne0`$ for all sufficiently large $`k`$ depending on $`f`$. The noncoincident case follows directly from D1.

The sets $`\{f\in\mathscr S: |f(b_k)|>0\}`$, $`k\in I`$, now form an open cover of $`\mathscr S`$. Take a finite subcover. The maximum over that finite set has strictly positive minimum by compactness, which proves (2). The upper bound follows from $`|b_k|\le2`$. The use of all limit points is important because the family of distinct pairs alone need not be compact.

## 5. Control of the frequency uniformly over pairs

For F3 we give the uniform bounds preventing an arbitrarily high first order of disagreement. Apply D1 §§5–6 to
$$
                          z(t,\theta)=r^{-a/2}v(r\theta),\qquad t=-\log r.
$$
The estimates there apply after division of the solution by $`D`$. In the midpoint error, keep the other two factors **unnormalized**, using (6). The coefficients of every error are bounded by $`C_k e^{-t}`$ in each order uniformly over pairs. The principal coefficients, change of angular coordinates and its inverse satisfy the same uniform bounds on their differences from their limits. In particular the transformed angular maps have uniformly bounded Jacobians above and away from zero. The choice of the initial time $`T`$ in the coupled formulation and all constants in D1 (15)–(16) can therefore be made common.

Use its transformed $`z`$, pair $`Y=((21d_{\mathbb S^2}z/2,21z/4),L z)`$, operator $`\mathcal C(t)`$, and $`H,J,K,I,N`$ as in D1 §6. The proof of the inequalities there needs only that $`Y`$ and its first derivatives decay at an integrable exponential rate. This follows here uniformly from §3, giving
$$
    H=\|Y\|^2,\quad J=-\langle Y,Y'\rangle,\quad
    I=\int_t^\infty (\|Y'\|^2+\langle\mathcal C Y,Y\rangle),\qquad
    J\ge I/2,\qquad
    N=J/H\ge0,\quad N'\le C_1 e^{-t}(1+N) .                               \tag{9}
$$
Indeed $`J=I+O(e^{-t})I`$ and $`|K|\le C e^{-t} I`$ still follow by integrating to infinity. The last inequality of (9) is then the identical negative-square computation. If $`H`$ were zero anywhere on the tail, $`J=0`$ would give $`I=0`$ and agreement on a punctured neighborhood, impossible by D1. Thus $`N`$ is defined throughout.

Moreover $`H(T)`$ is bounded away from zero over all pairs. Otherwise along a sequence $`J(T)\to0`$ by boundedness of $`Y'(T)`$, so $`I(T)\to0`$. By coercivity this forces $`z\to0`$ in $`L^2`$ on the fixed strip $`[T,T+1]`$, also in the original coordinates by the angular Jacobian bounds. A subsequential normalized graph limit as in §4 would vanish on this strip, impossible by nonvanishing on open patches. This proves the lower bound. Now $`N(T)`$ is bounded, so integrating (9) gives a uniform $`B>0`$ such that
$$
     0\le N(t)\le B,\qquad
     e^{-2B(t-t')}H(t')\le H(t)\le H(t')
                              \quad(t\ge t'\ge T),                        \tag{10}
$$
by $`H'/H=-2N`$.

## 6. Fixed sites at varying scales

Take any sequence of distinct pairs and times $`t_i\to\infty`$, putting $`r_i=e^{-t_i}`$. Use $`z_i`$ in the **original** cylinder variables with the $`H_i`$ of (10) in transformed coordinates. The functions
$$
                      Z_i(\tau,\theta)=
                     \frac{z_i(t_i+\tau,\theta)}{\sqrt{H_i(t_i)}}
$$
are bounded in $`L^2(\mathbb S^2)`$ by $`C e^{B\max(0,-\tau)}`$ while defined on the tail, by (10), the component $`21z_i/4`$ and the uniform coordinate bounds. They solve the linear equations D1 (7) in cylinder form with smooth coefficients converging to the frozen ones. Interior elliptic estimates on fixed strips give a subsequential smooth local limit $`Z`$ solving D1 (9) in the sense $`P_0 Z=0`$, with the same sphere norm bound for all $`\tau\in\mathbb R`$. The limit cannot be zero, since convergence to zero in two derivatives at $`\tau=0`$ would imply $`Y_i(t_i)/\sqrt{H_i(t_i)}\to0`$ by the uniform coordinate and coefficient bounds, contradicting its norm one.

As in D1 §3, on each angular harmonic degree only rates $`0<\rho\le B`$ in $`e^{-\rho\tau}`$ survive. Indeed the limit is bounded as $`\tau\to+\infty`$, grows at most as $`e^{-B\tau}`$ at $`-\infty`$, and all rates are nonzero. Since the rates in D1 (9) diverge in absolute value with $`l`$, the sum is finite. In the allowed degrees $`l=0,4,6,\ldots`$, every positive rate has just one angular degree, including the possible radial rate $`a/2`$. In the function
$$
                   G(y)=|y|^{a/2} Z(-\log|y|,y/|y|)
$$
we thus have a nonzero finite sum of distinct real powers of $`|y|`$ with nonzero invariant harmonics as coefficients. It cannot vanish on an open piece of $`V\setminus\{0\}`$. In fact radial variation first separates the distinct powers by the independence of exponentials on an interval, and then each harmonic vanishing on an arc vanishes on the whole coordinate circle. Reflection in $`V`$ and harmonicity force it to be zero by the polynomial argument of D1 §7.

By (8), with $`s_i=r_i^{a-1}`$, this gives locally uniform convergence on $`V\setminus\{0\}`$,
$$
 \frac{(h_{M_i}-h_{N_i})(n+s_i w)}
        {D_i r_i^{a/2}\sqrt{H_i(t_i)}}
                        \longrightarrow -G(y_0^*(w)).                      \tag{11}
$$
Indeed $`v_i(r_i y)/(r_i^{a/2}\sqrt{H_i(t_i)})\to G(y)`$ smoothly on compact annuli. The inverse gradients in (8) converge uniformly to the model inverse there. The latter is a radial diffeomorphism of $`V\setminus\{0\}`$, so the limit cannot vanish on $`U`$.

Fix a countable dense sequence in $`U`$. There must be a finite initial list, positive $`c_3`$ and sufficiently small scale such that the maximum of the absolute left side in (11) on that list is at least $`c_3`$ for every distinct pair and every smaller scale. If this failed, for each $`i`$ choose a pair and $`s_i\downarrow0`$ where the first $`i`$ sites have maximum below $`1/i`$. Then (11) along a subsequence would vanish on the dense sequence and hence all of $`U`$, a contradiction. By (10), $`\sqrt{H_i(t_i)}\ge c_4 r_i^B`$, with an analogous bound at every scale. This proves the lower bound of (3) with $`b=(a/2+B)/(a-1)`$, and its upper bound follows from (1). For each fixed pair, D1 (17) implies that its first exponent in the primal variables cannot exceed $`(a-1)b`$, since a larger exponent would make all the finitely many probes $`o(s^b)`$. This proves the finite-set assertion.

## 7. Dependencies and limits

The following sources are used within their scope for all global 4D cube maximizers.

* Note [C1](C1-Contacts.md), for common graph neighborhoods, compactness and uniform two-sided estimates.
* Note [W1](W1-Separation.md), for free analytic regularity and positive curvature, using its C11 clarification concerning distinct planes with possibly coincident faces. The analytic regularity invoked for the linearization uses the same [Morrey §6.7 Theorem 6.7.6](https://www.math.sci.hokudai.ac.jp/~jimbo/morrey.pdf#page=141), scan.
* Note [T1](T1-Tangent.md), especially (T6), (T8) and §§5–6, with the adaptation from the OpenAI affine Bernstein preprint §§4.1–4.3 credited there.
* Note [D1](D1-Difference.md), §§2–7 including the annular estimates, frozen polynomial, extraction, midpoint equation, coupled energy, and harmonic restriction. Its [Trudinger–Wang, The affine Plateau problem, Theorem 4.2](https://arxiv.org/pdf/math/0405541#page=17) input, is used with the same common modulus on buffered balls.

Checks include monotonicity of the flux at fixed physical height, bounds for the secants even when $`D\to0`$, and conversion of a cylinder rate to a support power using $`s=r^{a-1}`$. Removing the compactification by normalized differences from the finite-cover argument would leave a gap for nearby pairs. Allowing an arbitrary normal in place of a finite list also lacks the harmonic restriction argument.
