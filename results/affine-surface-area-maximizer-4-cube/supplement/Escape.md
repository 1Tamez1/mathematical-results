# Note Escape. Gaussian convex position, outliers and a fixed-distance rate

The probabilistic arguments below use [Note Local](Local.md) (L2) and the cube upper bound, plus [Note Boundary](Boundary.md) (B1)–(B3) and §4. The optimizer and gap used only in §4 come from Note [Global](Global.md) (G1)–(G2). The implications here are conditional on their stated lemmas. No formal certification of the combined theorem is meant.

## 1. Statement

Let $X_1,\dots,X_n$ be independent standard Gaussian points in $\mathbb R^d$, fixed $d\ge2$, with Lebesgue density $f(x)=(2\pi)^{-d/2}\exp(-|x|^2/2)$. Let $H_n$ be their closed convex hull and $E_n$ the event that the n points are distinct vertices of $H_n$. Write $P_n=\Pr(E_n)$. Let $B$ be the closed unit ball, $S=|\partial B|$, $r_*=\sqrt d$, $a=2/(d-1)$, $p=1+a$, $b=1/p$. Use
$$
 J_f(L)=\int_{\partial L} f^b\kappa_L^{1/(d+1)}\,dS_L,\quad
 J_* = S\left(\frac{d}{2\pi e}\right)^{db/2},
$$
on compact convex bodies, with the a.e. graph convention (B4), assigning zero to lower-dimensional compact convex sets. Then the proposed root theorem is
$$
 \lim_n n^a P_n^{1/n}=C_d=c_d J_*^p
 = c_d S^p (d/(2\pi e))^{d/2}.                                            \tag{E1}
$$
Here $c_d$ is the universal paraboloid pressure (L2). In dimension three $nP_n^{1/n}\to C_3$, with
$$
 C_3=c_3\,16\pi^2(3/(2\pi e))^{3/2},
 \qquad e^{1/2-\gamma_{\rm E}}/(2\pi)\le c_3<\infty .
$$
The lower bound uses (L5). No value for $c_3$ is presumed.

For every fixed $t>0$ define
$$
 M_t=\sup\{J_f(L): L\ne\varnothing\ \text{compact convex},\
                     d_H(L/r_*,B)\ge t\},\qquad \Delta_n=d_H(H_n/r_*,B).
$$
There is an exact variational rate at speed n,
$$
 \lim_n \Pr(\Delta_n\ge t\mid E_n)^{1/n}
 =\lim_n \Pr(\Delta_n>t\mid E_n)^{1/n}
 = (M_t/J_*)^p
 \ \le\ (1-c_{\rm gap}(d)\min(1,t)^{(d+3)/2})^p <1.                       \tag{E2}
$$
The constant $c_{\rm gap}(d)$ is from (G2). This is an upper bound on the root, without a claim that the gap exponent is optimal or a closed form evaluation of $M_t$. In particular conditional on $E_n$ the entire sample set converges to $r_*\partial B$ in Hausdorff distance with exponentially small fixed-distance errors. The hull converges to the solid ball. Neither conclusion by itself specifies frequencies on the sphere.

## 2. Infinite shells with a common witness

Temporarily use any continuous nonnegative weight f on $\mathbb R^d$ with the following tail condition. For $R\ge1$ use shells $D_j=\{2^j R<|x|\le2^{j+1}R\}$ for $j=0,1,\dots$, and enclosing cubes of volumes $v_j=(2^{j+2}R)^d$. Require
$$
 T_R=\sum_{j\ge0}(B_d v_j\sup_{D_j}f)^b\longrightarrow0
 \quad(R\to\infty),                                                       \tag{E3}
$$
where $B_d$ is the finite constant for a cube in [Bárány (2001), (2)](https://www.renyi.hu/~barany/cikkek/83.pdf#page=2) enlarged for small k. Gaussian and bounded exponential tilts of Gaussian satisfy this by comparison to a summable dyadic sequence. So do weights bounded by $C(1+|x|)^{-d-\alpha}$ with $\alpha>0$. Use labeled integrals, whether or not f has mass one.

Consider a constraint on the full sample, in addition to $E_n$. Whenever there is an inner label ($|x_i|\le R$), require that the list of all inner labels admits a common witness as in (B2) in some fixed closed family $\mathcal F_R$ of nonempty compact convex subsets of $RB$. The witness need not be the hull of the inner labels. Write $I_n$ for the constrained integral. Then
$$
 \limsup_n n^a I_n^{1/n}
 \le\left(c_d^b\sup_{L\in\mathcal F_R}J_f(L)+e^{ab}T_R\right)^p.             \tag{E4}
$$
Take an empty supremum here to be zero. Indeed the family is compact. By finite covering with (B3), the inner integrals $U_k$ subject just to the existence of this witness have $\limsup k^a U_k^{1/k}\le A_R=c_d(\sup_{\mathcal F_R} J_f)^p$. Set $U_0=1$. For any $A>A_R$,
$$
 (k!)^a U_k\le C_{R,A}(e^{-a}A)^k
$$
by Stirling, with a single constant at least one for k including zero. For the k labels in shell j discard all constraints except convex position in that shell, which holds by heredity. With $B_j=B_d v_j\sup_{D_j} f$ their integral $U_{j,k}$ satisfies $(k!)^a U_{j,k}\le B_j^k$ for every k by $k!\le k^k$, with the convention one for k zero. This weaker estimate is uniform over the infinitely many shells.

Sum over counts and assignments of distinct labels. Multiplying by $(n!)^a$ gives
$$
 (n!)^a I_n\le C_{R,A}
   \sum_{k+\sum k_j=n}\left[
    \binom n{k,(k_j)}(e^{-a}A)^{bk}\prod_j B_j^{b k_j}\right]^p
 \le C_{R,A}\left(e^{-ab}A^b+T_R\right)^{pn}.
$$
The last step is the multinomial identity and $\sum z_i^p\le(\sum z_i)^p$ for nonnegative terms, by increasing finite families. This pays for all label choices including arbitrarily sparse escaping sets and the case of zero inner labels. Stirling and $A\downarrow A_R$ yield (E4). Applying (E4) once at fixed R proves finiteness of the global upper root. Then (B1) as R increases and (E4) with the unrestricted family yield
$$
 \lim_n n^a I_n(f;\mathbb R^d)^{1/n}
 = c_d\big(\sup_{L\ {\rm compact\ convex}}J_f(L)\big)^p.                     \tag{E5}
$$
Finiteness of the supremum also follows from the one fixed R upper bound and the lower construction in (B1). A positive continuous weight somewhere gives a strictly positive root. Equation (E5) does not depend on the solution of an optimization problem.

For $\Delta_n\ge t$ take $R>r_*(1+t)$ and use the closed subfamily defined by the same inequality inside $RB$. Given at least one inner label use
$$
                       M=H_n\cap RB .                                     \tag{E6}
$$
Every inner vertex retains its exposing plane on M, strict against all other inner labels. If there are no exterior labels then $M=H_n$. Otherwise a segment in the actual hull from an inner label to an exterior one reaches $\partial(RB)$, forcing $d_H(M/r_*,B)\ge R/r_*-1>t$. Thus (E4) gives an upper root at most $c_d M_t^p$ after $R\to\infty$. Dropping one designated far vertex and recomputing the inner hull alone loses this information. Equation (E6) avoids assigning an artificial exponential penalty just for a single point outside a fixed ball.

## 3. Finitely many prescribed boundary locations

A matching lower bound needs lists whose hull really approaches a prescribed L, even when its positive-curvature region is small. Here is a stronger lemma for reuse. Let f be continuous and strictly positive on a compact convex body K or on $\mathbb R^d$, and $L\subseteq K$ a body with $J_f(L)>0$. Let Z be a nonempty compact subset of $\partial L$ with $\operatorname{conv} Z=L$. In the whole-space case there is no K constraint. For each $\delta>0$ the lower root for lists in convex position lying inside L and satisfying
$$
             d_H(\{x_i\},Z)<\delta
$$
is at least $c_d J_f(L)^p$. The same lower bound holds with an additional arbitrary weak neighborhood of $\nu_{L,f}/J_f(L)$ for the empirical probability measure.

Indeed every second-order point with positive definite Hessian is uniquely exposed. A segment from the tangent contact to any other support contact would contradict the positive quadratic expansion. Thus all these points belong to Z, because the support function of L is realized in Z. They carry $\nu_{L,f}$. Select a finite $\delta/4$-net of distinct anchors $y_1,\dots,y_s$ in Z. In the lower construction of Boundary §4 remove arbitrarily small closed neighborhoods of these anchors first, of arbitrarily small total $\nu_{L,f}$ mass, which is possible by absolute continuity. Select all tile closures away from them. Ensure each constructed point is within $\delta/4$ of its tile center in Z. The cost loss can be made arbitrarily small. For fixed tiles all closed point regions are compact in the interior of L, and the closed families of possible individual supporting planes from (B10) have a strict gap against every anchor. Indeed any point at or below such a plane has every nearest boundary point in its tile, whereas each unperturbed anchor is itself a boundary point outside. Compactness makes the gap uniform. These statements require only weak bounds on scaled height and slope for the individual certificates, so they persist on closure independently of the list lengths.

The anchors may lie on the same flat face. Choose the origin in the interior of L just for this construction, take outward supporting unit normals $N_i$ at $y_i$, and write $h_i=N_i\cdot y_i>0$. For small positive u use
$$
 y_i'=(1-u(1+|y_i|^2))y_i,\qquad N_i'=N_i+2u h_i y_i .                     \tag{E7}
$$
Every $y_i'$ is in the interior. For $i\ne j$ the original margin $N_i\cdot(y_i-y_j)$ was nonnegative. At any equality the new margin is
$$
 N_i'\cdot(y_i'-y_j')=u h_i |y_i-y_j|^2+O(u^2)>0 .
$$
Positive margins persist, including all margins against the compact interior tile regions. The tile certificates remain strict against all displaced anchors by the preceding uniform gap. Choose u small after fixing the finite family, then take disjoint tiny open balls around the displaced anchors retaining the strict inequalities, inside L within $\delta/4$ of the originals. They have positive f-mass. The same separation keeps them apart from the allowed point regions.

Assign s fixed labels to these balls, and apply the lower construction to the other $n-s$ labels. A fixed positive product of masses and a fixed count shift do not alter the lower root, since $n^a (n-s)^{-a(n-s)/n}\to1$. The anchor net gives the claimed Hausdorff approximation. The masses per tile in Boundary §4 agree after normalization in total variation of the finite allocation vector, up to arbitrarily small error, with the corresponding $\nu_{L,f}$ masses. This follows by the summed Lebesgue differentiation errors, uniform weight continuity, the common shrink factor and arbitrarily small discarded mass. On each small tile a finite set of continuous tests varies by arbitrarily little between the boundary region and its thin allowed point region. The fixed anchor labels have vanishing empirical fraction. This proves the empirical strengthening for any weak neighborhood by taking a finite test subneighborhood. In particular taking $Z=\partial L$ gives arbitrary hull neighborhoods as convex hull contracts Hausdorff distance.

For the bad-hull lower bound, take any compact convex body L at distance strictly greater than t in the normalized coordinates and apply the lemma with $Z=\partial L$. It suffices to take such bodies. At equality t one of the extrema of $h_L(u)/r_*-1$ has absolute value t. Translate L by an arbitrarily small multiple of the relevant unit direction u with the appropriate sign to increase that absolute value. Continuous weights give convergence of J under these translations by dominated convergence on the compact boundary. Lower-dimensional sets carry zero. The Gaussian weight permits every translation, and compact translated balls already show $M_t>0$ for every finite t. Thus the lower root with the strict constraint is at least $c_d M_t^p$.

## 4. Gaussian synthesis and checks

The geometric input from Note [Global](Global.md) applies to all compact convex competitors including the witnesses in (E6). Specifically $J_f(L)\le J_*$ with equality at $r_* B$ and $J_f(L)/J_*\le1-c_{\rm gap}(d)\min(1,d_H(L/r_*,B))^{(d+3)/2}$. The normalization agrees since the curvature on a radius R sphere is $R^{-(d-1)}$ and the area factor is $R^{d-1}$. The Gaussian density is raised to b. In particular the sphere's J equals $S(2\pi)^{-db/2}R^{db}e^{-b R^2/2}$ at any radius R. Applying (E5), (E6), §3 and dividing by the unrestricted root proves (E1)–(E2).

On $\Delta_n\le\epsilon<1$, the normalized hull contains $(1-\epsilon)B$ and lies in $(1+\epsilon)B$ by support functions. Thus on $E_n$ every normalized sample point is within $\epsilon$ of $\partial B$. Conversely for any unit direction u some normalized sample point x has $x\cdot u\ge1-\epsilon$, hence $|x-u|^2\le4\epsilon+\epsilon^2$. Therefore the normalized set of **all** points is within $\sqrt{5\epsilon}$ of the sphere. Equation (E2) supplies the exponential conclusion. This uses the vertex constraint, not just empirical convergence. Gaussian radial invariance preserving the law of the sum of squared norms provides a consistency check but does not prove that any individual radius concentrates.

**Scope and falsifiers.** These are fixed-distance rates. The constants for finite covers are allowed to depend on R, t and the slack, so one cannot insert an n-dependent cutoff or a shrinking threshold into (E2) without another argument. Positive density at the finitely many anchor locations is used for the localized lower bound. On a domain with holes a translation across a wall must not be used. The tail condition (E3) is sufficient and no necessity is asserted. None of the concentration conclusions assert a fluctuation law. Reproduction is analytic. Verify the countable assignment estimate before the limit in R, check (E6) also with just one retained point, expand (E7) on common faces, and apply (G1)–(G2) to M's **limiting shapes** via (B3), never to a polygonal empirical curvature measure. Any failure of the common-witness upper, a sum over shells with constants that grow per nonempty shell, or an omitted label exponent could invalidate the rate. The estimator in (E4) has just one prefactor, independent of the number of occupied shells.
