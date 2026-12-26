# TRANSFER T36 · Local dilation and the projected count at a raised minimum

26 December 2026. We compare a mixed count and height observation after raising the required height on a large disk. The measurement of the count changes under the dilation. We retain its deterministic terms until multiplying by a centered height. This yields a comparison with the characteristic covariance of T33 at the original parameters.

## 1. Statements

Use T33 §1 with the scalar grand law in the solid three-ball, real t, \(q=1+a\) in a fixed compact subinterval of \((0,\infty)\) and, when needed, a larger fixed such interval containing 1 in its interior. Thus \(\Xi\) denotes a successful list of vertices at intensity \(w t^2\,dy\) against ordinary volume, with count factorials, \(w=e/[(4\pi/3)12\pi c_3]\) labelled. Its hull K has volume fraction U and the weight is \(\exp(-at(1-U))\). Use
\[
 R=t^{1/3},\quad d(x,y)=\sqrt t\,|x-y|,\qquad
 S=t^{o(1)},\quad S\longrightarrow\infty,\quad
                       (\log S)^2/\log t\longrightarrow\infty .
\]
Distances concern directions. Observations of the list are by direction at all radii. Let o be a fixed pole. A negligible error is below every inverse power of t. A power error means \(O(t^{-\gamma})\) for some \(\gamma>0\). Constants and onsets may use the common parameter bounds and the scale sequence.

For \(0\le v\le S^{-5}\) and \(L\asymp R\), put
\[
          d_0=1+vL/t,\qquad t'=t d_0^{-3/2},\qquad a'=a d_0^{-3/2}.
\]
Suppose a deterministic Borel region D contains the ball, coincides with it for \(d(x,o)\le c R S\) and contains the dilated ball of radius \(d_0\) for \(d(x,o)\ge C R S\), with fixed \(0<c<C\). Put \(E_v=\{d_0\Xi\subset D\}\). Then \(\Pr(E_v^c)\le S^{-2}\) eventually. Let F be a bounded real observation of the central list through radius \(RS^{1/5}\), and A a bounded real observation of the list outside radius \(RS^{3/4}\). Both bounds may be polynomial in t. The angular sets are frozen at t. Then
\[
 \boxed{
   E_{t,a}[A{\bf1}_{E_v} F(d_0\Xi)]
        = E_{t,a}[A{\bf1}_{E_v}]\ E_{t',a'} F(\Xi)+{\rm negl}.
 }                                                                     \tag{1}
\]
This change of law uses the charge coefficient \(a't'=at/d_0^3\), including the change of t.

For the covariance application use \(Y=t(G_K-1)\) with the zero convention on failure of half-ball inclusion, \(\rho=1/(4\pi)\), probability area \(\sigma\), unit-sphere Laplacian \(\Delta\) with negative eigenvalues and \(N(g)=\sum_{y\in\Xi}g(\theta_y)\) on directions, omitting null zero sites. Write \(H_Y(g)=\int Y g\,d\sigma\),
\[
 \begin{split}
 \mathcal J(g)&=N(g)-t\int g\,d\sigma-\tfrac14 H_Y(\Delta g),\\
 \mathcal C_{t,a}(g)&=\mathcal J(g)-\tfrac32(1+2a)H_Y(g).
 \end{split}
\]
Use the orthographic chart \(x(u)=(Lu/\sqrt t,\sqrt{1-L^2|u|^2/t})\) at o, \(h=Y\circ x/L\), unit disk \(D_1\) and \(D_b=\{|u|\le b\}\). Take a fixed smooth real radial signed density \(\pi\) supported inside \(D_1\), satisfying
\[
                 \int\pi=1,\qquad \int |u|^j\pi(u)\,du=0
                                            \quad(j=2,4).
\]
For example three copies of a smooth nonnegative radial probability density at distinct positive dilations less than one give such a signed combination by the Vandermonde system. Write \(P(h)=\int\pi h\) and
\[
        g(x(u))=(1-o\cdot x(u))\,\chi(u/S^{1/100}),
\]
zero elsewhere, for a fixed smooth cutoff \(\chi\) one on \(D_1\), zero outside \(D_2\). For any A as in (1) with subpower bound, using exactly the covariance \(B(t,a)\) of T33, one has
\[
 \boxed{
 E_{t,a}\left[A{\bf1}_{E_v}
        \{P(h)-v-h_*(t/q)^{1/3}/L\} L\,\mathcal C_{t,a}(g)\right]
       = E_{t,a}[A{\bf1}_{E_v}]\, B(t,a)+O(t^{-\gamma}).
 }                                                                     \tag{2}
\]
In particular suppose A vanishes unless \(h\ge 3 S^{-5}\) on \(S\le|u|\le3S\), up to negligible exceptions. Then (2) holds with \({\bf1}_{E_v}\) replaced on both sides by \({\bf1}_{\{\min_{D_S} h\ge v\}}\). It is enough here for A to agree off negligible exceptions with a bounded exterior version as above, with both bounds subpower. The power may be chosen common for these assertions. No comparison of \(B(t,a)\) with \(B(t/q,0)/q\) is asserted.

Inputs are T5 (1)–(4) with §2, T6 (1)–(2), T8 §§2–4 including the proof of (4) and (6)–(7), T16 (2)–(4), T17 (1) with §2, T33 (1)–(2) with §3, T35 (5) with §4, CELL L349 (8), C351 §§3–4 at (7), C356 §4, E359 §§2–4, P360 §2, C649 (2)–(3) with §§2–3, S650 (1) with §§2–3 and §5, and C662 §2. We detail the uniformity of the biased estimate needed in place of a fixed power gap in T8. All uses of a lift fill the hull with independent Poisson points at the original intensity given the vertices.

## 2. A gap without a prescribed power

For \(R\le r\le\sqrt t/100\) use the regions \(d(o,x)\le c_1 r,\ d(o,x)\ge c_2 r\) in either order with fixed \(0<c_1<c_2\le3\). For any event E on the first observation of probability at least \(t^{-J}\), J fixed, and \(|H|\le1\) on the other, we need
\[
             |E[H\mid E]-EH|\le\widetilde O((R/r)^{1/4}).             \tag{3}
\]
Tildes allow fixed logarithmic losses. We prove (3) by tracking the radius in T8 §3 at time zero. We only need the one-step estimate before its fixed power iteration.

In that proof the observed past is empty, the two full laws in the mesh are the endpoint-biased and ordinary laws of E359 §2, and the charge replaces the energy multiplier w by
\(c'=w(1-at/(w(4\pi/3)t^2))\). The clock units remain w. In particular \(w/2\le c'\le2w\) for large t. At each mesh take the bias density on the first observed region bounded by \(t^{J+1}\) and of mean one. Use the same free ordering and quantiles in the gap as in T8 (6), and take mesh limits at fixed t first. The ordinary next-clock kernel in the gap is unchanged by the bias. Use T8 §3 with its signed verification in T17 §2. Here is the full accounting of the radius restrictions.

* The late prefixes, ordinary conditional kernel bounds, simultaneous near-tie estimates and reciprocal altitude estimates in the first bullet preceding T8 (6) are independent of any power of \(r/R\). The gaps needed between the working bands have scaled width at least a fixed multiple of \(r\ge t^{1/3}\). The discrepancy \(b_*=f_1-f_2\) of the missed-volume clocks in the two completions and the corresponding late prefix bounds are \(\widetilde O(R)\) by the charged good geometry and the late-prefix estimate there. In particular the predictor at time zero needs no comparison at a smaller radius. For the enlarged shallow disks use \(D_*=t^{1/20}\) as an upper bound on their total area with logarithmic losses, by T8 (3) with a smaller exponent. This works even after the endpoint bias, since the failures are negligible and polynomial moments control their costs. This choice replaces the small power depending on the gap exponent in T8.
* Use the cost of T8 after (6),
\[
 Z_0=|\nabla b_*|+|b_*|/r+1/r,\quad q_0=(\log t)^C/r,\qquad
 \mathcal L(E')=E\int_{E'}\left(Z_0^2/t+Z_0/(rt)
                   +(Z_0/r){\bf1}_{W(q_0)}+t^{-10}\right)dA .
\]
Here \(E'\) is an intermediate band, \(dA\) the scaled area, \(W(q_0)\) the first-input witness set for the near ties of that proof, and cost integrals use simultaneous good lists. Its area on any disk of scaled radius \(l\ge1\) is \(\widetilde O(1+l^2 q_0)\). The complementary comparison of T8 uses \(Z_0\le\widetilde O(1)\), \(r^2\le t\), and a lower power bound on r, all valid here. In particular the crude \(\mathcal L(E')\le\widetilde O(1)\) pays for the smaller plateau cost and hence T8 (7). To see the asserted range of (7), its smoothing and crossing bounds need \(r^2 R^2/t^2\le1\) for the table remainder, the unmodified next-choice estimates in late windows and the area bound just stated. The marked contribution is at most \(\widetilde O(D_*)\) by discarding the enlarged shallow disks in the final gradient estimates. Neither this step nor the entropy saving in (6) divides by a power gap. In the entropy bound the tilt cost has the single common multiplier \(c'\), bounded above and below. Thus in (7) of T8 the squared integral of the regular Hessian majorant has expected value \(\widetilde O(1)\), the exceptional area has expected value \(\widetilde O(D_*)\), and the expected first norm of the gradient error on the witness set at threshold \(q'=q_0,1\) is \(\widetilde O(D_*+r\sqrt{q'})\).
* Integration by parts with \(\sup|\Psi|\le\widetilde O(R)\), as after T8 (7) or C351 (7), bounds the expectation of the area average of \(|\nabla\Psi|^2+Z_0^2\) on the next band by
\[
 \widetilde O(R/r+RD_*/r^2+R^2/r^2+D_*/r^2+1/r)
                               =\widetilde O(R/r).
\]
On \(O(r)\) disks of radius \(\sqrt r\) covering a smaller band with bounded triple overlap, apply L349 (8) to \(|\nabla\Psi|+|\Psi|/r\). The expected sum of the squares of its disk constants is \(\widetilde O(R+1)\) by the area average and regular Hessian bounds. Each disk has logarithmically bounded witness area. The inverse-distance contribution integrated on witnesses costs \(\widetilde O(D_*)\) by integrability within radius one and the area bound outside. Using also the witness gradient error from T8 (7), we obtain
\[
       E\int Z_0 {\bf1}_{W(q_0)}\,dA
                        \le\widetilde O(\sqrt{rR}+\sqrt r+D_*).
\]
As \(D_*\le\sqrt r\), the final \(\mathcal L\) is \(\widetilde O(\sqrt{R/r})\), including the first two terms by \(r^2\le t\). The endpoint divergence has this bound by T8 (6) with exchange.

Taking the square root gives (3) on the mesh. Use the fixed-t passage and event approximation of T8 §3 and E359 §4, and reconstruct the vertex observation on slightly enlarged endpoint regions as in T8 §4, leaving a fixed fraction of the gap. This costs negligibly even with the event division. This derivation uses both shallow exclusions with a small area power and gives a weaker exponent than the unweighted E359 (1). We have not deduced (3) from an assertion with a fixed positive exponent of \(r/R\).
## 3. Conditioning on absence of vertices

Suppose E is absence of vertices in a fixed Borel set with \(\Pr(E^c)\le S^{-c_3'}\), for some fixed \(c_3'>0\). For any polynomially bounded observation inside \(C_1RS^{1/4}\) and another outside \(c_4RS^{3/4}\), with fixed positive constants, the covariance given E is negligible.

To prove this, restrict to cover of \((1-l_0)B_{\rm ball}\) with \(l_0=t^{-2/3}(\log t)^D\) and fixed D sufficiently large for negligible failure by T5 and T16. Call the restricted probability \(\mathbb P\). Given a collar from r through \(5r/4\) between the indicated ends, the inside and far outside are conditionally independent. The cover and exposure tests of C356 §4 and P360 §2 require scaled neighborhoods of radius \(O(\sqrt{t l_0})\). The extra exponential weight factors too. On cover, all sites of a supporting face on a ray are within this same order of scaled distance of the ray, by comparison to its outer normal. Its radial function is thus obtained from that neighborhood and the inner ball. Integrating the missed-volume clock yields the log weight as a sum of angular integrals, each assignable to one of the two regions with the collar included. For example split the rays at \(9r/8\). The Poisson reference has independent restrictions, proving the claimed conditional independence by the same measurable factorization as in P360.

For two bounded tests with absolute bound two at ends \(c_1 r,c_2 r\) as in §2, (3) in each direction and the dyadic argument of C649 §2 give, writing norms under \(\mathbb P\),
\[
    |\operatorname{Cov}_{\mathbb P}(F_1,F_2)|
             \le S^{-1/25}\|F_1\|_2\|F_2\|_2+C_N t^{-N}               \tag{4}
\]
for each fixed N, for r in the range from a positive constant times \(RS^{1/4}\) through a fixed multiple of \(RS^{3/4}\). In detail the smaller of the two event estimates gives \(\widetilde O(S^{-1/16})\) times the geometric mean of the event probabilities, up to \(O_N(t^{-N-5})\) using trivial bounds below that probability and allowing the change of law. On dyadic magnitude ranges above \(t^{-N-2}\), integrate the indicator bounds separately for each sign. The sum of upper endpoints times square roots of range probabilities costs at most a logarithmic factor times the second norm by Cauchy–Schwarz. All fixed logarithmic powers are absorbed in the stated weakening of \(1/16\).

Use \(r_i=4^i C_1 R S^{1/4}\) until the last radius at most \(c_4RS^{3/4}\). There are order \(\log S\) steps. Split E into absence inside \(r_i\) and outside there, denoted by \(E_{<i},E_{\ge i}\). For a real inner test F with \(|F|\le1\) set
\[
  f_i=E_{\mathbb P}[(F-E_{\mathbb P}[F\mid E]){\bf1}_{E_{<i}}
                                  \mid\text{exterior at }r_i].
\]
The f's have collar versions and absolute bound two. Since \(E_{\mathbb P} f_i{\bf1}_{E_{\ge i}}=0\), their means are bounded by \(\mathbb P(E^c)^{1/2}\|f_i\|_2\). The next f is the conditional expectation of \(f_i\) times the intervening absence indicator given the next exterior. As in C649 (3), multiply by \(f_{i+1}\) and use (4) first omitting this indicator. For the omitted failures split the intervening region at \(2r_i\). Apply (4) to \(|f_i|,|f_{i+1}|\), inserting the respective failure indicator in the first factor for inner failures and in the second for outer failures. The pairs of gap factors \((5/4,3),(2,3),(5/4,2)\) suffice. Each product of means with the failure costs at most \(\mathbb P(E^c)^{1/2}\|f_i\|_2\|f_{i+1}\|_2\). Thus
\[
             \|f_{i+1}\|_2^2\le
                S^{-c_5}\|f_i\|_2\|f_{i+1}\|_2+C_N t^{-N}
\]
for fixed \(c_5>0\). Iteration of the quadratic inequality gives a negligible final second norm since \((\log S)^2/\log t\to\infty\) and N is arbitrary. Pair with the outer test times the final exterior absence indicator and divide by \(\mathbb P(E)\ge1/2\). Removing cover costs negligibly. This proves the covariance assertion by rescaling.

We record that the same proof permits E to be a countable intersection of tests assigned deterministic centers and read within \(RS^{1/4}/20\) of each center, under the same failure bound, taking \(C_1=1\). This includes adjoining independent white noise with regional observations as in C662 §1. Restrict its independent coordinates by region as there. For (4), given the list, the noises on separated regions are independent and taking their averages cannot increase the second norms. For the iteration split the tests at center radius \(11r_i/10\). The inner tests use data only through \(5r_i/4\), the exterior tests use only the exterior at \(r_i\), and the f's still have collar versions. For the intervening failures split by center at \(2r_i\) and use the pairs \((21/10,3),(5/4,19/10)\) from C662 §2. This gives the same recursion. Measurability of local tests on the covering restriction suffices in this argument.

## 4. Dilation

For \(1\le d_1\le d_0\) put \(t_1=t'd_1^{3/2},\ a_1=a'd_1^{3/2}\). These ratios stay in the permitted compact band upon enlargement. At the parameters \(t_1,a_1\) the event \(E_1=\{d_1\Xi\subset D\}\) has failure probability at most \(S^{-2}\) eventually. Indeed failure requires a vertex in the cap of scaled radius \(CRS\) of radius greater than \(1/d_1\). At that direction \(Y_{t_1}/t_1^{1/3}\le C' v\) on good lists. Cover the cap by \(O(S^2)\) caps of scaled radius \(t_1^{1/3}/4\) in the size-\(t_1\) metric and apply T35 (5) with its single-cap logarithmic multiplier at zero, with interval width \(\max(C'v,t_1^{-9})\). Heights are nonnegative. The union bound suffices since v is at most \(S^{-5}\) and S dominates all fixed logarithmic powers. This also proves the failure bound at the final parameters.

Let \(\nu_{d_1}\) denote the distribution of \(d_1\Xi\) under this conditioning. Its density uses intensity \(w(t')^2\,dy\) inside \(d_1 B_{\rm ball}\cap D\), the success condition, and the factor
\[
                 \exp\big(a't'\,|\operatorname{conv}(d_1\Xi)|/
                                                    (4\pi/3)\big),
\]
up to a constant. This follows by scaling the volume by \(d_1^3\) and the site density by \(d_1^{-3}\). Thus \(\nu_1\) is the unrestricted law at \(t',a'\), and for \(d_1\le d_2\), \(\nu_{d_1}\) is \(\nu_{d_2}\) conditioned on all points lying in \(d_1 B_{\rm ball}\). This last event is measurable outside radius \(cRS\) under \(\nu_{d_2}\).

If \(d_2-d_1\le t^{-2}\), its conditional probability is at least \(1/2\) for large t. Before imposing the high-probability restriction, given M and the divided list, \(s=r_*^3\) has density proportional to \(s^{M-1}\exp(a_2 t_2 s u_0)\), as in T35 §2 with divided volume fraction \(u_0\). For \(M\ge1\) its density near the upper endpoint is bounded by \(C(M+t)\) on \(1-O(t^{-2})\le s\le1\). Indeed bound the numerator there by \(C\exp(a_2 t_2 u_0)\) and the denominator below by integrating through a last interval of length \(1/(2(M+t))\). The empty list has no failure. Using \(EM=O(t)\) gives \(O(1/t)\) probability cost, at most doubled by imposing the restriction. Consequently the §3 covariance bound gives a negligible change in \(E_{\nu_{d_1}}F\) between neighbors, since the dilation preserves directions and both angular margins hold also at the nearby size. At most \(1+t^2\) steps suffice. Finally use §3 also at the final parameters to separate A under \(E_v\). This proves (1).

For the minimum version of (2) take a smooth nonnegative c on the chart zero through S and one from \(2S\) onward, by fixed radial dilation, continued as one on the rest of the sphere. The corresponding D is
\[
      D=\{y:\ |y|(1-Lc(\theta_y)/(t d_0))\le1\},
\]
including zero. This is convex for large t. Indeed the unit-sphere second derivative norm of the perturbation of one is \(O(1/L)\) by the chart inverse, and on the tangent space the Hessian of its homogeneous extension of degree one perturbs the identity by \(o(1)\). Radial entries vanish, and convexity on lines through zero follows from positivity. The region meets the required inclusions with fixed angular constants. On good lists \(d_0 K\subset D\) is equivalent by its gauge to \(h+c\ge v\) throughout \(D_{3S}\), the rest being automatic, and equivalent by convexity to the vertex event. On the stated support of A this is exactly the required minimum test. The changes on exceptional lists cost negligibly.
## 5. Centered covariance at neighboring parameters

We give details justifying the measurement in (2). Denote by \(\mathcal C^f_{t,a}\) the same combination with \(Y\) replaced in the integrals by \(f=t(1-r_K^3)/3\) as in T33. On good lists
\[
 |Y-f|\le\widetilde O(1/R),\quad
 \|g\|_\infty\le t^{o(1)}/R,\quad \|\Delta g\|_\infty\le t^{o(1)},\quad
                 \sigma(\operatorname{supp}g)\le t^{o(1)}/R .
\]
For the Laplacian this follows by differentiating \(1-o\cdot x\) and its cutoff, at angular radius \(t^{-1/6+o(1)}\). Thus \(|\mathcal C^f_{t,a}(g)-\mathcal C_{t,a}(g)|\le R^{-2}t^{o(1)}\). Both counts with their deterministic and height corrections are \(t^{o(1)}\) in absolute bound there. In fact the support disk has scaled radius \(Rt^{o(1)}\), and T6 (2) applies with the test divided by \(t^{o(1)}/R\) using a sufficiently large subpower numerator, since the unit-chord Lipschitz bound is \(t^{o(1)}R/\sqrt t\). The error from using t instead of \(EM\) is at most \(R^{-1}t^{o(1)}\) by T17 (1). The integral bounds follow directly. By isotropy, the mean of either corrected count itself is \(O(R^{-1}t^{o(1)})\), since \(\int\Delta g\,d\sigma=0\). All statements also hold for \(t',a'\) with the same g and frozen chart.

In (1) use the local observation obtained by computing the left side integrand of (2) without \(A{\bf1}_{E_v}\) from the central list, undoing the dilation on that list first. This observation uses only radii through scaled distance \(RS^{1/5}\) from o. Compute heights by adjoining the half ball and clip the final expression to a sufficiently large polynomial bound. On good lists the computation agrees with the full one since the contacts on the tested rays are at logarithmic distances. This applies also at \(t',a'\) after undoing dilation, with polynomial moments covering all failures. We can replace Y by f throughout the observation at cost \(O(R^{-1}t^{o(1)})\) in the expectation, using the previous bounds and the same bounds on the slightly shrunk lists, or the relations below.

On writing the new list at \(t',a'\) with a prime, the observation after shrinking by \(1/d_0\) has clock
\[
      f_t=c_0+\lambda_0 f_{t'}',\quad
 c_0=t(1-d_0^{-3})/3=vL+O(R^{-1}),\qquad \lambda_0=d_0^{-3/2}.
\]
The angles and N are unchanged. Consequently
\[
       \mathcal C^f_{t,a}(g)=\mathcal C^f_{t',a'}(g)
                              +c_6+O(R^{-2}t^{o(1)})
\]
on good lists, with deterministic
\[
        c_6=(t'-t-\tfrac32(1+2a)c_0)\int g\,d\sigma
                                          =O(R^{-1}t^{o(1)}).
\]
Indeed the other differences are multiples of
\((1-\lambda_0)H_{f'}(\Delta g)\) and \((1-\lambda_0)H_{f'}(g)\), since \(a'=a\lambda_0\). Their coefficients before multiplication by the integrals are \(O(t^{-2/3})\). The deterministic height shift in the Laplacian term integrates to zero.

Write \(P(f')=\int\pi(u)f_{t'}'(x(u))\,du\). The corresponding first factor after multiplying by L is
\[
               \lambda_0 P(f')+c_0-v L-h_*(t/q)^{1/3}.
\]
It has expectation \(O(t^{o(1)})\) by isotropy and T17 (1) differentiated once in a, since \(q'=1+a'=q+O(t^{-2/3})\) and \(E f_{t'}'(o)=h_*(t'/q')^{1/3}+O(t^{o(1)})\). Its absolute moments of each fixed order in norm are \(O(Rt^{o(1)})\). The deterministic corrected count change and both product-of-means terms now cost \(O(R^{-1}t^{o(1)})\) in expectation. We have reduced the coefficient of \(E_{t,a}[A{\bf1}_{E_v}]\) to
\[
    \operatorname{Cov}_{t',a'}(P(f'),\mathcal C^f_{t',a'}(g))
                                              +O(R^{-1}t^{o(1)}),
\]
where \(\lambda_0\) is replaced by one using the absolute count bound.

To remove the cutoff in this covariance apply §3 without forbidden points and with parameter \(S_1=S^{1/100}\). The difference from \(g_0(x)=1-o\cdot x\), including its derivatives, is supported beyond a fixed multiple of \(RS_1\) in scaled distance. Local reconstruction of all heights uses negligible-error enlargements there. Use polynomial truncation as before. Thus we may use the global \(g_0\) with negligible error. The same reasoning permits any fixed positive power of S in place of \(S^{1/100}\) if the support stays within the required central region.

By rotation and linearity, for \(z=x(u)\) the resulting covariance with \(f_{t'}'(z)\) equals
\[
       (o\cdot z) B(t',a')+
       (1-o\cdot z)\operatorname{Cov}_{t',a'}(f_{t'}'(z),
                                             \mathcal C^f_{t',a'}(1)).
\]
Indeed the component linear in directions perpendicular to z has zero covariance by rotation about z. The last covariance is independent of z and has absolute bound \(O(t^{5/6+o(1)})\), using the height bound and \(M-EM=\widetilde O(\sqrt t)\) in second norm by T6. Our signed density gives
\[
     \int\pi(u)(1-o\cdot x(u))\,du=O((L^2/t)^3)=O(t^{-1})
\]
by Taylor expansion and its two vanishing moments. By T33 (2) the integrated covariance is therefore \(B(t',a')+O(t^{-1/6+o(1)})\).

Finally
\[
           |t\partial_t B(t,a)|\le t^{1/2+o(1)}
                       \qquad\text{at fixed a}.                       \tag{9}
\]
To prove this use the original global definition in T33, without a t-dependent angular cutoff. For each fixed j its order j derivative in \(\log t\) is bounded by \(O_j(t^{C+j/2})\) for one absolute C. Indeed in list log weight derivatives the first is \(2M-aZ\) and every higher derivative is \(-aZ\). In the normalized quotient one may subtract the deterministic linear function of the log increment with slope \(2EM\) at the base for numerator and denominator together. The first score then has every fixed moment norm \(O(\sqrt t\,t^{o(1)})\) and the higher scores \(O(R t^{o(1)})\) in the same sense. Equivalently the first norm estimate can use \(O(\sqrt t(\log t)^C)\) with fixed-order constants. Explicit derivatives of observations only differentiate factors of t since the height cutoff is the half-ball event. Their fixed moment norms cost fixed polynomial powers independent of j. Product differentiation, Hölder and the quotient rule at the base give the claimed coarse bounds, absorbing logarithms by increasing C. All differentiations follow from factorial domination on compact parameter neighborhoods. Now for any fixed \(\epsilon>0\) estimate the first derivative by a difference exact through degree \(j-1\) with log step \(t^{-1/2-\epsilon}\). The values cost \(t^{1/2+\epsilon+o(1)}\) by T33 (2) and the remainder is \(O_j(t^{C+1/2-(j-1)\epsilon})\). Taking j sufficiently large proves (9). The charge derivative is subpower by T33 (2). Since \(|\log(t'/t)|+|a'-a|=O(t^{-2/3})\), we may replace \(B(t',a')\) by \(B(t,a)\) with power error. This proves (2), allowing the subpower bound on A.
