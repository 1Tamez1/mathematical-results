# TRANSFER T46 · Products of projected counts at a volume charge

26 December 2026. A cubic bound after conditioning controls two separated projected counts at subpower cost even with a common nonlinear observation. This gives a subpower remainder on replacing one count by the full centered count. After integration in log size the two local terms that remain agree with the unweighted ones. The added volume derivative has subpower cost by localization.

## 1. Statements

Use the solid unit ball, \(v=4\pi/3,\ \rho=1/(4\pi),\ w=e/(v\,12\pi c_3)\) in the labelled convention, \(c=\rho/2,\ R=t^{1/3}\). Use the successful grand law with count factorials at intensity \(w t^2\,dy\) against ordinary volume, hull K, M vertices and weight \(e^{-aZ}\), where
\[
        Z=t(1-|K|/v),\qquad -1+(\log t)^{-B_0}\le a\le A_0
\]
for fixed positive \(A_0,B_0\) and large real t. Use scaled chord \(d\), area \(dA\), gradient \(\nabla\) and Laplacian \(\Delta_S\) at radius \(\sqrt t\). Use \(Y=t(G_K-1)\) on directions, with \(G_K\) the hull gauge, and \(D=\nabla Y\) where defined. Use zero defaults on failure of half-ball inclusion and at undefined gradients. Write \(M_j\) for the angular moments of T38 §1, \(I\) for the tangent identity, and
\[
 \begin{split}
 \mathcal J(f)&=\sum_{y\ {\rm vertex}} f(y/|y|)
              -\rho\int f\,dA-\frac{\rho}{4}\int Y\Delta_S f\,dA,\\
 W&=w M_2/2-c I,\qquad Q=w M_3/6-W\otimes D,\\
 \mathcal W(P)&=\int P:W\,dA,\qquad
 \mathcal Q(A)=\int A:Q\,dA .
 \end{split}
\]
Ignore null zero sites. Use \(\mathcal U(P)\) for either integrated tensor statistic with its appropriate test. Put
\[
       \delta(x)=Y(x)-\inf_z\{Y(z)+d(x,z)^2\}.
\]

Work on a common deterministic disk of radius \(R t^{o(1)}\) with deterministic data, including all observations. Take real smooth angular tests \(f,g\) supported there with \(\|\nabla^j f\|_\infty+\|\nabla^j g\|_\infty\le R^{-j}t^{o(1)}\) through order five including zero. Tensor tests are deterministic Borel tangent tensors of subpower norm supported there. Allow real or complex \(F=\Phi(Y/R)\) with global bounds on continuous profiles
\[
       |\Phi|\le t^{o(1)},\qquad
       |\Delta_u\Phi(z)|\le m(u),\qquad
       |\Delta_u\Delta_v\Phi(z)|\le m(u)m(v),                           \tag{1}
\]
where \(\Delta_u\Phi(z)=\Phi(z+u)-\Phi(z)\), \(m(u)=\int|u|d\nu\), and \(\nu\) is a deterministic positive measure of subpower mass in this disk. All subpower costs permit every fixed positive loss with corresponding onset, along common ranges of the data. Use \(O(t^{o(1)})\) also for complex numbers bounded in modulus in this sense. Tildes allow fixed logarithmic powers.

Pointwise in t, with \(J=\mathcal J\),
\[
 \boxed{
 \begin{split}
 &|E[FJ(f)]|+|E[F(M-EM)]|+|E[FJ(f)(Z-EZ)]|\\
 &\qquad+|E[FJ(f)D(x)]|+|E[FJ(f)\delta(x)]|\le t^{o(1)},\\
 &E[FJ(f)J(g)]=E[FJ(fg)(M-EM)]+O(t^{o(1)}),\\
 &E[FJ(f)\mathcal U(P)]=E[F\mathcal U(fP)(M-EM)]+O(R t^{o(1)}).
 \end{split}}                                                          \tag{2}
\]
Here x is any deterministic ray in the disk. Only the line with two local counts requires the mixed difference condition.

Take the data at size T. Integrate with \(dt/t\) over an arbitrary subinterval of \([T,2T]\) without length division, writing \(\int_*\). Keep a, the angular and tensor tests and F **as a function of the list** fixed. The remaining quantities use the running t. Then
\[
 \boxed{
 \begin{split}
 \int_* E_t\!\left[F\left\{J(f)J(g)-\tfrac{\rho}{2}\int fg\,dA
                    -\tfrac{\rho}{8}\int Y\Delta_S(fg)\,dA\right\}\right]
     &=O(T^{o(1)}),\\
 \int_* E_t\!\left[F\left\{J(f)\mathcal W(P)
                     +\tfrac{\rho}{4}\int f\operatorname{tr}P\,dA\right\}\right]
     &=O(T^{1/3+o(1)}),\\
 \int_* E_t\!\left[F\left\{J(f)\mathcal Q(A)
              -\tfrac{\rho}{4}\int f(\operatorname{tr}_{12} A)\cdot D\,dA\right\}\right]
     &=O(T^{1/3+o(1)}).
 \end{split}}                                                          \tag{3}
\]
Here only the first line needs the mixed difference. The estimates in (3) also hold when replacing \(c I\) in W on the left in the random products by the actual mean of \(w M_2/2\), keeping the displayed trace terms unchanged. They hold for a varying F if, as a function of the fixed normalized height at T, it is piecewise continuously differentiable in log size on a common partition into \(T^{o(1)}\) intervals, with (1) for it and its derivative uniformly, and joint measurability. These are signed estimates. There is no pointwise remainder claim at this precision for (3).

Use T5 (1)–(4) with §2, T6 (1)–(3), T8 (1) at zero time and §4, T16 (2)–(4), T17 (1) with §2, T38 (1) with §5, T42 (1)–(2). We use the arguments of CELL P368 §2, D571 §§2–5, T572 §§2–4, N581 §§2–4 and N666 §§2–3. The changes from these precedents include the charge in the separated law and the derivative, and removal of the small positive radius power in the cost for two separated counts.
## 2. Two separated count tests

For arbitrarily small fixed \(\epsilon>0\) use scales \(t^\epsilon\le r\le R\) and count tests p supported in a disk of radius r with derivative bounds \(t^{o(1)}r^{-j}\) through five. Use \(J^0=J-EJ\). The good geometry and moment estimates T5, T6, T16, T17 give
\[
  |E J(p)|\le t^{o(1)},\qquad \|J(p)\|_l\le r t^{o(1)},\qquad
                   \|\mathcal U(P)\|_l\le r t^{o(1)}                    \tag{4}
\]
for each fixed finite \(l\ge1\) and tensor supported on such a disk. Indeed \(EM=t+\widetilde O(R)\) and isotropy give the mean bound. In the Laplacian integral subtract a constant and use the scaled Lipschitz bound on Y. Apply T6 (2) to the count. For the tensor bounds use T38 (1) on its components, with \(E M_3=E[(M_2-E M_2)\otimes D]=0\) by a half turn in the tangent plane. By T6 (3) and T17 (1), \(E[w M_2/2]-c I=\widetilde O(t^{-2/3})\). Its effect is \(\widetilde O(r^2 t^{-2/3})\) times a subpower in these norms, also after multiplication by D inside the integral. The good cutoffs in the mean convention change it negligibly. These arguments use high probability bounds to arbitrary fixed polynomial precision and polynomial moments on every list, sufficient for (4).

Use the lift X completed by independent Poisson points of intensity \(w t^2\,dy\) inside K, without marks, vertex indicators or count labels in the exterior information. Let H be a sufficiently large fixed constant for T42 (2) and greater than ten. For a finite vector of height observations on directions in the disk of radius \(2Hr\) write \(\mathbf z\) for the corresponding values of \(Y/R\), and use nonnegative deterministic weights \(\nu_i\) of subpower sum. Consider the class of real functions u bounded by one and Lipschitz with constant one in distance \(\sum_i\nu_i |z_i-z_i'|\). For any sub-sigma-field \(\mathcal E\) of the lift exterior to the disk of radius Hr,
\[
       N_p=\sup_u |E[J^0(p)u(\mathbf z)\mid\mathcal E]|,\qquad
                            \|N_p\|_3\le t^{o(1)} .                    \tag{5}
\]
Use conditional kernels given the configuration restrictions below, or the supremum on a countable dense subfamily for uniform convergence on compact sets. For a finite family take an \(\mathcal E\)-measurable maximizing index. The resulting multiplier in T42 has a common sensitivity measure on \(Y/r\) of mass \((r/R)\sum_i\nu_i\), irrespective of this choice. T42 applies first with its full exterior and then by conditioning down, also for the count with its mean removed by (4). Monotone convergence and approximation give (5).

As in N581 §2, we may use just finitely many height observations in the estimates below. On a net of scaled mesh \(t^{-10}\) interpolate by a nonnegative continuous partition of unity subordinate to the doubled mesh disks. The weights on these observations are the integrals of the partition elements against \(\nu\). The bounds (1) persist including mixed differences. The approximation on good geometry costs \(t^{-10+o(1)}\) in F, sufficient with (4) and the polynomial moments of the other factors. Equivalently one can take mesh tending to zero at fixed t, since (5) is independent of the number of labels. For a smooth mesh partition one can use bumps of squared chord about a maximal separated net, supported within twice the mesh and positive through the mesh, normalized by their sum. Scaled derivatives of order j are bounded by a constant times the mesh to power \(-j\), with bounded multiplicity, by area comparison.

We claim that for two tests at such scales \(r_1,r_2\) with centers separated by more than \(4H(r_1+r_2)\),
\[
                  |E[F J^0(p_1)J^0(p_2)]|\le t^{o(1)} .              \tag{6}
\]
Use the local support restriction of P368 §2 as in T8 §4. In detail the support at every direction is tested using sites within a fixed large logarithmic radius b and required to be at least \(1/2\), with a maximizing site within \(b/20\). Off negligible failures this holds by T5 and T16. As proved in P368 these tests recover the global supports and each radial value uses a disk of radius \(2b\). The restricted lift density against the independent Poisson law is proportional to the restriction indicator times
\(\exp((1-at/(wvt^2))w t^2(v-|K|))\). Given the common exterior of the two disks of radii \(H r_i\), the two interiors are independent in this restricted law. No logarithmic support test meets both disks, and the exponent splits into direction integrals each determined on just one side together with the common exterior. The two count variables can be read locally under this restriction up to negligible failure. Indeed on the good geometry a hull with the half ball adjoined using the local sites keeps all incident faces on the test and every true vertex there, and every hidden site on those rays remains inside by radial recovery. One can clip these versions at a large polynomial in t. The same local reading applies to tensors, D and \(\delta\), since the good scaled Lipschitz bound forces any minimizing direction in \(\delta\) to lie within a logarithmic radius.

The norms (5) persist for the common exterior under this restriction with the local versions. For the clipped variables and each multiplier of absolute value at most one, the change in conditional mean on exteriors with conditional failure probability at most \(1/2\) is bounded by four times the clip times that probability, uniformly over the multipliers. The remaining exterior set has negligible probability. Local replacements have the same integrated negligible cost using the conditional expectation of the absolute error and the moment bounds. Thus (5) holds in the restricted law up to harmless constants.

Split the observation vector into the two subvectors in the disks of radii \(2H r_i\) and the remaining exterior observations. Each subvector depends only on its respective interior and the common exterior. Freeze the latter, suppress exterior coordinates, and integrate the first interior in
\[
                  G(z_2)=E_1[J^0(p_1)\Phi(\mathbf z_1,z_2)] .
\]
Then \(|G|\le t^{o(1)}N_{p_1}\) and its weighted Lipschitz constant is bounded by \(O(N_{p_1})\) by the first and mixed differences of (1). For that bound apply the first norm to the difference of the two tests divided by the weighted distance, with zero distances handled by constancy. Applying the second conditional norm now costs at most \(t^{o(1)}N_{p_1}N_{p_2}\) in absolute conditional expectation. For complex tests use real and imaginary parts. Cauchy–Schwarz and (5) prove (6) on undoing the negligible restrictions. For one count and a separated tensor in the second disk, a single use of (5), or T42 with F directly and the tensor in its exterior, costs at most \(r_2 t^{o(1)}\) by (4). This last argument requires only first differences.
## 3. Localizing the two factors

Use a cutoff \(\chi\) equal to one throughout a disk of radius \(10H L\) and vanishing beyond \(20H L\), taking \(L\ge R\) of size \(R t^{o(1)}\) large enough for the original disk inside radius L. Its derivatives cost \(O_j(L^{-j})\). By splitting into \(t^{o(1)}\) radius-R tests, (4) and T42 give \(O(t^{o(1)})\) for the mean of \(FJ(f)\) and for analogous single products with \(J^0\) or \(\chi\).

The symmetric operator acting by the two centered counts and taking expectation after multiplication by F sends
\[
        -\tfrac12\chi(x)\chi(y)(f(x)-f(y))(g(x)-g(y))
\]
to \(E[F(J^0(f)J^0(g)-J^0(fg)J^0(\chi))]\). This is an identity of smooth test functions after symmetrization, so all Laplacians in the count act on complete factors. For a count and a tensor the analogous difference has test
\(\chi(x)(f(x)-f(y))P(y)\), with the tensor applied at y.

Here are the partition details from D571 §3 adapted to the enlarged disk. Start at \(r_0=t^\epsilon\) and double to \(r_*\in(R/2,R]\). Take smooth partitions \(u_i^r\) on r disks with derivatives \(O_j(r^{-j})\) through five from nets as in §2, now using mesh \(r/2\). For \(K_0>20H\) put \(N_r(x,y)=\sum u_i^r(x)u_j^r(y)\) over centers within \(K_0 r\). Use
\[
       1=N_{r_0}+\sum_{r<r_*} N_{2r}(1-N_r)+(1-N_{r_*}),
\]
valid since \(N_{2r}=1\) on the support of \(N_r\). Expand complements using the remaining partition pairs. On the cutoff support there are \((R/r)^2 t^{o(1)}\) terms per scale. The centers are \(O(r)\) apart except at the last scale where the ratio of separation to r may be subpower, with still only \(t^{o(1)}\) terms. Except in the first term the centers have the separation of (6).

In each difference subtract the same value at the first center in both terms. This gains \((r/R)t^{o(1)}\) in the scale-r test bounds for each difference, since \(r^j R^{-j}\le r/R\) for positive derivative orders and the support distances give the zeroth order bound. For the tensor variable no derivatives are used. Thus the two-count difference costs at most
\[
                   t^{o(1)}(r_0^2+\log t)
\]
by (4) on the first scale and (6) on the other scales. The count and tensor difference costs at most
\[
             t^{o(1)}\left((R/r_0)^2(r_0/R)r_0^2
                       +\sum_{r\le r_*}(R/r)^2(r/R)r\right)
                      \le R r_0 t^{o(1)}
\]
by the last assertion of §2. Since \(\epsilon\) is arbitrarily small the two errors are respectively \(t^{o(1)}\) and \(R t^{o(1)}\).

To replace \(J^0(\chi)\) by \(M-EM\), split \(1-\chi\) through radius \(2Rt^\epsilon\) using an outer smooth cutoff equal to one through \(Rt^\epsilon\) and a partition into \(O(t^{2\epsilon})\) disks of radius R. Every resulting test in this difference is separated from each radius-R piece of the original tests as in (6). The same estimates cost at most \(t^{2\epsilon+o(1)}\) and \(R t^{2\epsilon+o(1)}\), respectively. The centered remainder with the complementary outer cutoff has negligible contribution by T8 (1) at time zero with gap scale \(Rt^\epsilon/2\), using \(\epsilon/2\) in the lower scale bound and \(\epsilon<1/12\). All inner observations are read within \(Rt^{o(1)}\) and the far count and height contribution outside \(Rt^\epsilon\) up to logarithmic enlargements by §2. With no second factor, T42 on each piece and the same remote estimate give \(|E[F(M-EM)]|\le t^{o(1)}\). Thus restoring the other count centerings costs at most the allowed errors by (4) and the single-factor bounds. This proves the last two lines of (2).
## 4. Local readings and the extra derivative

For \(D(x)\) or \(\delta(x)\) cut f near the observed ray x at radius \(10H r_0\) with a smooth cutoff at that scale. The near piece costs \(r_0 t^{o(1)}\) by (4) and the good geometry. Split the rest into dyadic annuli from this radius to \(O(L)\), using differences of successive cutoffs. At annulus radius b take a partition at scale \(\min(R,b/(100H))\), with at most \(t^{o(1)}\) pieces in all. Use e.g. \(\epsilon/2\) for the lower exponent if needed. The logarithmic neighborhood of x is now exterior to each count in T42. Apply T42 to F with the clipped exterior reading, which is logarithmically bounded there outside negligible failure. This gives \(t^{o(1)}\) in all. Sending the fixed loss \(\epsilon\) arbitrarily low proves the point assertions.

Use the identity on the good geometry
\[
           Z=\frac{\rho}{t}\int t\{1-(1+Y/t)^{-3}\}\,dA.
\]
Split this and its centering at radius \(Rt^\epsilon\) around the original center. The centered remote part paired with \(FJ(f)\) or \(F\mathcal U(P)\) costs negligibly by T8 as in §3. For the near part truncate \(Y/R\) between zero and a sufficiently large logarithmic power. The near reading has bound \(t^{2\epsilon+o(1)}\) and sensitivity of total mass at most \(3\rho R/t\) times the area of that disk in the variable \(Y/R\), hence \(O(t^{2\epsilon})\). These bounds apply also to the centered reading allowing a constant factor. By T42 with F times this clipped reading on each radius-R piece the count product costs \(t^{2\epsilon+o(1)}\). For the tensor product use (4) to get \(R t^{2\epsilon+o(1)}\). Removing clips and bad geometries costs negligibly. This completes (2) and gives
\[
                  |E[F\mathcal U(P)(Z-EZ)]|\le R t^{o(1)} .            \tag{7}
\]

## 5. Integrating at fixed charge

For \(T\le t\le2T\), the observation frozen at T has its input rescaled by \((T/t)^{2/3}\) on \(Y/R\), so the bounds persist with constant losses. All length scales are comparable as well. Denote the fixed-list derivative in \(\log t\) by a dot. The grand series gives for \(V=J(fg),\mathcal W(fP),\mathcal Q(fA)\)
\[
 \frac{d}{d\log t}E_t[F V]
    =2 E_t[F V(M-E_t M)]-a E_t[F V(Z-E_t Z)]+E_t[F\dot V].
\]
The factorial series dominates the differentiated terms on compact t intervals by polynomial bounds in the count at fixed T. The fixed half-ball convention and angular choices are unchanged on each list. The angular offsets scale as \(\sqrt t\), D as \(\sqrt t\), area and Y as t, and \(\Delta_S\) as \(1/t\). Hence as in D571 §5 and T572 (7),
\[
 \begin{split}
   \dot J(fg)&=-\rho\int fg\,dA-\tfrac{\rho}{4}\int Y\Delta_S(fg)\,dA,\\
   \dot{\mathcal W}(fP)&=2\mathcal W(fP)+c\int f\operatorname{tr}P\,dA,\\
   \dot{\mathcal Q}(fA)&=\tfrac52\mathcal Q(fA)
                  -c\int f(\operatorname{tr}_{12} A)\cdot D\,dA .
 \end{split}
\]
Insert (2) and (7). Endpoint expectations and the remaining single-factor terms are \(T^{o(1)}\) for the count by (2) and \(T^{1/3+o(1)}\) for the tensors by (4) and partitioning. This proves (3). Changing the centering in the tensor products there costs at most \(T^{1/3+o(1)}\) even pointwise, by the mean estimate following (4), the area and slope bounds and (4) on the count. We have taken no derivative of this changed centering.

Finally for varying observations use the argument of N666 §3. On each open interval choose an interior base point. Express the observation in terms of its base value and the oriented integral of its derivative on that fixed-list input. At a fixed parameter of differentiation the derivative itself is a frozen observation satisfying (1). Split at the base point, interchange the two integrations and apply (3) on the resulting subintervals for each fixed observation. Fubini follows from the uniform bounds and polynomial moments, and the total cost retains the stated bounds on summing over the subpower partition. No derivative of a distributional limit has been used.
