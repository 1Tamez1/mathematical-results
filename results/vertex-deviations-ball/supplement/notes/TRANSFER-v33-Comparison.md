# TRANSFER T33 · Comparing volume weights at the same local scale

26 December 2026. Use the successful grand law in the solid three-ball with count factorials at activity \(t^2/d_*\) against normalized volume \(\mu\), \(d_*=12\pi c_3/e\) labelled. Use the scalar weight \(e^{-aZ}\), where K is the vertex hull, \(Z=t(1-\mu(K))\) and M the count. Here \(t>0\) is real and \(q=1+a\) is in a fixed compact interval \(I\subset(0,\infty)\) with 1 in its interior. All estimates allow enlarging this interval to another such compact interval where needed. Write \(E,\operatorname{Cov}\) at \((t,a)\), and let
\[
  \mathcal D(t,a)=EZ-3h_*(t/q)^{1/3},\qquad
  \ell=26/9-\alpha,\quad C=3(K_{\rm ht}-C_D)
\]
as in T29, writing \(K_{\rm ht}\) for its unweighted height constant K.

Use area probability \(\sigma\), unit-sphere Laplacian \(\Delta\) with negative eigenvalues, vertex direction \(\theta_y=y/|y|\) omitting null zero sites and
\[
 f(x)=t(1-r_K(x)^3)/3,\qquad
 H(g)=\int gf\,d\sigma,\quad N(g)=\sum_{y} g(\theta_y),\quad
 T(g)=\sum_{y}(1-|y|)g(\theta_y).
\]
Here r is radial value, with f taken zero unless K contains the half ball. Both sums are over vertices. Fix a deterministic pole o and put \(p(x)=1-o\cdot x\). Introduce the following quantities.
\[
 \begin{split}
 J(g)&=N(g)-t\int g\,d\sigma-\tfrac14 H(\Delta g),\\
 C_0(t,a)&=E[T(1)-Z/3],\\
 B(t,a)&=\operatorname{Cov}\big(f(o),J(p)-\tfrac32(1+2a)H(p)\big).
 \end{split}
\]
The count projection J uses the radial clock here. A tilde permits logarithmic powers. The comparison below needs a covariance of the unnormalized count, at a scale where its absolute size would be too large for a direct estimate.

## 1. Statements

Put \(t=qX\) for the comparison, so the scale \((t/q)^{1/3}=X^{1/3}\) is fixed as q varies. Then
\[
 \boxed{
 q\frac{d}{dq}\mathcal D(qX,q-1)
   =6 B(qX,q-1)-2(\partial_a C_0)(qX,q-1)+O_\epsilon(X^{-1/3+\epsilon}).
 }                                                                    \tag{1}
\]
The partial derivative on the right holds the first argument fixed. For every fixed \(j\ge0\), \(\epsilon>0\),
\[
 \boxed{\quad
   |\partial_a^j C_0(t,a)|+|\partial_a^j B(t,a)|
                           =O_{j,\epsilon}(t^\epsilon).
 \quad}                                                               \tag{2}
\]
In B one may replace p by \(p\chi\), with error smaller than any inverse power, where \(\chi\) equals one through scaled chord \(t^{1/3+\delta}\) from o and zero beyond twice that radius, for any fixed \(0<\delta<1/6\). Scaled chord is \(\sqrt t\) times unit chord. Use smooth cutoffs with polynomial derivative bounds, including the derivatives in \(J(p\chi)\).

Here are sufficient conditions for a constant-term formula. For a quantity depending on X let \(\simeq\) denote equality after signed integration in \(dX/X\) over arbitrary subintervals of \([S,2S]\), with a uniform error \(O(S^{-\gamma})\) for some \(\gamma>0\), without interval-length division. Suppose uniformly on I and \(1\le\tau\le2\) that
\[
 \boxed{
 \begin{split}
 C_0(qX,q-1)&\simeq C_0(X,0),\\
 q B(qX,q-1)&\simeq B(\tau X,0).
 \end{split}}                                                        \tag{3}
\]
Then the following unweighted limit exists,
\[
   \beta=6\lim_{S\to\infty}\frac1{\log 2}\int_S^{2S}B(X,0)\frac{dX}{X}
               -\frac89.
\]
With some \(\eta>0\), uniformly on I,
\[
 \boxed{
 \begin{split}
 \mathcal D(qX,q-1)&=\ell\log X+C+\beta(1-1/q)+O(X^{-\eta}),\\
 \log L_k(ka)&=-k^{1/3}g(a)-a(\ell\log k+C)
           +\ell(q\log q-q+1)-\beta(q-1-\log q)+O(|a|k^{-\eta}),
 \end{split}}                                                        \tag{4}
\]
where \(L_k\) is the hull volume moment conditional on all k points being vertices, \(a=q-1,\ g(a)=(9h_*/2)(q^{2/3}-1)\) as in T18. In particular at \(a=1\) if covered by (3), the last explicit constant besides \(-C\) is \(\ell(2\log 2-1)-\beta(1-\log 2)\). The comparison (3) is an extra hypothesis. Neither (4) at separated parameters nor its constant is an unconditional conclusion here.

Use T5 (1)–(4) with §2, T6 (1)–(3), T7 §5 for the projective conventions, T8 (1)–(2) at time zero with its localization argument, T16 (4) including the T6 extension, T17 (1) and §§2–4 including its extension of T8 and differentiated mean count, T18 (1) and T29 (1),(6),(8) and the grand depth formula of §1. The proof does not differentiate the signed estimates underlying the unweighted constants.

## 2. A projective identity on vertex lists

For a fixed t we can use a bounded version of the radial measurement defined on all hulls. Let \(l_K\) denote the one-dimensional length of \(K\cap[0,o]\) and take \(\widehat f=t(1-l_K^3)/3\). It agrees with \(f(o)\) on half-ball inclusion. The projective boost \(P_h\) in direction o has generator \(o-(o\cdot y)y\), Jacobian \((\cosh h+(o\cdot y)\sinh h)^{-4}\), and takes convex hulls to convex hulls. Along the diameter in direction o it acts by the corresponding increasing fractional linear map. The length after intersection with the positive half of that diameter is Lipschitz in h with an absolute constant for \(|h|\le1\), since the full intersection interval is mapped to the new intersection interval and its endpoints have bounded velocity. The empty intersection remains empty. Thus the difference quotients of \(\widehat f\) are bounded by \(O(t)\). On half-ball inclusion its velocity at zero equals \(-t r_K(o)^2(1-r_K(o)^2)\). The diameter endpoints and their clipped versions give a derivative almost surely also on failure, since an endpoint at zero has probability zero for nonempty random intersections. Equivalently a one-sided derivative suffices on failures.

Set
\[
        L_o=\sum_y o\cdot y - at\int_{\mathbb B\setminus K} o\cdot y\,d\mu(y).
\]
For the measure of the list \(P_h y\) expressed on the original positions the log derivative of the transformed density including the Jacobians is \(-4 L_o\). Indeed the deficit is the integral of the Jacobian on the original exterior. Differentiating the invariant integral by substitution, with the test at \(P_h K\), gives
\[
                  4\operatorname{Cov}(f(o),L_o)
                     =-2E f(o)+\widetilde O(t^{-1/3}).                 \tag{5}
\]
Here \(E L_o=0\) by symmetry. The test error on failures is negligible by T5, T16 and the polynomial moments. On good lists the error from the linear expansion of the velocity is \(O(f(o)^2/t)\). The series differentiations are justified by factorial domination on compact parameter neighborhoods.

At fixed X, variation in \(\log q\) of the list log weight including activity has derivative \(2M-(2q-1)Z\). This includes the variation in t inside Z. By rotation \(EZ/3=Ef(o)\) up to a negligible error. Using radial integration on inclusion, with the same negligible error also in derivatives by the score formula,
\[
 \tfrac13 q\frac{d}{dq}\mathcal D(qX,q-1)
     = E f(o)+\operatorname{Cov}(f(o),2M-(1+2a)Z)
     = \operatorname{Cov}(f(o),2M-(1+2a)Z-2L_o)
                         +\widetilde O(t^{-1/3}).                       \tag{6}
\]
Let \(c(x)=o\cdot x\) and \(D_r=t\int_{\mathbb B\setminus K}(1-|y|)c(\theta_y)d\mu(y)\). Since \(\Delta p=2c\), on half-ball inclusion
\[
 \begin{split}
 2M-(1+2a)Z-2L_o
   &=2N(p)+2T(c)-3H(1)-6aH(p)-2aD_r\\
   &=2t+2J(p)+2\big(T(c)-H(c)\big)-3(1+2a)H(p)-2aD_r .
 \end{split}                                                         \tag{7}
\]
In particular the coefficient \(1/4\) in the projected count here is fixed by cancellation of the angular height terms.
## 3. Local estimates and partial derivatives

We detail the scales needed in (7). Fix small \(\delta>0\), put \(r=t^{1/3+\delta}\), \(s=r/\sqrt t\). Take a smooth cutoff \(\chi\) as in §1 for this radius with unit-sphere derivative bound \(O(1/s)\). By T8 (1) at zero time, covariances of a local test about o and an exterior term beyond r are negligible. The test \(f(o)\), angular integrals of f on a region, and the radial term \(D_r\) restricted in angle can be read with only a negligible error from the corresponding vertex directions enlarged by \(r/10\). Indeed the hull with a half ball adjoined has the same radial reading there on good lists because all incident faces are retained by T5 or T16. The same applies to products and all fixed polynomial moment bounds. Thus one may localize \(J(p),H(p)\) in the covariance by replacing p with \(p\chi\), since all differences including derivatives of \(\chi\) are supported in the exterior. This also proves the cutoff assertion for any stated cutoff.

For \(T(p)-H(p)\) in a covariance use the same localization. Put \(w=p\chi\). On good lists
\[
  \|w\|_\infty=O(s^2),\quad \operatorname{Lip}(w)=O(s),\qquad
  \|f\|_\infty=\widetilde O(t^{1/3}),\quad
                    \operatorname{Lip}(f)=\widetilde O(\sqrt t).
\]
Here Lipschitz bounds are in unit chord. The last follows from the tangential gauge bound and the chain rule. At a vertex \(1-|y|=f(\theta_y)/t+\widetilde O(t^{-4/3})\). T6 gives an allocation of cells of area probability \(1/M\) and radius \(\widetilde O(1/\sqrt t)\). Comparing \(t^{-1}\sum_y(wf)(\theta_y)\) with \((M/t) H(w)\) costs \(\widetilde O(s^4)\). In fact the oscillation per cell is at most \(\widetilde O(s^2+s t^{1/3}/\sqrt t)=\widetilde O(s^2)\), and only area \(O(s^2)\) in an enlarged disk is used. There are \(O(t s^2)\) such vertices. The same error covers the clock replacement and the factor \(M/t=1+\widetilde O(t^{-1/2})\) by T17 (1) and T6. We get
\[
                   T(w)-H(w)=\widetilde O(s^4).
\]
On this disk the part of \(D_r\) with multiplier \(\chi\) costs \(\widetilde O(s^2 t^{-1/3})\) by radial integration in the shell. These bounds times the size of \(f(o)\) are \(\widetilde O(t^{-1/3+4\delta})\) or better. The remaining discrepancy obeys
\[
 \operatorname{Cov}\big(f(o),T(1)-H(1)\big)
                   =-\tfrac13\partial_a C_0(t,a)+{\rm negl}
\]
by isotropy and the partial derivative at fixed t. Since \(c=1-p\), insert these estimates into (7) and (6), and take \(\delta\) sufficiently small. This proves (1).

Here are details on retaining these errors with derivatives. A jth partial derivative in a of a covariance of list statistics at fixed t adds j copies of \(-Z\) to their joint cumulant, and similarly for an expectation. Replacing Z by \(3H(1)\) costs negligibly at every fixed order. Expand the j integrated variables in the cumulant by multilinearity. For any term with an observation at o and another integrated or vertex observation separated from it, only clusters at scaled distance \(O_j(t^{1/3+\delta})\) from o are needed, at negligible integrated error. One justification is to partition the sphere into cells of scaled diameter at most \(t^{1/3+\delta}/100\) using a maximal separated net, with the origin of the cap at o as an extra fixed location. For angular sums use the contributions in each cell. For an angular integral use the same partition. When some cell in the cumulant is farther than \(C_j t^{1/3+\delta}\) from o, a gap in the ordered distances separates the locations into two nonempty groups, with inner and outer radii separated by a fixed ratio and inner scale at least \(t^{1/3+\delta}\). Indeed use more than \(j+2\) disjoint annuli with successive radius ratio eight, starting at that scale, taking \(C_j\) large enough. A vacant annulus suffices after the stated small enlargements. T8 (1) factorizes every needed mixed moment with negligible error, so the joint cumulant is negligible by the moment partition formula and vanishing under independence of the groups. There are only polynomially many cells. This reasoning also permits insertion of smooth cutoffs equal to one up to \(C_j t^{1/3+\delta}\), and then supported inside twice this radius. In particular localization beyond a specified smaller power radius is obtained by starting with a smaller \(\delta\).

Each additional integrated f on these disks costs at most \(\widetilde O(t^{1/3}s^2)=\widetilde O(t^{2\delta})\) in each fixed norm. The preceding bounds therefore persist with \(O_\epsilon(t^{-1/3+\epsilon})\) errors by decreasing \(\delta\) for the desired order. For the velocity error of (5) use the local observation \(O(f(o)^2/t)\) and the same cluster estimate. In this application differentiate the identity *after* taking the projective derivative, using that its velocity at each nonexceptional list has no explicit a dependence. The expression for the error then involves this local velocity remainder and negligible exceptions. All terms supported on exceptional lists stay negligible by polynomial moments.

To bound \(\partial_a^j C_0\) for \(j\ge1\) use the cumulant with \(T(1)-H(1)\) and j integrated variables. Hold one of the f directions fixed and localize the other arguments around it as before. The same allocation estimate with w replaced by \(\chi\) yields \(\widetilde O(s^2)\) for \(T(\chi)-H(\chi)\). The held direction costs \(\widetilde O(t^{1/3})\), the remaining \(j-1\) integrated variables cost \(\widetilde O(t^{2\delta})\) each. Integrate the resulting bound over the held direction. For order zero use T6 (3). Finally the left side in (1), at \(t=qX\), is
\[
                (t\partial_t+q\partial_a)\mathcal D(t,a).
\]
All partial a derivatives of this expression at fixed t are subpower by T29 (6). The already proved bounds and the differentiated errors in the derivation of (1) now give (2).
## 4. Consequence of the paired tests

T29 (1) and the grand depth formula there give \(C_0(t,0)=-(4/9)\log t+C_D+O(t^{-\gamma_0})\) for some \(\gamma_0>0\). By the first line of (3), changing the integration variable \(t=qX\) for each fixed q gives
\[
           C_0(t,a)\simeq -\tfrac49\log(t/q)+C_D
\]
on dyadic t intervals. These changes of variable preserve a common power since q ranges over I. We can now interpolate **in a at fixed t interval**. The second partial derivative of the integrated discrepancy costs \(O_\epsilon(S^\epsilon)\) by (2). Uniform signed power error and a one-sided difference of step \(S^{-\gamma/2}\) with \(\epsilon<\gamma/4\) give a power error also at derivative order one, including endpoints. Returning to the original variable,
\[
                    (\partial_a C_0)(qX,q-1)\simeq\frac{4}{9q}.        \tag{11}
\]

For the second comparison, first set \(q=1\). Let
\[
             I_X(u,v)=\int_u^v B(Xy,0)\frac{dy}{y},
                       \qquad 1\le u\le v\le2 .
\]
Then \(\sup_{u,v}|I_{\tau X}(u,v)-I_X(u,v)|=O(X^{-\gamma})\). Sum along successive doublings and a final ratio in \([1,2]\) to compare any two sufficiently large scales, with power error in the smaller. We obtain a continuous uniform limit. Changing X to \(uX\) shows it is a function of \(v/u\). By additivity and continuity it is \(B_*\log(v/u)\) for a constant \(B_*\). This proves existence of \(\beta=6B_*-8/9\) and \(B(X,0)\simeq B_*\). By (1), (3) and (11),
\[
             q\frac{d}{dq}\mathcal D(qX,q-1)\simeq\frac{\beta}{q}.
\]
The same conclusion only needs a signed estimate \(B(X,0)\simeq B_*\) together with the comparison at \(\tau=1\). Integrate in q starting at one, keeping X fixed. The uniform signed bound permits interchanging the integrations. By T29 (1),
\[
      \mathcal D(qX,q-1)\simeq\ell\log X+C+\beta(1-1/q).
\]
Its discrepancy has log-X derivative \(O_\epsilon(X^\epsilon)\) by T29 (6). The short interval argument of that result gives the first line of (4), uniformly in q. Explicitly apply the signed estimate on \([X,X\exp(X^{-\gamma'/2})]\) for its power \(\gamma'>0\), divide by the logarithmic length and use the derivative bound with \(\epsilon<\gamma'/4\). Substitute \(X=k/q\) and integrate the first equality with \({\cal D}\) in T29 (8) in a, using T18 (1). The elementary integrals are \(\int_1^q\log u\,du=q\log q-q+1\) and \(\int_1^q(1-1/u)du=q-1-\log q\). This proves (4).

The unweighted constant can equivalently be described by a variance correction under (3). At fixed t, the proven first line of (4) has power error also after one a derivative, by interpolation with the second derivative bound of T29 (6) on a slightly shorter interval about 1. Thus
\[
             \operatorname{Var}_{t,0} Z=h_* t^{1/3}+\ell-\beta
                                                      +O(t^{-\eta'})
\]
for some \(\eta'>0\), since \(\partial_a E Z=-\operatorname{Var}Z\). This extra constant cannot simply be dropped when using the unweighted mean in a comparison derivative. At \(q=1\) the left side of (1) is \((X\partial_X+\partial_a)\mathcal D(X,0)\), and a signed size derivative alone only controls the first summand.
