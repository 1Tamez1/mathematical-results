# TRANSFER T48 · The characteristic covariance at matched volume charges

26 December 2026. We prove the second comparison required for the constant in the proportional volume moment. The argument uses one projected count as multiplier of the height equation. The observation inverted in this equation is a centered signed height average, so its constant component is negligible. We retain the probability of the positive constraint through subtraction and divide only afterward.

## 1. Statement

Use the solid unit ball, \(v_{\rm ball}=4\pi/3,\ \rho=1/(4\pi),\ w=e/(v_{\rm ball}\,12\pi c_3)\) in the labelled convention. Use the successful grand law with count factorials at intensity \(w t^2\,dy\) against ordinary volume, hull K and weight \(\exp(-at(1-|K|/v_{\rm ball}))\), with \(q=1+a\) in a fixed compact interval \(I\subset(0,\infty)\). We may enlarge I to include 1 in its interior. In T33 notation take
\[
  f_{\rm cl}(x)=t(1-r_K(x)^3)/3,\qquad
  H_{\rm cl}(g)=\int f_{\rm cl}g\,d\sigma,\qquad
  J_{\rm cl}(g)=N(g)-t\int g\,d\sigma-\tfrac14 H_{\rm cl}(\Delta_1 g).
\]
Here r is radial value, with zero default for \(f_{\rm cl}\) on failure of half-ball inclusion, \(\sigma\) is area probability, \(\Delta_1\) the unit-sphere Laplacian with negative eigenvalues and N the sum over vertex directions, omitting null origins. For a fixed pole e put \(p(x)=1-e\cdot x\). Use
\[
 B(t,a)=\operatorname{Cov}_{t,a}
       (f_{\rm cl}(e),J_{\rm cl}(p)-\tfrac32(1+2a)H_{\rm cl}(p)).
\]

For some \(\gamma>0\), uniformly for \(q_1,q_2\in I,\ 1\le\tau\le2\) and \(T\le u\le v\le2T\),
\[
 \boxed{
 \left|\int_u^v
      \{q_1 B(q_1 x,q_1-1)-q_2 B(q_2\tau x,q_2-1)\}\frac{dx}{x}\right|
                                                   = O(T^{-\gamma}).
 }                                                                      \tag{1}
\]
Taking \(q_2=1\) gives the full second line of T33 (3), including variation of the second size at zero charge. This is a signed estimate without interval length division, in the scalar grand law only.

Use T5 (1)–(4) with §2, T6 (1)–(3), T16 (2)–(4), T17 (1) with §2, T33 (2)–(3), T35 (5), T36 (2) with §1, T43 (1)–(2),(10), T44 (2), T46 (4) and T47 (1)–(3). For the Gaussian input use CELL U382 §1, G383 (1)–(3), M384 (1), E385 (1), M401 (2), M587 (1),(5)–(6) with §§1–3, D659 §2 for the periodic upper tail, M661 (1)–(2) with §1, and the methods of H670 §§2–4 and H672 §§2–3. The Gaussian identity is used at real charges in its stated range. In particular we do not apply the conclusions of the physical comparison H670 to charged vertex laws.

## 2. A positive constraint and a common probability

Use the two experiments \(X=T,\tau T\) with \(q=q_1,q_2\), respectively. In each put
\[
 t=q s^2 X,\qquad 1\le s\le\sqrt2,\qquad R=t^{1/3},\quad
 L=s X^{1/3},\quad \lambda=L^3/t=s/q.
\]
Use the orthographic chart \(o(u)=(Lu/\sqrt t,\sqrt{1-L^2|u|^2/t})\) at e, the ordinary gauge height \(Y=t(G_K-1)\) with zero default, and \(h=Y\circ o/L\). Use \(J(f),H(f),C_q(f)\) of T47 for planar tests, in particular \(H(f)=\int Y f^*\,d\sigma\), \(C_q(f)=J(f)-\tfrac32(2q-1)H(f)\). The input here and below is the radial gauge height itself. Let \(\simeq\) have the signed meaning of T47 over arbitrary subintervals in \(ds/s\). Power errors are \(O(T^{-\gamma})\) for some \(\gamma>0\) allowed to decrease. Negligible errors are below every inverse polynomial. Subpower bounds allow each fixed positive power loss with corresponding onset along the common ranges.

Choose common parameters
\[
 S=\exp((\log T)^{2/3}),\qquad v_0=S^{-10},\qquad
 D=S^{1/10},\qquad J_*=S^{7/10000}.
\]
Thus \(D^{1/200}\le J_*\le D^{1/100}\). Use a fixed smooth radial cutoff \(\zeta\) equal to one on \(D_1\) and zero off \(D_2\), where \(D_b=\{|u|\le b\}\). Set
\[
       f(u)=\tfrac12|u|^2\zeta(u/S^{1/100}).
\]
Take \(P(z)=\int\pi(u)z(u)\,du\) for a fixed smooth real radial signed density \(\pi\) supported inside \(D_1\) with mass one and vanishing radial moments of orders two and four as in T36 §1. Take a deterministic \(S^{-10}\)-net in \(S\le|u|\le3S\) of size \(O(S^{22})\) in this annulus. Let \(G(z)\) be the product over this net of \(\theta(S^5 z(u))\), with fixed smooth \(0\le\theta\le1\) zero through 4 and one from 5. Write
\[
      A_s(h)=G(h/s),\qquad E_s(h)=\{\min_{D_S} h\ge s v_0\},
       \qquad p_{X,q}(s)=E[A_s(h){\bf1}_{E_s(h)}].
\]
The guard has bounds on every fixed derivative by products of deterministic sensitivities of subpower mass. On good lists h has logarithmic supremum and Lipschitz bounds on \(D_{4S+2}\), by the geometry of T5, T6, T16, T17 and the chart differential. Thus \(A_s(h)>0\) implies \(h\ge3 S^{-5}\) on the indicated annulus. The guard agrees up to negligible failure with an observation of vertices in the exterior of T36 (2). Indeed at each ray of the net all vertices of the incident face lie in this exterior by the logarithmic scaled face diameters. Their retention preserves the radial value upon adjoining the half ball and omitting the central points from a good list. This version uses only the restricted configuration.

For a common probability let \(\bar h_T\) be the height at zero charge and size T in the chart of T44 at \(L_*=T^{1/3}\), and put
\[
 h_s^0(u)=s^{-1/3}\bar h_T(s^{1/3}u),\qquad
                  p_T^0(s)=E[A_s(h_s^0){\bf1}_{E_s(h_s^0)}].
\]
Then uniformly
\[
     p_{X,q}(s)=p_T^0(s)+O(T^{-\gamma}),\qquad
     p_T^0(s)\ge1/2,\qquad \operatorname{Var}_{[1,\sqrt2]}p_T^0\le T^{o(1)},       \tag{2}
\]
where Var on this interval means total variation. To see the first assertion couple h and \(h_s^0\) by T44 (2) through their common rescaled stationary limit, as in T47 §4. The supremum distance on \(D_{4S+2}\) has a power small first moment. The guard costs just a subpower Lipschitz factor. For the indicator use Markov at a sufficiently small fixed inverse power, then T35 (5) for the minimum of \(\bar h_T\) on \(D_{s^{1/3}S}\) in that width about the corresponding threshold. For the lower bound, a failure of either factor to be one requires the reference height to fall below \(C S^{-5}\) in \(D_{4S}\). Cover this disk in angular coordinates by \(O(S^2)\) caps of scaled radius \(T^{1/3}/4\). The single-cap logarithmic bound in T35 (5) at level zero gives cost \(O(S^{-3}(\log T)^C)\) by nonnegativity. The cap minima can use the local frame at their centers and unit coefficients. Finally on each reference path the indicator is nonincreasing in s, since its disk expands and its threshold in reference units is \(s^{4/3}v_0\). The guard on that path has variation bounded by a subpower times the supremum and Lipschitz bounds of \(\bar h_T\) on the enlarged disk, which have logarithmically bounded first moments by good geometry and polynomial bounds otherwise. The product and then expectation give the variation assertion.
## 3. A Gaussian update with a centered height reading

Take \(a_0=3\rho/8,\ b_0=3\rho\). Fix the real radial nonzero-mass wave of M587 §1 with its normalization at \(a_0\), smooth kernel \(\chi\) supported in \(D_2\) of mass one and independent centered Gaussian noise \(G_l\) of covariance transform
\[
          \frac{1-\widehat\chi(l\xi)^2}{a_0|\xi|^4},
           \qquad \chi_l(u)=l^{-2}\chi(u/l).
\]
First allow any deterministic \(0<l\le S^{-20}\) with \(l^{-1}=T^{o(1)}\). For inputs z on \(D_{4S+2}\) extend by zero and put
\[
       V(z)=\chi_l*z+G_l-sv_0,\qquad
       \mathcal E(z)=\{0\le V(z)\le J_*\text{ throughout }D_S\}.
\]
The subtraction is just the chosen constant. The input identity M661 permits arbitrary real constant shifts. With \(h_*\) from U382 set
\[
     H_s^0(w)=\operatorname{clip}_{[-J_*\|\pi\|_1,J_*\|\pi\|_1]} P(w)
                                           -s^{-1/3}h_* ,
\quad
     M_{X,q}(s,l)=E[C_q(f)A_s(h){\bf1}_{\mathcal E(h)} H_s^0(V(h))].
\]
The clip is inactive on the constraint. We claim, writing the experiment on the right at \(\tau T\),
\[
                     M_{T,q_1}(s,l)\simeq M_{\tau T,q_2}(s,l).          \tag{3}
\]

Use M661 with its scale equal to D here, tested disk \(D_{2D}\), full disk \(D_S\), exterior weight one, charge \(b=b_0s\), field coefficient \(a_0\) and ceiling \(J_*\). The real parameters \(a_0,b_0s\) lie in \([1/100,1]\). To check the parameter hypotheses partition s into intervals centered at \(s_0\) of half length at most \(r/10\), with \(r\le1/10,\ b_0r J_*|D_{2D}|\le1/8\) and \(1/r=T^{o(1)}\). One may take equal intervals of length comparable to the indicated upper bound with a smaller absolute factor. Use the complex charge variable \(z'=b_0(s-s_0)\), disk of radius \(b_0r\), and the test \(H^0_{s_0+z'/b_0}\). This is Borel on paths, holomorphic in the parameter with the branch positive on positive reals, bounded by subpowers and supported on \(D_1\subset D_{D/2}\).

The one-sided periodic expectation of this test at the real charge b and period \(8D\) is negligible uniformly in s. Indeed the probability that the periodic maximum exceeds \(J_*\) is \(O(\exp(-cJ_*))\) by D659 §2. M384 (1) and Cauchy–Schwarz bound the error from clipping P by a negligible term. Translation invariance and mass one reduce the untruncated expectation of P to the periodic mean. Under \(w(u)\mapsto s^{-1/3}w(s^{1/3}u)\) the G383 (1)–(2) law of charge \(b_0\) and period \(8D s^{1/3}\) becomes that of charge b and period \(8D\). Indeed the Gaussian normalization scales by the ratio of periods, the exponential weight on the minimum is preserved and the independent vertical exponential has the corresponding scale. By M401 (2) at \(b_0\), E385 (1) and U382 §1 the resulting mean differs from \(s^{-1/3}h_*\) by \(O(\exp(-cD^{1/8}))\). Both this error and the M661 remainder with \(\exp(-D^{1/1000})\) dominate every inverse power of T in decay, since \(D=\exp((\log T)^{2/3}/10)\).

On each parameter interval M661 therefore gives common Borel tests \(U_{s,y}\), \(y\in D_{2D}\), of paths there, independent of the input, bounded by subpowers with s-derivative likewise by the holomorphic bound on the half disk. Write
\[
 \psi_y=\chi_l(\cdot-y),\qquad
 B_{s,y}(z)=E_G[{\bf1}_{\mathcal E(z)}U_{s,y}(V(z)|_{D_{2D}})],\qquad
 F_{s,y}(z)=A_s(z)B_{s,y}(z).
\]
Multiply the input identity by \(C_q(f)A_s(h)\) and take expectation. The guard has zero derivative along \(\psi_y\) since the support lies within \(D_{2D+2l}\). Consequently
\[
  M_{X,q}(s,l)=
    \int_{D_{2D}} E\left[C_q(f)
       \{ Z_{\psi_y}(h)F_{s,y}(h)-DF_{s,y}(h)[\psi_y]\}\right]\,dy
          +{\rm negl},                                                 \tag{4}
\]
with \(Z_\psi(h)=a_0\int h\Delta^2\psi+b_0s\int\psi\) of T47. The count coefficient has polynomial moments by T46 (4) and geometry, so the discarded absolute errors still cost negligibly. The derivative acts on the entire constrained update. Joint measurability and the bounds of M661 (2) justify the integrals.
## 4. Checking the tests in the paired equation

Here it is important to use the subpower inverse blur restriction. Use \(A=S/2,\ A'=4S+2\) in T47. The support and fixed derivative bounds of f and of \(\psi_y\) hold uniformly. We check the test requirements using the Hilbert space of shifts in M587 §2 as in H670 §2.

Define
\[
           T_l z=\int_{D_{2S}}\chi_l(\cdot-u)z(u)\,du .
\]
This gives the convolution on \(D_S\). Its shift norm is at most \(C l^{-3}\|z\|_{L^1(D_{2S})}\) by M587 §3. Choose a smooth cutoff g equal to one on \(D_S\) and vanishing outside \(D_{2S}\) by scaling a fixed function. Its shift norm is \(O(S l^{-2})\) by the lower bound in M587 (5), since the squared norm is bounded by a constant times \(l^{-4}\|g\|_2^2+\|\Delta g\|_2^2\). Thus the Gaussian path has mean shift \(T_l z-sv_0g\) on the observing region.

For global bounds replace \(T_l z\) in this shift by
\[
        \xi(\|T_l z\|^2/K_*^2)T_l z,\qquad K_*=S^{10}l^{-4}
\]
using shift norm and a fixed smooth function equal to one through one and zero from four. On a shift vector the modified map has each fixed derivative of order j bounded by \(C_j K_*^{1-j}\), including \(j=0\). For the varying input \(s z\) every occurrence of \(T_l z\) from differentiation in s is multiplied by a derivative supported on \(\|sT_l z\|\le2K_*\). Thus the same type of subpower bounds holds after one s-derivative and up to two profile derivatives, costing for each profile direction a subpower times its planar first norm. Indeed expectations of the bounded Borel path tests have continuous shift derivatives through order three, bounded by constants times the test bound and the product of the shift norms of the directions by M587 (6), applied at each mean. This applies also to the bounded parameter derivative of the path test on the indicated pieces wherever needed. The guard has the required atomic sensitivity estimates and is fixed on the varying input \(s z\). Hence the modified test satisfies T47 (1) with its varying hypotheses, by adding the planar and atomic sensitivities with a sufficiently large subpower factor.

On profiles bounded by any fixed logarithmic power the modification and the original map agree in a neighborhood for all sufficiently large T. For a profile with such supremum and Lipschitz bounds, nonnegative and zero at some point in \(D_{S/2}\), the convolution there is \(O(l(\log T)^C)=o(v_0)\). Thus the lower constraint requires a Gaussian at that point of size at least \(v_0/2\), with standard deviation \(O(l)\) by M587 (1). Its probability is negligible uniformly in the chosen profile. This is precisely the small-value requirement of T47. On good lists the modification has no effect, also for the first input derivative. Off good lists the original and modified observations and first derivatives have subpower bounds by the same shift estimates, and the remaining factors have polynomial moments. Therefore the change costs negligibly in (4).

Now apply T47 (3) and integrate over y. The bound after signed integration in s is uniform in y on each sequence of admissible data, since a failure would give a sequence of violating arguments with exponents tending to zero. The area and number of parameter pieces cost subpowers. One may choose the same output tests at both sizes on each piece by the independence in M661. This proves (3).

As in H672 §3, (3) then holds with a power error for some fixed \(0<\delta<1/6\) and \(l=T^{-\delta}\), uniformly in \(q_1,q_2,\tau\). Indeed if it failed for every \(\delta_j=1/(7+j)\), choose increasing \(T_j\) with an interval error greater than \(T_j^{-1/j}\) at \(l_j=T_j^{-\delta_j}\), insisting also on \(l_j\le S_j^{-20}\). The sequence has \(l_j^{-1}=T_j^{o(1)}\), contradicting (3) along it. This choice uses only the bound on the final expectations in (3). We make no claim that the tests of (4) satisfy the subpower hypotheses at a fixed positive exponent.
## 5. Removing the blur at a fixed level

Use that fixed exponent. Then \(1/R\le l\le t^{-\delta/2}\) at both sizes. The event defining \(\mathcal E(h)\) is a pair of threshold bits of T43 on the input \(V'=V(h)+sv_0=\chi_l*h+G_l\). The constraints are \(V'\ge sv_0\) and \(V'\le J_*+sv_0\) on \(D_S\). Also \(P(V(h))=P(V')-sv_0\). On the raw field h the upper constraint holds off negligible failures by good geometry. Take the radius parameter of T43 equal to \(4S\), so the guard \(A_s(h)\) itself has a deterministic sensitivity in the allowed profile domain, and f has support in its central tenth.

For the noise assumptions, \(G_l\) has law \(lG_1(\cdot/l)\). On each unit square the supremum of \(G_1\) has tail at most \(C\exp(-c b^2)\) above b for \(b\ge1\). This follows from the dyadic increment estimate in M587 §2 by imposing bounds \(b2^{-j/4}\) on the \(O(4^j)\) edges of mesh \(2^{-j}\), plus the bound b at a corner, then summing along nested paths and adjusting constants. A union bound over polynomially many unit squares in the rescaled region gives \(\sup|G_l|\le l(\log T)^2\) off negligible exceptions and polynomial moments of all fixed orders. The noise is independent.

Apply T43 (10) with \(c=sv_0+s^{-1/3}h_*\), both threshold bits and multiplier \(A_s(h)\). It gives for the part \(J(f)\) of the expectation an error \(O(l^{2/3}T^{o(1)})\) when replacing \(V'\) by h. For the \(H(f)\) term it suffices to use absolute bounds. In fact on good profiles and noises, \(\|V'-h\|_{\infty,D_S}\le l(\log T)^C\) by the integral and support of \(\chi\) and the Lipschitz bound, and \(H(f)\) is subpower there. The change of the lower bit requires the minimum of h in this width about \(s v_0\), of probability at most \(lT^{o(1)}\) by T35 (5). To apply that result rescale coordinates and height by \(L/R\), bounded above and below, using \(h=(R/L)h_R((L/R)\cdot)\). The upper bit and clipping introduce no further error off negligible exceptions. All exceptional errors cost negligibly by polynomial moments. It follows that
\[
  M_{X,q}(s,l)=E\left[C_q(f)A_s(h){\bf1}_{E_s(h)}
                      (P(h)-s v_0-s^{-1/3}h_*)\right]+O(T^{-\gamma}).   \tag{5}
\]

## 6. The original covariance

In T36 (2) use level \(s v_0\le S^{-5}\), the guard above, P and the angular test
\[
                 g(o(u))=(1-e\cdot o(u))\zeta(u/S^{1/100}).
\]
Its height centering is \(h_*(t/q)^{1/3}/L=s^{-1/3}h_*\). The sequence S meets both growth requirements, and §2 verifies the exterior and annular conditions for the minimum version of that identity. In the chart,
\[
                 L g=\lambda f+O(T^{o(1)}/L)
\]
through five planar derivatives by expanding \(L(1-\sqrt{1-\lambda|u|^2/L})\) on the indicated support. This substitution in the left hand side of T36 (2) costs a power even for the unnormalized count. Indeed apply T43 (2), first line, to L times the remainder as an angular test and take the raw lower threshold with the guard times the height reading clipped at a sufficiently large subpower. The deterministic sensitivity and support conditions hold as in §5. Restore \(1/L\) and remove the clip by the geometry. For \(H\) the same precision follows immediately from its absolute bound. Using (5) now gives
\[
       M_{X,q}(s,l)=\frac{q}{s} p_{X,q}(s) B(q s^2 X,q-1)
                                             +O(T^{-\gamma}).           \tag{6}
\]
The covariance on the right is the original global covariance using the radial clock by T36, with no change of centering.

By T33 (2), \(B(t,a)=t^{o(1)}\), so (2) permits replacement of \(p_{X,q}(s)\) by the common \(p_T^0(s)\) with a power error. Subtract the two relations (6) using (3). The factor \(s/p_T^0(s)\) has subpower supremum and total variation by (2). Integration by parts on every subinterval thus removes the common factor \(p_T^0(s)/s\) at a power cost. Equivalently a function of bounded variation integrates against an absolutely continuous signed primitive with cost bounded by the supremum of its interval increments times the sum of the sup norm and variation. Finally \(x=s^2 T\) gives \(dx/x=2ds/s\) and proves (1).
