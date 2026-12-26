# TRANSFER T64 · Relative joint tails of the number of vertices and missing volume

26 December 2026. A mixed lattice and continuous saddle gives a common relative expansion for the joint density, exact-count volume tails, one-sided quadrants and the volume marginal. The formula includes all transitions between tilted Gaussian and exponential overshoots. In dimensions two through four the equivalent uses only limiting functions, including the first correction of the pressure.

## 1. Sampling and observation conventions

Take volume-uniform positions in the solid unit ball in fixed dimension \(d\ge2\), with N iid positions or Poisson input of mean N. Write V for the vertex count and U the hull volume fraction, zero on the empty list. Put
\[
  p=(d+1)/(d-1),\qquad T=N^{1/p},\quad S=N/T,\quad
  \eta=1/S,\quad D=N(1-U),\qquad X=(V,D).
\]
Use \(K(\lambda)=\log E e^{\lambda\cdot X}\) and write \(\lambda=(t,b)\). Use \(\Psi,\mu\) and B from T63, with \(B=B_{\rm i}\) or \(B_{\rm P}\) for the chosen model. Fix targets \(a=(k,h)\) in the range
\[
                           |a/T-(\mu,\mu)|\le\delta                    \tag{1}
\]
for a sufficiently small fixed \(\delta>0\). There is a unique small real saddle \(\lambda\) solving \(\nabla K(\lambda)=a\). Set \(H=K''(\lambda)/T\), a uniformly positive definite matrix.

Choose an observation in each coordinate independently. We describe these by measures on displacements \(q=(j,r)\) from a. In the first coordinate use one of the following.

* Observing \(V=k\) means a unit mass at \(j=0\). Require integral k.
* Observing \(\varepsilon_1(V-k)\ge0\), \(\varepsilon_1=\pm1\), means counting measure on \(\varepsilon_1\mathbb Z_{\ge0}\). Require integral k and \(\varepsilon_1 t\ge0\).
* Leaving V free means counting measure on \(\mathbb Z-k\). Here k may be real and \(t=0\) is required.

In the second coordinate use the following conventions.

* Observing the density at \(D=h\) means unit mass at \(r=0\) in the displaced integral. It is the continuous density of T63 on \(0<h<N\), per unit D.
* Observing \(\varepsilon_2(D-h)\ge0\), \(\varepsilon_2=\pm1\), means Lebesgue measure on \(\varepsilon_2[0,\infty)\), requiring \(\varepsilon_2 b\ge0\).
* Leaving D free means Lebesgue measure on the line and requires \(b=0\).

Write \(\nu\) for the product of the chosen measures. Write \(\mathcal P\) for the corresponding joint probability, or the density of the indicated subprobability when a density is specified. Any atom at \(D=N\) is included in probability observations where applicable. The formulas use infinite count sums and volume integrals with a Gaussian factor. They apply even where these extend outside the actual support.

## 2. Equivalents and higher orders

For positive definite H put
\[
           \phi_H(y)=\frac{\exp(-y^\top H^{-1}y/2)}
                                     {2\pi\sqrt{\det H}} .
\]
Under the sign and center conditions of §1, uniformly in (1),
\[
 \boxed{\quad
   \mathcal P=
        \frac{e^{K(\lambda)-\lambda\cdot a}}{T}
          \int e^{-\lambda\cdot q}\phi_H(q/\sqrt T)\,d\nu(q)
                      \big(1+O(T^{-1/2})\big).
 \quad}                                                               \tag{2}
\]
The relative error concerns the whole integral. For exact count and volume density this becomes
\[
             \frac{\Pr(V=k,D\in dh)}{dh}
                =\frac{e^{K(\lambda)-\lambda\cdot a}}
                           {2\pi\sqrt{\det K''(\lambda)}}
                              (1+O(T^{-1})).                           \tag{3}
\]
For \(V=k\) and a one-sided volume tail, put
\[
       \sigma^2=K_{tt}(\lambda),\qquad
       \tau^2=K_{bb}(\lambda)-K_{tb}(\lambda)^2/K_{tt}(\lambda),
       \qquad \mathcal B(s)=e^{s^2/2}\Phi(-s),
\]
where \(\Phi\) is the standard normal distribution function. Then
\[
        \Pr(V=k,\ \varepsilon_2(D-h)\ge0)
          =\frac{e^{K(\lambda)-\lambda\cdot a}}{\sqrt{2\pi}\sigma}
                   \mathcal B(|b|\tau)\big(1+O(T^{-1/2})\big).          \tag{4}
\]
These formulas give conditional volume densities and tails upon division by the mass of k, for which T55 applies. Under only \(V=k\), take \(t\) solving \(K_t(t,0)=k\), \(h=K_b(t,0)\), and \(\tau\) at \((t,0)\). Then the law of \((D-h)/\tau\) differs from a standard normal by \(O(T^{-1/2})\) in total variation, also with every fixed polynomial absolute weight.

For every fixed integer \(J\ge1\) the relative error in (2) becomes \(O_J(T^{-J})\) by using the integrand
\[
       e^{-\lambda\cdot q}\phi_H(q/\sqrt T)
                \sum_{l=0}^{2J-1} T^{-l/2} Q_l(q/\sqrt T)              \tag{5}
\]
instead. The polynomials are specified in §3. They use the actual finite derivatives of K. For a probability observation, the conditional distribution of the displacements under that observation differs in total variation by \(O(T^{-1/2})\) from the normalized leading integrand in (2) against \(\nu\). This estimate holds in the total absolute difference weighted by \((1+|q|/\sqrt T)^A\) for every fixed \(A\ge0\).

In **dimensions 2, 3 and 4** there is a second form of (2) using only limiting functions. Solve \(\nabla\Psi(\lambda_0)=a/T\) near zero and put \(H_0=\Psi''(\lambda_0)\), \(J_0=\lambda_0\cdot(a/T)-\Psi(\lambda_0)\). Use the sign and zero-coordinate rules of §1 for \(\lambda_0\) in this form, even when they differ from those for the finite saddle. Then
\[
 \boxed{\quad
     \mathcal P\sim \frac{\exp(-T J_0+T\eta B(\lambda_0))}{T}
            \int e^{-\lambda_0\cdot q}\phi_{H_0}(q/\sqrt T)\,d\nu(q).
 \quad}                                                               \tag{6}
\]
The exponent \(J_0\) is the full rate J of T60 at the actual target \(a/T\). Formula (6) is uniform under (1), with \(\delta\) sufficiently small.

Use T63 (1)–(4) including its density versions, T59 (1)–(3) with the good event, T60 §3 for duality, and T55 for the count marginal and the one-dimensional comparison of Gaussian sums. No tail assertion is based only on a central limit theorem.

## 3. Mixed inversion

Write \(P_\lambda\) for the tilted probability by \(e^{\lambda\cdot X}\). By T63, on a fixed small complex neighborhood the analytic K has modulus at most \(CT\). On smaller real neighborhoods all fixed derivatives are \(O(T)\), \(\nabla K(0)/T\to(\mu,\mu)\), and \(K''/T\) is uniformly positive definite, by T59 or T63. For small fixed \(\delta\) this gives existence and uniqueness of the local saddles throughout (1). For example minimize \(K(\lambda)/T-\lambda\cdot a/T\) on a small closed ball about zero. The gradient at zero is small enough relative to the radius and the lower Hessian bound to force the minimum into the interior by the quadratic lower bound. The same applies to the limiting function.

Let \(f_\lambda(i,y)\) be the joint density per unit D at integer count i under that tilt, for \(0<y<N\). At \(0<h+r\le N/2\) and \(k+j\) integral put \(x=q/\sqrt T\). Uniformly for these displacements and each fixed integer \(L\ge0\) we claim
\[
   T f_\lambda(k+j,h+r)=
       \phi_H(x)\sum_{l=0}^{L} T^{-l/2} Q_l(x)
                                      +O_L(T^{-(L+1)/2}).              \tag{7}
\]
For a two-component indeterminate w define
\[
       P_l(w)=[v^l]\exp\left(
            \sum_{n\ge3}\frac{K^{(n)}(\lambda)[w,\ldots,w]}{T n!}
                                                          v^{n-2}\right),
   \qquad Q_l(x)=\phi_H(x)^{-1} P_l(-\nabla_x)\phi_H(x).
\]
These are polynomials with uniformly bounded coefficients at each fixed order. They have parity l and \(Q_0=1\).

Indeed invert first on the good event G of T59, using one period for the count and the entire line in the D frequency. For \(|s|\ge 2C\) the integral is exponentially small by T59 (3), taking C sufficiently large. On the bounded frequency rectangle the good transform differs from the full transform by \(e^{-\Omega(T)}\). T59 (2) then bounds the integral outside frequencies of norm \(\log T/\sqrt T\) by a quantity smaller than every inverse power. The error in the original density from the complement of G is \(e^{-\Omega(T)}\) by T63 (4). These estimates also cover the prefactor T in (7).

On the remaining disk rescale frequency to \(y/\sqrt T\). The centered characteristic function at the saddle is
\[
   e^{-y^\top H y/2}
      \exp\left(\sum_{n\ge3}\frac{K^{(n)}(\lambda)[iy,\ldots,iy]}{T n!}
                                                    T^{-(n-2)/2}\right).
\]
In the second exponential insert v for \(T^{-1/2}\). On \(|v|\le c(1+|y|)^{-3}\) it is uniformly bounded by the analytic estimates on K. Truncating in v after degree L at the desired argument costs \(O_L(T^{-(L+1)/2}(1+|y|)^{3(L+1)})\) on \(|y|\le\log T\). Integrate against the Gaussian and the phase of modulus one. Extending the finite Gaussian terms to the plane gives the displayed differential polynomials by Fourier inversion. This proves (7), with the factor T from the frequency Jacobian. Count phases are centered at the real k even if k is nonintegral in a free-count observation.
## 4. Relative estimates under integration

We need control away from the central region even for volume density observations. For any tilt in a smaller real neighborhood, \(f_\lambda(i,y)\le C/T\) for all integers i and \(0<y\le N/2\), by the good-event inversion bounds in §3 and the exceptional density estimate, with the center always taken to be the gradient at that tilt. By continuity the density change of measure holds pointwise there. Thus for \(\nabla K(\lambda)=a\) one has
\[
           f_\lambda(k+j,h+r)
            \le \frac C T\exp(-c\min(|q|^2/T,|q|)).                    \tag{8}
\]
To see this compare with the density at \(\lambda+\xi\) for \(\xi\) pointing along q with norm \(c_1\min(|q|/T,1)\). The ratio on converting back is the exponential of
\(K(\lambda+\xi)-K(\lambda)-\xi\cdot(a+q)\).
The uniform Hessian upper bound and small \(c_1\) give (8). Zero densities satisfy the same inequality directly. For probability observations including \(D>N/2\), the entire contribution there under \(P_\lambda\) is \(e^{-\Omega(N)}\) by a small extra positive D tilt and the \(O(T)\) log bound. This remains true with fixed polynomial weights in the count and volume by a further small increase of both real parameters. It includes atoms. In particular any conditional density sums over the integer coordinate may be taken pointwise inside the half interval. For the unrestricted count the continuous density of D agrees with the sum, by (8) and local uniform convergence.

For the measure \(\nu\) of §1 set \(L_1=1\) for exact count, \(\sqrt T\) for free count, and \(1+\min(\sqrt T,1/|t|)\) for a one-sided count. Set \(L_2=1\) for exact density, \(\sqrt T\) for free volume, and \(\min(\sqrt T,1/|b|)\) for a one-sided volume. Use \(1/0=\infty\). Uniformly over these observations
\[
              \int e^{-\lambda\cdot q}\phi_H(q/\sqrt T)\,d\nu(q)
                                     \asymp L_1 L_2 .                   \tag{9}
\]
Indeed the Gaussian is bounded above and below by constant multiples of decoupled Gaussians of fixed positive shape. In the discrete one-sided coordinate use the geometric and Gaussian comparison of T55 (4), and in the continuous coordinate use its integral counterpart by integrating up to the stated minimum and comparing with the separate exponential and Gaussian integrals. The full shifted lattice has Gaussian sum comparable to \(\sqrt T\) uniformly in the shift by unit interval comparison. Any fixed polynomial absolute weight in \(q/\sqrt T\) preserves the upper bound by absorption into a wider Gaussian. This also holds with the extra factor \(\exp(C_0|q|/\sqrt T)\) for any fixed \(C_0\).

For (2) and (5) multiply (7) by \(e^{-\lambda\cdot q}\) and integrate over the part \(|q|\le\sqrt T\log T\). By (1) with \(\delta\) small this is in \(0<h+r\le N/2\) for large N. The corresponding measure, weighted by that exponential and any \((1+|q|/\sqrt T)^A\), is at most \(C_A L_1L_2(1+\log T)^{A+2}\) on this region by the same comparisons. Taking \(L=2J+1\) in (7) makes the integrated error \(O_J(L_1L_2 T^{-J})\) in the scaled density, with constants also depending on fixed A. Outside it the contributions are negligible to every algebraic order by (8), the Gaussian tail bounds and the preceding estimate for \(D>N/2\). Here \(\lambda\cdot q\ge0\) on the relevant displacements, so there is no amplification. The same estimates cover formal count terms outside the actual support, using zero true mass there. Drop the last two polynomial orders by (9). Multiplying by the common untilting factor gives (5) with relative error \(O_J(T^{-J})\), since the leading term has size \(L_1L_2\) before the common factors and all positive orders together are \(O(T^{-1/2}L_1L_2)\). The argument bounds the integral of the absolute error with each fixed polynomial weight. Thus after normalizing a probability observation it gives the stated total variation estimate, with atoms outside the half interval included among the errors.

The leading approximation is (2). Both coordinates fixed at zero displacement remove the odd terms by parity, giving (3). For (4) integrate the Gaussian on the specified vertical half-line through zero displacement in count. The Gaussian factor at the count center is \(1/(\sqrt{2\pi}\sigma)\), and the residual conditional Gaussian of variance \(\tau^2\) weighted by \(e^{-|b||r|}\) integrates there to \(\mathcal B(|b|\tau)\) by completing the square. For the conditional central statement choose the observations exact count and free D with \(b=0\). The leading law in D is exactly that Gaussian centered at h. Since \(\tau\asymp\sqrt T\), the weighted variation assertion applies in the indicated units.

## 5. Limiting functions at actual thresholds

In dimensions two through four, T63 (2) gives
\[
 \begin{split}
   |\lambda-\lambda_0|&=O(\eta),\qquad H=H_0+O(\eta),\\
   K(\lambda)-\lambda\cdot a
      &=-T J_0+T\eta B(\lambda_0)
                    +O(T\eta^2+T\eta^{1+\alpha}(\log S)^A).
 \end{split}                                                           \tag{10}
\]
Indeed evaluate the gradient at \(\lambda_0\), use the uniform lower bound on the Hessian to control the displacement, then use a quadratic estimate at the actual saddle. The error in the exponent tends to zero since \(T=S^{(d-1)/2}\) and \(\alpha=\min(1,(d-1)/2)\). The convexity and joint duality of T59–60 show that the unconstrained maximum defining the joint rate is attained at the indicated interior saddle, even if the global pressure has unproved differentiability elsewhere.

For the sign and zero conventions based on \(\lambda_0\), the finite untilting factor in §4 is at most \(\exp(-\lambda_0\cdot q+C\eta|q|)\). The extra growth is harmless since \(\eta\sqrt T=o(1)\). On the central region its logarithm relative to the limiting weight is \(O(\eta\sqrt T\log T)=o(1)\) in absolute value, and in (8) outside that region the extra exponent is absorbed by half the decay. For \(D>N/2\) the corresponding observation, when present, is a probability observation in the volume variable. The possible growth there is bounded by \(\exp(C\eta(|X|+|a|))\), absorbed by the same real exponential moment estimate used in §4. In comparing the Gaussian integrals, (9) with the limiting parameters bounds the relative change of the exponential by \(O(\eta\sqrt T)\) using \(|e^v-1|\le |v|e^{|v|}\). The relative change of the Gaussian contributes \(O(\eta)\) by the matrix derivative and a wider Gaussian. The same comparisons control the integrated polynomial corrections. These arguments also apply when a free coordinate is centered using the limiting gradient and its finite tilt is nonzero. This proves (6) in all cases. Neither (2) nor (6) invokes a probability density outside the interval on which T63 justifies inversion.
