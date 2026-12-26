# TRANSFER T63 · Joint analytic extraction and density control for the hull

26 December 2026. A change of Poisson intensity transports the one-variable pressure to the joint pressure. A separate density estimate makes the exceptional cases in the volume Fourier bound harmless even at a prescribed value of the volume. It uses a common radial contraction that preserves the vertex count.

## 1. Statement

Use uniform volume probability inside the unit ball in fixed dimension \(d\ge2\), with N iid positions or Poisson input of mean N. Put
\[
  p=(d+1)/(d-1),\quad T=N^{1/p},\quad S=N/T,\quad
  \eta=1/S,\quad D=N(1-U),\quad
  K(z,b)=\log E e^{z V+bD}
\]
where V is the vertex count and U the volume fraction, both zero for the empty list. Use \(F_N(z,w)\) for the one-variable Poisson log transform at z under mean \(Ne^w\) as in T54. Define the following analytic function on a sufficiently small fixed polydisk about zero,
\[
   \rho=\log(e^w-b),\qquad
   Q(z,b,w)=F_N(z+w-\rho,\rho) .                                       \tag{1}
\]
Use the logarithm branch through zero. Then in the Poisson law \(K(z,b)=Q(z,b,0)\), and in the iid law the full T54 (3)–(4) input extraction formula holds with \(F_N(z,w)\) replaced by \(Q(z,b,w)\), solving the w saddle at fixed z,b. In both models K is holomorphic on smaller fixed polydisks with \(|K|\le CT\), and T53 evaluates the required Poisson derivatives there using only the finite patch. In particular at integer N and rational arguments of bit length polynomial in \(\log N\), K and any fixed partial derivatives can be computed to absolute error \(O_J(N^{-J})\) for any fixed J with \(\exp((\log N)^{O_d(1)})\) deterministic bit cost. This is an asymptotic complexity statement.

Let \(\Lambda,C\) be the functions in T57. Put \(u=1-b,\ h=z-\log u,\ \gamma=(d-3)/(d+1)\), and define
\[
 \begin{split}
 \Psi(z,b)&=u^{1/p}\Lambda(h),\\
 B_{\rm P}(z,b)&=u^\gamma C(h),\\
 B_{\rm i}(z,b)&=B_{\rm P}(z,b)
         -\frac12 u^{2/p-2}\big(\Lambda(h)/p-b\Lambda'(h)\big)^2 .
 \end{split}
\]
For small real z,b, uniformly on fixed smaller intervals with B for the chosen law,
\[
    \boxed{\quad K(z,b)/T
      =\Psi(z,b)+\eta B(z,b)
                 +O(\eta^{1+\alpha}(\log S)^A),\quad
         \alpha=\min(1,(d-1)/2).\quad}                                 \tag{2}
\]
The bound holds after any fixed number of real partial derivatives, allowing a larger fixed A. The Hessian of \(\Psi\) is positive definite near zero. In particular if \(\mu=\Lambda'(0)\) and \(v=\Lambda''(0)\), then
\[
 \nabla\Psi(0,0)=(\mu,\mu),\quad
 \nabla^2\Psi(0,0)=
    \begin{pmatrix}
       v & v-\mu/p\\
       v-\mu/p & v+(1-2/p)\mu
    \end{pmatrix},
      \qquad v>\mu/p^2 .                                               \tag{3}
\]

Here is the density assertion. Take any compact subset of real \(t\in\mathbb R,\ b<1\). Use \(P_{t,b}\) and the event G in T59 with a common sufficiently small threshold for the robust version there as well. In either model \(P_{t,b}(V=k,D\in dh)\) has a continuous density on \(0<h<N\) for all integers k, using zero there if \(k\le d\). The good part, with \({\bf1}_G\), has continuous density by Fourier inversion. For large N the nonnegative difference satisfies
\[
      \sup_{0<h\le N/2}
          \sum_k\frac{P_{t,b}(G^c,V=k,D\in dh)}{dh}\le e^{-cT}         \tag{4}
\]
uniformly on the compact set, for the continuous versions there. There is no density claim at \(h=N\), which may carry an atom. The analytic extraction uses small complex arguments only. Inputs are T1 §2, T53 (3) and §4, T54 §2, T57 (1), and T59 (1)–(6) with its switch construction.

## 2. Joint change and input saddle

Write M for the count of Poisson input points. Under Poisson mean \(Ne^w\) the deficit is still scaled by N. The label identity T59 (4), with mean changed to \(Ne^w\), gives for real parameters with \(e^w>b\)
\[
     E_{\rm P} e^{zV+bD+wM}
           =e^{N(e^w-1)}
              E_{{\rm P},N(e^w-b)} e^{(z+w-\log(e^w-b))V}.             \tag{5}
\]
Indeed the vertex factor \((Ne^w)^j\) gains \(e^{zj}\) and the exponent \(-Ne^w(1-U)\) becomes \(-N(e^w-b)(1-U)\). This holds also for the empty list. Analytic continuation gives (1) near zero, since both sides of (5) after substitution of the Poisson series are analytic there and the log on the right is fixed by T54.

Use \(A(z,b,w)=N(e^w-1-w)+Q(z,b,w)\). The bounds on every fixed derivative of Q are \(O(T)\) by the analytic disks of T54. Thus \(A_w=0\) has a unique small solution \(w_*(z,b)=O(T/N)\) with \(w_*(0,0)=0\), by the same contraction \(\log(1-Q_w/N)\) as in T54. The input coefficient integral there uses the entire function \(e^{-Nw}E_{\rm P}e^{zV+bD+wM}\). We verify the remote arc estimate in this case. Set \(a=\Re w_*\). Under real Poisson mean \(Ne^a\), the absolute weight \(e^{2|z|V+2|b|D}\) has expectation at most \(e^{CT}\) for small arguments uniformly by T59 (1) at \(2|z|,2|b|e^{-a}\), since D uses N. Except for an exterior event of probability \(e^{-\Omega(N)}\), the hull of the points outside the half ball contains that half ball, by the finite cap net in T54. Then both V and D depend only on the exterior. The interior Poisson characteristic function has modulus
\[
                   \exp\{-Ne^a 2^{-d}(1-\cos(\phi+\Im w_*))\}
\]
on the arc \(w=w_*+i\phi\). Cauchy–Schwarz bounds the exceptional expectation by \(e^{-cN+CT}\). The remaining costs of the real shift and division by the central value are \(e^{O(T^2/N+T)}\). Thus the remote part is exponentially small relative to the center for any fixed sufficiently small cutoff in \(|\phi|\). Inside that cutoff the quadratic Gaussian and analytic expansion in T54 (6) use only the analytic derivative bounds just checked. This proves T54 (3)–(4) in the stated replacement, including the normalization at \(z=b=0\), arbitrary fixed orders, nonvanishing and derivative bounds on smaller complex disks. In particular for the iid sample,
\[
 K(z,b)=Q(z,b,0)-\frac{Q_w(z,b,0)^2}{2N}+O(T^3/N^2+T/N).             \tag{6}
\]

For the bit bound use T53 (3) and §4 to evaluate each needed derivative of \(F_N\) to arbitrarily high fixed inverse-power precision. Internal arguments involving exponentials and logarithms can be rounded to rational complex values to the same precision, increasing the selected exponent by any fixed amount, since the partial derivatives on slightly larger disks are \(O(T)\). The elementary functions near the given arguments have convergent power series with geometric or better truncation. Iterate the w contraction, rounding at each step, using \(O_J(\log N)\) iterations. Its Lipschitz bound is eventually below \(1/2\). At each fixed derivative order, implicit differentiation divides by \(A_{ww}=N+O(T)\). The corrections of T54 (4) use only fixed sums, products and divisions with polynomially bounded factors and denominators bounded away from zero, and logarithms near one. Thus the precision loss is at most a fixed power of N and the finite patch cost remains as stated.

Finally use T57 at the arguments in (1). In the Poisson case this immediately yields (2). The leading part of \(Q(z,b,w)/T\) is \((e^w-b)^{1/p}\Lambda(z+w-\log(e^w-b))\). Its w derivative at zero is \(u^{1/p-1}(\Lambda(h)/p-b\Lambda'(h))\). Substitute this with the \(O(\eta)\) derivative error from T57 into (6) to obtain the prescribed correction. The normalized error from (6) is \(O(\eta^2+1/N)\), covered in (2). All substitutions allow fixed real derivatives on smaller intervals. Strong convexity from T59 passes to the limit and gives a positive definite Hessian here. Direct differentiation gives (3) with determinant \(\mu v-\mu^2/p^2\), positive since \(\mu>0\).
## 3. Densities on a fixed radial family

Let M be the full input count, equal to N in the iid case. For \(M\ge d+1\), condition on M in the original law, and, as in T1 §2, write \(r=\max_i |X_i|^d\), \(W\) for the normalized hull volume fraction after dividing the list by \(r^{1/d}\). Here use all M positions. Before the vertex and volume tilt the conditional law of r given the normalized list has density \(M r^{M-1}\), since the individual radial dth powers are uniform. The count V depends only on the normalized list, and
\[
                               D=N(1-r W).
\]
At fixed list and \(0<h<N\) put \(r_h=(1-h/N)/W\). The unnormalized tilted density contribution at h is
\[
         e^{t V+b h}\,
             \frac{M r_h^{M-1}}{N W}\,{\bf1}_{0<r_h\le1},              \tag{7}
\]
taken to be zero for \(W=0\). To restrict to any event multiply by its indicator on the list rescaled by \(r_h^{1/d}\). Integrate over the original normalized lists and M, and divide by \(e^{K(t,b)}\). For \(M\le d\), D is N and gives no contribution on the indicated interval.

The full density at each count k is continuous on \(0<h<N\). To verify this, W has no positive atoms for \(M\ge d+1\). Given the direction and label of the maximum, the other normalized sites have independent uniform ball positions. Away from the null affine degeneracies the hull is simplicial and its volume on each fixed oriented facet list is a polynomial in the coordinates of the free sites, by coning from the maximum site. At any positive volume this polynomial is nonconstant: multiplying all free displacements from that site by a common scalar multiplies the volume polynomial by its dth power. Thus its positive level set is null, by the zero-set property of a nonzero polynomial, obtained by induction in the number of variables. There are finitely many lists at fixed M. This proves the non-atom assertion and hence continuity by dominated convergence in (7). Indeed on compact interior h intervals the contributing W are bounded below. For fixed N, bounds of the form \(C_N M e^{|t|M}\) are integrable also under the Poisson law. The argument applies to the density summed over k as well.

By T59 (3), the subprobability transform on G is integrable over one count period and the real volume frequency for large N. It gives the continuous good density at each integer k, and taking count frequency zero gives a continuous summed density. These can also be obtained by conditioning on the revealed caps as in T59 §5 and integrating the residual depths. The density of the complementary event on the open h interval may thus be taken as the nonnegative continuous difference. We bound it next.

## 4. A robust radial comparison on the bad event

Use G as in T59 with disjoint caps of height \(B/S\). Use \(G'\) at the same centers and threshold, requiring high choices and all other guard sites in fixed strictly smaller boxes, with no additional points up to height \((B+\Delta)/S\) for fixed \(\Delta>0\). T59 §4 allows these choices so both exceptional probabilities are \(e^{-\Omega(T)}\). For \(0\le v\le1\), contract every site by \(\exp(-v/(dN))\) about the origin. If the contracted configuration belongs to \(G'\), the original belongs to G for all large N. Indeed every scaled transverse coordinate used in testing the boxes changes by \(O(\sqrt S/N)\) and each scaled depth by \(O(S/N)=O(1/T)\). Thus the contracted smaller boxes come from the original boxes, and every original point within the tested cap remains in the enlarged cap. This proves the implication simultaneously for every center.

Take a normalized list contributing to (7) at \(0<h\le N/2\) for which the rescaled list is in \(G^c\). On the interval
\[
          r'=r_h e^{-v/N},\qquad 0\le v\le l_M=\min(1,N/M)
\]
the configuration belongs to \((G')^c\) and its V is unchanged. Its D lies between h and \(h+1\), since \(N r_h W(1-e^{-v/N})\le1\). After changing radial variable to v, its tilted mass element there is
\[
            e^{tV+bN(1-r'W)}\frac{M}{N}(r')^M\,dv .
\]
This is at least \(c\) times the density contribution (7) times \(dv\), since \(r_h W=1-h/N\ge1/2\) and \(e^{-v M/N}\ge e^{-1}\). Integrating and multiplying back by \(l_M^{-1}\le1+M/N\), then integrating the normalized lists and dividing by the partition function, bounds the total exceptional density by
\[
                  C E_{t,b}\big[(1+M/N){\bf1}_{(G')^c}\big].
\]
The right side is \(e^{-\Omega(T)}\) by T59 for \(M\le2N\). For larger M in the Poisson model use Hölder with a fixed factor \(q>1\) such that \(qb<1\) uniformly on the compact set. The tilted normalization costs at most \(e^{O(T)}\) by T59 (1) at both charges, and every fixed moment of \(1+M/N\) on \(M>2N\) in the original law costs \(e^{-\Omega(N)}\) by the Poisson exponential moment. This proves the density bound for the radial version, hence for the continuous summed difference by agreement almost everywhere. At each h the sum of any finite subset of nonnegative continuous count differences is bounded by the continuous total difference, again by the a.e. inequality and continuity. Increase the finite subsets to get (4). The same comparison implies equality of the count sum and the full continuous density on compact interior intervals, if needed, by domination from (7) for the tails of M. No inversion on an unrestricted infinite frequency range was used for the exceptional part.
