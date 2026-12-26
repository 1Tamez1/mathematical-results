# TRANSFER T55 · Sharp lattice tails for vertices throughout a neighborhood of the mean

26 December 2026. A uniform relative expansion holds from the center to fixed small fractional deviations, for both input models in every fixed dimension. A single patch and a scalar input saddle suffice to evaluate it. The finite parameters, which include corrections to the limiting logarithm, matter in a relative equivalent.

## 1. Statements

Fix \(d\ge2\) and use volume-uniform positions in the solid unit ball. Write V for the number of vertices of N iid positions or of a Poisson sample of mean N. Let
\[
           T=N^{(d-1)/(d+1)},\qquad K(t)=\log E e^{t V},
           \qquad p_k=\Pr(V=k),\qquad
           \mu=\lim EV/T .
\]
Use the common \(\mu>0\) of T51. For all sufficiently large N there exists a range \(|k/T-\mu|\le\delta\) with \(\delta>0\) fixed depending only on d, where the following hold uniformly for actual integer counts k. Choose the unique small real t such that \(K'(t)=k\), and set
\[
              \sigma^2=K''(t),\qquad \kappa_j=K^{(j)}(t),\qquad
              B_k=\frac{\exp(K(t)-tk)}{\sqrt{2\pi}\sigma}.
\]
Thus \(\sigma\asymp\sqrt T\). One has
\[
 \boxed{\quad p_k=B_k\left(1+\frac{\kappa_4}{8\sigma^4}
                         -\frac{5\kappa_3^2}{24\sigma^6}
                         +O(T^{-2})\right).\quad}                       \tag{1}
\]
Let \(\varepsilon\in\{-1,1\}\) satisfy \(\varepsilon t\ge0\), either choice if \(t=0\). Then
\[
 \boxed{\begin{split}
 \Pr(\varepsilon(V-k)\ge0)&=B_k\sum_{j\ge0}
       \exp\left(-|t|j-\frac{j^2}{2\sigma^2}\right)
        \left(1+\frac{\kappa_3}{6\sigma^3}H_3(\varepsilon j/\sigma)\right)
                              \left(1+O(T^{-1})\right),\\
 H_3(x)&=x^3-3x .
 \end{split}}                                                          \tag{2}
\]
The relative error in (2) is for the sum as a whole. In particular for \(|t|\ge c>0\) the tail divided by \(p_k\) is \((1-e^{-|t|})^{-1}(1+O_c(T^{-1}))\). On the full interval the law of \(\varepsilon(V-k)\) conditioned on \(\varepsilon(V-k)\ge0\) is within \(O(T^{-1/2})\) in total variation of the distribution on nonnegative integers proportional to \(\exp(-|t|j-j^2/(2\sigma^2))\). This estimate remains valid in the sum of absolute mass differences weighted by \((1+j/\sigma)^a\) for any fixed \(a\ge0\).

All relative errors in (1)–(2) can be taken to \(O_J(T^{-J})\) for fixed positive integer J by the polynomials of §2. For integer N the approximations, including t and the other parameters to the needed accuracy, admit a deterministic evaluation with \(\exp((\log N)^{O_d(1)})\) bit cost using T53–54. Here the probability output may be an exponent paired with a mantissa, or a logarithm with absolute error \(O_J(T^{-J})\). No empirical count probabilities or precomputed values of K are needed.

Let \(\sigma_*^2=\Lambda''(0)>0\) for the limit in T51 and T54. A consequence for every \(b_N/\sqrt T\to\infty,\ b_N/T\to0\) is the moderate deviation principle for \((V-EV)/b_N\) with speed \(b_N^2/T\) and rate \(x^2/(2\sigma_*^2)\). The statements do not require a mean asymptotic with error below the fluctuation scale.

## 2. Fourier inversion on the tilted lattice

Write \(P_t\) for the probability tilt by \(e^{tV}\). By T54 (1)–(2) and the analytic bounds there, for all real t in a fixed small interval one has \(cT\le K''(t)\le CT\), \(|K^{(j)}(t)|\le C_j T\) at each fixed order, and \(K'(0)/T\to\mu\). A still smaller interval is mapped by \(K'/T\) over a fixed neighborhood of \(\mu\), giving the asserted saddle and uniqueness. We work well within these disks. For \(a\ge1\) set
\[
   P_a(x)=
       \sum_{\sum_{j\ge3}(j-2)n_j=a}
                   H_l(x)\prod_{j\ge3}
                   \frac{1}{n_j!}\left(\frac{\kappa_j}{j!\sigma^j}\right)^{n_j},
       \qquad l=\sum_{j\ge3} j n_j,\qquad P_0(x)=1 ,
\]
where the \(n_j\) are nonnegative integers and
\[
                   H_l(x)=(-1)^l e^{x^2/2}\frac{d^l}{dx^l}e^{-x^2/2}.
\]
The coefficient bound is \(O_a(T^{-a/2})\) and the parity of the polynomial is that of a. For every fixed \(A\ge0\) integral and every integer j one has the absolute estimate
\[
 \sigma P_t(V=k+j)=\frac{e^{-x^2/2}}{\sqrt{2\pi}}
                     \sum_{a=0}^A P_a(x)+ O_A(T^{-(A+1)/2}),
                           \qquad x=j/\sigma .                         \tag{3}
\]
Indeed use Fourier inversion in \(\theta=y/\sigma\) over one period about zero. T54 (2) gives an integrated bound smaller than every inverse power of T on \(\log T\le |y|\le\pi\sigma\). In the remaining range the exponent of the centered characteristic function is
\[
         -y^2/2+\sum_{j\ge3}
                       \frac{\kappa_j}{j!\sigma^j}(iy)^j .
\]
In the exponential of the sum after \(-y^2/2\), replace \(T^{-1/2}\) in each term of order \(T^{-(j-2)/2}\) by v, i.e. write the jth coefficient as \((\kappa_j/T)(\sqrt T/\sigma)^j v^{j-2}/j!\). This exponential is uniformly bounded on \(|v|\le c(1+|y|)^{-3}\) by the analytic bounds on K. Thus truncating through order A leaves \(O_A(T^{-(A+1)/2}(1+|y|)^{3(A+1)})\) on the restricted range. Integrate with the Gaussian and the phase \(e^{-iyx}\) of modulus one. Extending the finite terms to the real line has negligible error. Fourier inversion of \((iy)^l e^{-y^2/2}\) gives the displayed Hermite polynomials against the Gaussian. This proves (3). At \(j=0\) the odd polynomials vanish and \(H_4(0)=3,\ H_6(0)=-15\). Untilting at that point gives (1) using \(A=3\). For general J retain \(0\le a\le2J-1\) in (3) at zero.
## 3. Summing with a lattice tilt

Write \(s=|t|\), \(b_j=\exp(-s j-j^2/(2\sigma^2))\) for \(j\ge0\), and \(B=\sum b_j\). With \(1/0=+\infty\),
\[
             B\asymp 1+\min(\sigma,1/s),\qquad
           \sum_{j\ge0} b_j(1+j/\sigma)^a\le C_a B                    \tag{4}
\]
for every fixed \(a\ge0\). For the first bound sum up to the minimum for a lower bound and compare with the geometric or Gaussian sum for the upper bound. For the second absorb the polynomial into half the Gaussian and apply the first bound at \(\sqrt2\sigma\).

Under the tilted law the two-sided tail at relative distance j from k is bounded by
\[
           P_t(|V-k|\ge j)\le 2\exp(-c\min(j^2/T,j))
\]
by exponential Markov bounds with small parameters \(\pm c'\min(j/T,1)\) and the uniform second derivative bound. Thus even with a fixed polynomial weight the contribution of \(j>\sigma\log T\) is smaller than every inverse power of T, both for the tilted mass and its Gaussian expansions. For the retained range multiply (3) by \(\exp(-s j)\) at the lattice point \(k+\varepsilon j\), where \(\varepsilon\) is the sign in (2). The absolute error for the scaled masses, summed also with \((1+j/\sigma)^a\), is at most
\[
                  C_{a,A} T^{-(A+1)/2}(1+\log T)^{a+1} B
\]
by the geometric sum and (4). Use \(A=2J+1\) and drop terms of order \(2J,2J+1\) by their coefficient bounds and (4). Untilting gives
\[
 \Pr(\varepsilon(V-k)\ge0)=
     B_k\left(\sum_{j\ge0} b_j\sum_{a'=0}^{2J-1} P_{a'}(\varepsilon j/\sigma)
                                      + O_J(B T^{-J})\right).           \tag{5}
\]
The term \(a'=0\) is B and the remaining sum is \(O_J(B T^{-1/2})\), proving the relative claim and (2). The weighted absolute version of the argument after normalization gives the stated variation estimate, since the nonconstant terms have weighted size \(O_a(B T^{-1/2})\). When \(s\ge c>0\), replacing the Gaussian by one in the sum costs \(O_c(1/\sigma^2)\) absolutely by \(1-e^{-x}\le x\) for \(x\ge0\). The odd first correction has size \(O_c(1/T)\) after geometric summation since \(H_3(0)=0\), proving the ratio there.

For the moderate deviation assertion, at every real y the scaled log transform of the centered and rescaled count satisfies
\[
   \frac{T}{b_N^2}\left(K(y b_N/T)-(y b_N/T)EV\right)
                    \longrightarrow \tfrac12\sigma_*^2 y^2 .
\]
This follows from the second derivative limit and uniform third derivative bound. For completeness, exponential Markov bounds at all fixed y give exponential tightness by taking \(y=\pm1\), and the upper bound on closed sets by optimizing separately near each point of a compact interval and taking a finite cover. Under tilt \(t=y b_N/T\), the mean of the centered and rescaled variable tends to \(y\sigma_*^2\) by Taylor expansion and its variance is \(O(T/b_N^2)=o(1)\). Undo this tilt on any neighborhood of \(y\sigma_*^2\), with scaled exponent loss at most \(|y|\) times the radius beyond the optimized value. Shrinking the neighborhood gives the lower bound on open sets. This proves the claimed principle for both models.

## 4. Finite independent evaluation

We give details since a logarithmic pressure limit alone does not determine the factor \(B_k\). Use T53 (3) at \(R=\lceil\log_2(N+2)\rceil^2\). It evaluates \(F_N(z,w)\) and each fixed number of derivatives with arbitrary fixed inverse-power absolute precision on small disks at the stated bit cost. This suffices directly for the Poisson law. In the iid model first solve the w equation of T54 at each needed small real t, using the iteration of T54 §2 on a fixed disk. Its derivative in w is \(O(T/N)\) and eventually at most \(1/2\), so \(O_J(\log N)\) iterations with rounding and function error \(O_J(N^{-L})\) yield \(O_J(N^{-L})\) precision for any chosen fixed L, allowing the iteration constant to depend on L. All real logarithms in this step have arguments near one. Derivatives of the solution up to any fixed order follow by differentiating \(A_w(t,w_t)=0\), with highest derivative coefficient \(D\asymp N\). Use (3) and (4) of T54 through any required fixed order, including their differentiated estimates. The finite expressions use only a fixed number of algebraic operations at polynomially bounded sizes, divisions by D or quantities bounded away from zero, and logarithms near one. The error amplification in these expressions is at most polynomial in N at fixed orders. Choosing the internal accuracy and expansion order sufficiently high therefore gives K and the required derivatives to any prescribed fixed inverse-power accuracy.

To find t one can use bisection on a fixed small rational interval about zero containing all the saddles in its interior, shrinking the k range if necessary. A residual sign error no larger than the chosen uncertainty interval can be handled by returning that trial parameter once the absolute residual is within twice the uncertainty. The lower derivative bound \(K''\ge cT\) then bounds the parameter error. Otherwise the verified sign gives the correct side. Again \(O_J(\log N)\) steps suffice. The formulas and their error bounds are uniform on the smaller interval. Only existence of a sufficiently small fixed interval depending on d is needed for an asymptotic complexity bound. Equivalently, one may start the bracket search from zero with rational trial endpoints of successively doubled magnitude from \(1/N\) and compare the derivative against k. Choose the stated \(\delta\) so that either this search ends within the analytic interval on both sides or one can accept zero at the required residual tolerance.

Use (1), (5) with the requested orders, truncating sums at \(j\le \lceil T\rceil\) by their Gaussian tails. This requires at most polynomially many terms, each with fixed-order polynomials, exponentials and square roots. The latter can be evaluated by bounded precision Taylor expansion with argument reduction or bisection, and positive logarithms by rescaling to a compact interval and using a convergent log series there. The leading sums are bounded below by one and the relative correction is small. The common probability factor need enter only through \(K(t)-tk-\log(\sqrt{2\pi}\sigma)\), so polynomially small absolute errors in the exponent suffice even in a fixed fractional deviation. The compressed log and moment formulas have polynomial sensitivity in N, since their denominators stay separated from zero, j is at most \(\lceil T\rceil\) and all fixed derivatives used are \(O(T)\). The sign test at zero tilt may be ambiguous when the saddle is extremely close to zero. For a requested inclusive tail on a specified side one may compute the opposite strict tail at the neighboring integer and subtract from one if that is the rare side. The complementary inclusive probability in this case is bounded below by a positive constant by (3) at the central saddle, or by (3) at a nearest integer to the mean and a unit scaled interval of counts on the specified side. To detail the latter argument, use a nearest integer \(k_0\) to \(EV\) with saddle \(O(1/T)\), and a subinterval of distances \([\sqrt T,2\sqrt T]\) from it on the needed side. The change of measure there is \(1+O(T^{-1/2})\) and (3) gives a positive total lower bound. If a sign is within the uncertainty of zero, use (5) on the requested side with \(s=0\) and the approximate saddle. Indeed the true tilt then has magnitude \(O(N^{-L})\) for arbitrarily large fixed L, so the weights change by \(O(T N^{-L})\) on the retained indices. For the tail beyond them use the preceding tilted concentration estimate, which also absorbs a factor \(\exp(O(N^{-L}j))\) there. This procedure avoids any exact real comparison of the mean to an integer. It proves the asymptotic bit bound with polynomially many rational trials of polynomial logarithmic bit length. Neither the onset nor a practical small sample running time is claimed.
