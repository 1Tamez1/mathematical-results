# Power corrections for the Gaussian polygon

The manuscript makes its first correction conditional on a uniform expansion. This note gives a proposed derivation of the necessary remainder estimate in Section 4 for mathematical review. The computations in Section 6 check the constants only.

Use the notation of [the closed polygon calculation](closed-polygons.md). In particular $T=2\pi$, angular integration is normalized by $T$, and $\varepsilon=n^{-1/2}$.

## 1. Statement

Let $A=2e\pi^2$ and let $K_*$ be the infinite-product multiplier in (1) of [the closed polygon calculation](closed-polygons.md). Subject to the estimates below, for each fixed nonnegative integer m there are real constants $b_j$ independent of m, with $b_0=1$, such that

$$
P_n=K_*(A/n^2)^n\left(\sum_{j=0}^m b_j n^{-j}+O_m(n^{-m-1})\right).
$$

Here $P_n$ is the probability that n independent points from a common nonsingular planar Gaussian are in convex position. The result uses the exponential localization and the uniform integrability estimate (4) of [the closed polygon calculation](closed-polygons.md). In particular an expansion of the unweighted bridge alone does not suffice.

We use polynomial operations on the cubic term. Exponentiating that term on unconstrained Gaussian paths or using a second moment of the full likelihood could fail. We keep the original density slice and justify expanding smooth functions on a Fourier cutoff uniformly in the cutoff dimension. Section 5 gives an explicit one-dimensional integral formula for the first correction.

## 2. A periodic representation and a diagonal term

Write $\langle\cdot\rangle$ for normalized angular integration, angles denoted by $\theta$. Let $\delta_\alpha$ have integral one with this normalization. A label consists of uniform $\alpha$ and independent $x$ of density $4x e^{-2x}$, so $\mu_j=E x^j=(j+1)!/2^j$. The signed measures $C,L$ below are the finite empirical noises of [the closed polygon calculation](closed-polygons.md), in density notation relative to normalized integration. Use the periodic functions, for $0<t<2\pi$,

$$
K(t)=(\pi-t)\sin t-\tfrac12\cos t,\qquad Q(t)=\pi-t .
$$

At jumps use symmetric values. Then $Q'=\delta_0-1$, $K''+K=\delta_0-2\cos t$ with first harmonic zero, and $K'=(\pi-t)\cos t-\sin t/2$. This follows by the endpoint jumps and integration of the first harmonics. In the complex basis $e^{ikt}$ the coefficients of K are $1/(1-k^2)$ for $k\ne\pm1$ and zero otherwise.

Define the centered contribution Z of one label by

$$
X=x t_\alpha,\quad h=xK(\cdot-\alpha)-1,\quad
 v=xK'(\cdot-\alpha),\quad q=Q(\cdot-\alpha),\quad j=x^2-\mu_2 .
$$

Take their sum divided by $\sqrt n$, denoting its components by $(S,h,v,q,j)$ when there is no confusion. Write $c=q'$ so the empirical count noise is $c=C$. The closure variable is S. Introduce a free translation $a\in\mathbb R^2$ and write $H=h+a\cdot u,\ V=v+a\cdot t$. On $S=0$, $H''+H=L$, $H'=V$ and $Y=Hu+Vt$ is exactly the scaled winning-point fluctuation of [the closed polygon calculation](closed-polygons.md) with mid-values at atoms. Indeed its derivative is $tL$ in radians, and changing from the seam variable to a shifts planar Lebesgue measure by a translation for fixed labels. These definitions extend off closure with the first harmonic of L projected out.

Set

$$
F=-\langle H^2+V^2\rangle+2\langle Vq\rangle,\qquad
 G=-\langle c(H^2+V^2)\rangle,\qquad J=T^2/4.
$$

Then the exponent in the exact polygon integral is

$$
\log W=F+\varepsilon G-\varepsilon^2J\mu_2-\varepsilon^3J j .               \tag{E1}
$$

To see the last two terms, the squared lengths $|Y_-|^2, |Y_+|^2$ have equal sums over the jumps, since the sums of squared vertex norms are equal and the normal component does not jump. Their average at each jump is the squared midpoint length plus $T^2 x_i^2/(4n)$. The empirical mean of this last quantity is precisely $\varepsilon^2 J(\mu_2+\varepsilon j)$. The mixed term in (3) of [the closed polygon calculation](closed-polygons.md) is integrated by parts. The left, right and midpoint conventions cannot be exchanged in a cubic calculation without checking this identity.

For manipulations use Fourier partial sums of degree d for K and its derivative, and degree $2d$ for Q, $d\ge2$. Denote the resulting label by $Z_d$. Thus $q'$ acting on any product of two fields of degree d gives exactly the desired evaluation minus average per label. All kernels used for $h,v,q$ are uniformly bounded. For the sawtooth, split the sine series at the reciprocal distance to its nearest jump and use summation by parts after that index. The series for $K'$ differs from this one by an absolutely summable series. They converge everywhere with the stated symmetric values. Their $L^2$ translation moduli are $O(|r|^{1/2})$ uniformly by summing $O(\min(k^{-2},r^2))$.

## 3. Polynomial reduction

All subsequent estimates are for any prescribed fixed accuracy $O(n^{-B})$, with B arbitrarily large. Denote by $\nu_n$ integration in a and the fixed-count iid expectation with $\delta_0(S)$ inserted, exactly as in [the closed polygon calculation](closed-polygons.md). Put

$$
D=|a|^2+\langle h^2+v^2+q^2\rangle .
$$

Take a smooth cutoff $\chi$ equal to one on $[0,1]$ and zero on $[2,\infty)$, between zero and one, and use $\chi_M=\chi(D/(M\log n))$.

**Tail bounds.** Under the target law, outside the fixed good set of [the closed polygon calculation](closed-polygons.md) the mass is exponentially small. On it, (4) there and Hölder give a tail $O(e^{-cR^2})$ for $\sqrt D>R$. For details, $|a|$ is bounded by twice $\sup|Y|$ by first harmonic projection, so the same control applies to h and v. The primitive q has a uniform small exponential square moment in $L^2$ under the reference closure density. Split the labels into two comparable groups, bound the omitted group density by the Fourier estimate of [the closed polygon calculation](closed-polygons.md), and use Jensen in angle followed by the sub-Gaussian bound for a centered sum of bounded variables at a fixed angle. The latter follows from the power series for small parameter and boundedness for large parameter, or Hoeffding's inequality. In applying Hölder with (4), leave an integrable factor $e^{-c'|a|^2}$ in the reference integral. The change from seam to harmonic coordinates does not affect (4). The target normalization stays bounded and bounded below by the leading equivalent. Choose M large, so deleting $1-\chi_M$ costs $O(n^{-B})$ in the normalized integral.

All absolute moments of G and j under the reference density at fixed a are bounded by polynomials in $1+|a|$, uniformly in n and d, also for the untruncated fields. Indeed G is a sum of multilinear evaluations of at most three centered normalized sums, with kernels bounded by a fixed polynomial of their marks times $(1+|a|)^2$. For the density, first partition the labels into four groups of comparable size. Expand each G into a fixed number of terms each using at most three groups, then bound a power of the sum by the sum of corresponding powers with a fixed factor. For each term the fourth group supplies a bounded density on the scale S. In the remaining ordinary even moments each label occurring only once gives zero by separate centering in that slot (including the evaluation-minus-mean slot). Thus at most half as many distinct labels as slots remain, cancelling the normalization. This also proves the assertion for j. Hölder gives the other absolute moments. Finite small n can be omitted throughout asymptotic estimates.

On the support of the cutoff remove $|G|+|j|> n^{1/8}$ from the original target integral with error $O(n^{-B})$ by the same Hölder bound on the good set, and the just-proved arbitrary moments. Expand $\exp(\varepsilon G-\varepsilon^2J\mu_2-\varepsilon^3Jj)$ to a sufficiently high fixed order in $\varepsilon$ on the retained region. There its argument is $O(n^{-3/8})$. Since $e^F\le n^{C M}$ on the cutoff, the remainder costs $O(n^{-B})$ by taking the order high enough, allowing also the $O_M(\log n)$ area of the a disk. For example, Taylor in the scalar exponential to degree r leaves $O_r(n^{-3(r+1)/8})$, and all terms of resulting weight above r can also be dropped using the bound $O_r(n^{-3(r+1)/8})$ for each. Restore the removed large-polynomial region in the expanded terms by arbitrary moments and the polynomial bound on $e^F$. Hence it suffices to study finitely many expressions

$$
\int da\,E\left[\delta_0(S)e^F\chi_M P(G,j)\right]                         \tag{E2}
$$

for fixed polynomials P. This reduction was on the actual polygon, without assuming the truncated exponent controls the original one. In (E2) we may now take the limit of Fourier truncations by dominated convergence at each n, using bounded kernels and the moment bounds.

## 4. A density expansion uniform in Fourier dimension

We give details of the replacement argument to track errors in (E2). At finite d let $Z=Z_d$ and let W in this section denote a **centered Gaussian vector of the same covariance as Z**, including the S and j coordinates, with no density constraint imposed yet. For a test f, put

$$
\mathcal K_r f=\kappa_r(D) f ,
$$

where the constant-coefficient differential operator is obtained by the degree r cumulant of the random directional derivative $D_Z$. Equivalently $\log E e^{w D_Z}=\sum_r w^r\mathcal K_r/r!$ as a formal commuting series. In particular $\mathcal K_3=E D_Z^3$ and $\mathcal K_4=E D_Z^4-3(E D_Z^2)^2$. Put $f=e^F\chi_M P(G,j)$ in the variables just defined, with a fixed while differentiating. The expansion rule for (E2) is

$$
\int da\ E_W\left[
   \exp\left\{\sum_{r\ge3}{\varepsilon^{r-2}\over r!}\mathcal K_r\right\}
    \big[\delta_0(S) f\big](W)\right] .                                    \tag{E3}
$$

Here and below expand to finite order. Density derivatives are interpreted by first shifting W by the indicated vectors, enforcing the density at zero in the shifted variable, and differentiating the resulting scalar expectation at zero shift. The cutoff may be removed from **each coefficient**. To obtain an $O(n^{-B})$ error, we are free to expand far beyond order $2B$, remove the cutoff, then discard orders at least $2B$. The following proof explains why this procedure is legitimate.

### 4.1. Smooth the density only

Use $\psi_\sigma(S)$, the centered planar Gaussian density with standard deviation $\sigma=n^{-D_1}$, in place of the delta in (E2). For $D_1$ sufficiently large the error is $O(n^{-B})$ uniformly in d. Here is a justification independent of pointwise derivatives of the truncated kernels.

Expand P in labeled slots. There are at most a fixed number of distinguished labels per term and a polynomial in n number of terms, each bounded apart from $e^F\chi_M$ by a polynomial in the distinguished marks and $1+|a|$. At least two labels are unused for n large. Eliminate one unused label by the planar X coordinate, of density $p(z)=(2/\pi)e^{-2|z|}$. To evaluate the density-weighted expectation at S equal to y instead of zero, the eliminated value z changes by $w=\sqrt n\,y$, with Jacobian n. The factor $e^F\chi_M$ and its first derivative in the Hilbert norm of $(h,v,q)$ are bounded by $n^{C M+1}$ everywhere. At fixed remaining labels, the difference is bounded using $|p(z+w)-p(z)|$ and

$$
p(z)\|(h,v,q)(z+w)-(h,v,q)(z)\|_{L^2}.
$$

The integral in z of these two bounds is $O(|w|^{1/2})$ for $|w|\le1$. For the second, the angular change is bounded by $C\min(1,|w|/|z|)$, and the translation moduli from §2 apply with factor $1+|z|$, plus the radial change. For the first use integrability of the density gradient. The second unused label, with bounded planar density, supplies this z integration after taking the uniform derivative bound. For $|w|>1$ a uniform bound using both densities separately suffices. Integrating the remaining marks and a gives a modulus at most $C n^{C'} |y|^{1/2}$ with $C'$ finite and independent of d. This proves the claimed smoothing error. The same elimination makes the density convention unambiguous.

### 4.2. Remove large Fourier frequencies

Use Fourier inversion of $\psi_\sigma$ with multiplier $\exp(-\sigma^2|\lambda|^2/2)$ and measure $d\lambda/(2\pi)^2$. Fix $\gamma=1/16$. For $|\lambda|\ge n^\gamma$ the **unsmoothed characteristic expectation** with f is $O(n^{-R})$ for any fixed R uniformly in d and this entire region (with the a integration included). Expand P into distinguished labels as before. Among the remaining labels select $m_0=\lfloor n^{1-\gamma}\rfloor$. Taylor-expand only $e^F\chi_M$ in their normalized sum of Hilbert fields about the other fields. All fixed-order derivatives are bounded by $C_r n^{A_0}$, $A_0$ depending on M but independent of r, since powers of $\log n$ of any fixed degree can be bounded by $C_r n$. The order r remainder is at most that bound times the rth moment $O_r((m_0/n)^{r/2})$, by centering and the bounded moments of one field in the Hilbert norm. One may expand even powers of the squared norm into inner products to see the estimate. In every lower term at least $m_0-r$ labels occur only in the Fourier exponential, yielding the factor

$$
(1+|\lambda|^2/(4n))^{-3(m_0-r)/2}\le e^{-c n^\gamma}.
$$

All other factors are at most polynomial in n for fixed r. Increase r to cover the distinguished label count, derivative and area bounds and any R. The smoothing multiplier has integral $O(n^{2D_1})$, so the omitted frequencies cost $O(n^{-B})$.

### 4.3. Replace independent increments at small frequencies

For $|\lambda|\le n^\gamma$ write $f_\lambda=e^{i\lambda\cdot S} f$. We need the following derivative estimate. At a sum of independent empirical and Gaussian increments with squared scalar coefficients summing to at most a fixed constant, any fixed iterated derivative of order l in independent copies of these two types of directions, with repetitions allowed, has expected absolute value at most

$$
C_l n^{A_1}(1+|\lambda|)^l .                                              \tag{E4}
$$

This holds also when a bounded number of those same directions enter the evaluation point with bounded coefficients. The exponent $A_1$ can be taken independent of l, for fixed M and P, and includes the a integration. To prove it, derivatives of the cutoff quadratic exponential obey the bound in §4.2, with products of Hilbert norms of directions. The remaining factors are fixed products of multilinear kernels from §3, ordinary j slots and S components. Their absolute moments are bounded as before using even moments. For Gaussian entries, pair by the Gaussian moment formula and replace each covariance pair by two slots of one independent label, because W has exactly that covariance. Each resulting contraction involves only uniformly bounded angular kernels and polynomial mark factors, even at repeated labels. For a sum with general coefficients, singleton indices vanish, and $\sum_i |a_i|^r\le(\sum_i|a_i|^2)^{r/2}$ for $r\ge2$ bounds all remaining blocks. A finite number of direction copies may be separated from the sum before this argument. Cauchy–Schwarz handles products with norms. This proves (E4), also under independent mixtures of the increment types. No derivative in the raw norm of the density $q'$ is used.

For precision, let $\mathcal A,\mathcal B$ be the commuting operators of averaging translations by $\varepsilon Z,\varepsilon W$ respectively. Expand $(\mathcal B+v(\mathcal A-\mathcal B))^n$ at $v=0$ through order $r-1$, then set $v=1$. The order r integral remainder involves at most $n^r$ times r differences acting on a sum of independent mixed increments. Each difference annihilates translation Taylor terms through degree two, and thus by the integral remainders and (E4) the error on $f_\lambda$ at zero is at most

$$
C_r n^{A_1-r/2}(1+|\lambda|)^{3r}.
$$

Choose r large enough to beat $n^{-B}$ after the $O(n^{2\gamma})$ frequency volume. For each retained power i of the difference the other factor is Gaussian averaging at variance multiplier $1-i/n$. Expand each translation in the differences in $\varepsilon$ and this Gaussian averaging in $-i/n$ to sufficiently high fixed order. The latter Taylor coefficients use the heat operator $\tfrac12 E D_W^2$, by finite-dimensional Gaussian integration by parts on the support of the covariance. Remainders have (E4) bounds with a factor $n^{-1/2}(1+|\lambda|)$ per derivative, apart from $O_i(n^i)$ from the binomial factor. More explicitly, one can expand the finite linear combination of shifts in the i differences to total degree L with error $O_i(n^{A_1+i}[\varepsilon(1+|\lambda|)]^{L+1})$, then the variance factor to power L with error bounded the same way up to constants, since its expansion parameter has size $O_i(\varepsilon^2(1+|\lambda|)^2)$. This justifies taking the truncations arbitrarily far.

The coefficients of the resulting commuting polynomial agree with (E3) applied to $f_\lambda$ without delta. Indeed formally $\mathcal A^n=\exp(n\log\mathcal A)$, with the second cumulant giving Gaussian averaging and each higher cumulant the displayed factor. Equivalently expand $(1+(\mathcal A-\mathcal B)\mathcal B^{-1})^n\mathcal B^n$ in formal translations, where $\mathcal B^n$ is kept as actual Gaussian averaging. At power l of $\varepsilon$ the derivative order beyond Gaussian averaging is at most $3l$, since each difference starts in degree three and $n=\varepsilon^{-2}$. Thus taking r and L sufficiently large gives every required coefficient and makes all discarded high powers negligible by $1/2-3\gamma>0$. This computation uses no infinite differentiability of a limiting random density.

### 4.4. Undo smoothing and cutoffs on the coefficients

For any of these finitely many Gaussian terms, derivatives falling on the Fourier exponential supply a polynomial in $\lambda$. The remaining Fourier transform decays faster than any power with bounds $C_l n^{A_2}$ uniform in d, where $A_2$ is fixed independently of the number of integrations by parts. Indeed S is a nonsingular Gaussian of covariance $(3/4)I$. Regress on it. The fields h and v have no first harmonic and are independent of S. Only the first harmonic of q shifts under this regression, j has zero covariance with S, and the added deterministic directions are fixed smooth functions. Integration by parts in S against its Gaussian density now uses exactly the moment bounds of (E4), with extra polynomial factors in S. Thus one may restore the whole frequency integral and remove the smoothing multiplier with error $O(n^{-B})$ by choosing $D_1$ sufficiently large at the start, using $1-e^{-u}\le u$. The bound on $A_2$ depends on M and P, not on $D_1$ or on the large derivative orders. This proves the density derivative interpretation of (E3).

On the Gaussian density slice, the remaining cutoff can be removed with an error $O(n^{-B})$ by the original choice of sufficiently large M. Here are details ensuring no circular choice of high orders. At $S=0$, with a integrated, the Gaussian weight $e^F$ has a uniform margin

$$
\int da\ E_W[\delta_0(S)\exp((1+\eta)F+\eta D)]\le C                        \tag{E5}
$$

for some $\eta>0$ independent of d. For the finitely many low frequencies use the strict completed squares of [the closed polygon calculation](closed-polygons.md), including the free first harmonic. For $2\le k\le d$ the absolute F and D contributions are bounded by $C(l_k^2+c_k^2)/k^2$ in each real coordinate, writing $l_k,c_k$ for the original Gaussian marked and count coefficients. The remaining q modes through $2d$ cost only $C c_k^2/k^2$. Independence gives a uniformly bounded product on high frequencies. This proves (E5). Derivatives introduce only polynomials, with moments of every order under the untilted Gaussian slice times a Gaussian in a. This follows by the kernel argument of (E4), since conditioning removes a fixed first-harmonic component by linear regression. Hölder using (E5) and a small Gaussian factor for a gives a uniform $C_l e^{-c M\log n}$ bound on the discarded region, also when derivatives hit the cutoff. The constant c is independent of l and P, so M can indeed be chosen first. This also bounds each fixed uncut coefficient uniformly in d.

Finally pass to $d\to\infty$. One may use the same underlying Gaussian Fourier coordinates for all d. The quadratic forms converge by the summable high-frequency bounds. Polynomial kernels and their directional derivatives converge in every fixed finite moment before tilting. For clarity, form mixed even moments with possibly different cutoffs by the same Gaussian pair contractions, coupling the cutoffs by taking their projections from the same label for each pair. The resulting bounded angular kernels converge at every difference of angles, including coincidence by symmetry, with polynomial mark domination. For a count slot at a different cutoff from its two fields one must respect the degree of the product. In each factor G all its slots have the **same** cutoff, so the count label evaluates that product exactly. Regression directions are first harmonics. Expanding even powers of differences therefore gives convergence to zero. Hölder and (E5) finish the passage. This establishes (E3) to arbitrary algebraic accuracy for (E2).

Apply the rule to the successive polynomial coefficients of (E1). The coefficient of $\varepsilon^r$ in the nonquadratic exponential has parity $(-1)^r$ under joint sign reversal of all fields, j and a. The order l differential correction has parity $(-1)^l$ as well, and the centered Gaussian and the planar integral are symmetric. Odd total orders vanish. The leading term is (8) of [the closed polygon calculation](closed-polygons.md). This proves the asserted expansion.

## 5. The first correction as scalar integrals

The following formulas use midpoint values throughout, in particular for odd derivatives at the seam. Put

$$
D_k=k^4-3k^2+6,\qquad
 R(t)=\sum_{k\in\mathbb Z}{e^{ikt}\over D_k}.
$$

Thus $R''''+3R''+6R=\delta_0$, R is twice continuously differentiable, and $R'''(0+)=\pi$ by the jump and even symmetry. Use independent x,y of the mark law. For functions of one angle write $\langle\cdot\rangle$ as before, integrating any delta part by evaluation. Define

$$
\begin{split}
 B&=3R/2,\qquad C=R'',\qquad E=\delta_0-1/3-2R''-4R,\\
 H_x&=(3x-3)R+xR'',\qquad
 M_x=\delta_0-1+2x/3-2R''-4xR,\\
 Q_{xy}&=[xy-3(x+y)+3]R+[xy-x-y]R''-2xy/3+x+y-1,\\
 q_x&=Q_{xx}(0),\qquad L_x=-C(0)(x-1),\\
 U_x&=-\langle M_x(H_x^2+(H_x')^2)\rangle .
 \end{split}                                                              \tag{E6}
$$

The letters C,E,Q in (E6) denote kernels, distinct from the empirical count noise, the expectation operator $\mathbb E$, and the sawtooth in §2. In $U_x$ the atom has $(H'_x(0))^2=0$. Define

$$
V_G=C(0)^2+
 2\left\langle E\left(B^2+2(B')^2+(B'')^2\right)\right\rangle
 +4\left\langle B C^2+2B' C C'+B''(C')^2\right\rangle .
$$

Then the relative first correction is

$$
{\displaystyle
 b_1=-{3\pi^2\over2}+{V_G\over2}
 +\mathbb E[U_x+q_x L_x]
 +\tfrac12\operatorname{Var}(q_x)-\mathbb E\langle Q_{xy}^2\rangle
 +\mathbb E\left[q_x q_y\langle Q_{xy}\rangle+
                 \tfrac23\langle Q_{xy}^3\rangle\right].}                  \tag{E7}
$$

### Derivation

Use real orthonormal Fourier coordinates and add a deterministic shift whose marked and count components at one positive frequency are l and c. The first harmonic of the marked shift is retained in the closure constraint. For a total support coordinate h write $r=1-k^2$ and let z be the total count coordinate. Before the F weighting the negative log density up to a constant is

$$
(rh-l)^2-2(rh-l)(z-c)+\tfrac32(z-c)^2 .
$$

At $k=1$ the same formula uses $rh=0$ from closure and a free h from translation. Add $(1+k^2)h^2+2hz$. Completing the squares gives conditional variance $1/3$ for z at fixed h and conditional mean $-2k^2 h/3+c-2l/3$. The variance of h is $3/(2D_k)$, its mean is $[(3-k^2)l-3c]/D_k$, and the shift contributes

$$
{ (1-k^2)l^2-2(3-k^2)lc+3c^2\over D_k}
$$

to the log integral. At zero frequency c vanishes, h has variance $1/4$, mean $l/2$, and the shift log factor is $-l^2/2$. This includes the density factors from differentiating through closure.

For a shift by one label at angle zero the other-frequency inputs are its normalized Fourier coordinates, and the zero-mode input is $x-1$. Thus the shifted means of H, V and the count noise are $H_x,H_x',M_x$ respectively. The bilinear pairing of two shifts in the log factor is $Q_{xy}$ at their relative angle. In particular shifts by t and u times these two labels give the normalized integral
$\exp(q_x t^2+2Q_{xy}tu+q_y u^2)$. Under the centered tilted Gaussian law the covariance kernels of support with support, count with support and count with count are B, C and E. For instance the last has coefficient $1+(2k^2-4)/D_k$ at positive k and zero at k equal to zero.

Under one shift of size t, the expected G becomes $t L_x+t^3 U_x$. Indeed the variance terms multiplying the mean count integrate to zero, the mixed count-support covariance supplies $-2 C(0)\langle H_x\rangle$, and the count-derivative covariance at zero is zero. At zero shift $\mathbb E G^2=V_G$. To see this, the internal contractions in the two cubics leave the linear part $-2C(0)\langle H\rangle$, of variance $C(0)^2$. In the remaining pairings all contractions cross. Between $(H,V)$ at zero and at t the matrix is
$\left(\begin{smallmatrix} B&B'\\-B'&-B''\end{smallmatrix}\right)$.
The two ways of pairing the quadratic parts when both counts pair together give the term with E. The four ways in which each count pairs to the other quadratic give the last term of $V_G$, using the vectors $(C,C')$ and $(C,-C')$.

These kernel evaluations can first be done at cutoff d. Above d through $2d$ the count variance and the multiplier of a count shift are both one, with no corresponding support or mixed term. Thus the delta parts act exactly on products of degree at most $2d$. All ordinary factors converge with bounded partial sums, including the sine series for $R'''$. This point matters because taking the one-sided value before squaring $H'_x$ in the atom would double charge the squared jump.

At order $\varepsilon^2$ the direct exponential expansion gives $-J\mu_2+V_G/2$. Applying the third cumulant to the coefficient G extracts degree three in $e^{q_x t^2}(tL_x+t^3U_x)$. The fourth cumulant on the constant test gives the degree-four coefficient of $e^{q_x t^2}$ minus $3(2!)^2/4!$ times the bidegree $(2,2)$ coefficient of the two-shift exponential. The squared third cumulant gives half its bidegree $(3,3)$ coefficient. Averaging over the relative angle and marks gives exactly (E7).

## 6. Computer-assisted enclosures

I obtain the following outward bounds, with the printed intervals in certify.log giving additional digits:

$$
0.02233334122253040395217 < K_* < 0.02233334122253040395218,\qquad
 -7.438423588674245333205 < b_1 < -7.438423588674245333204 .
$$

In particular the first inverse-power term is nonzero and negative.

For the leading constant put $\alpha=(3+i\sqrt{15})/2$. Euler's sine product gives

$$
K_*={1\over\sqrt2\,T^2}
       \left|{\sin(\pi\sqrt\alpha)\over \pi\sqrt\alpha}\right|^{-2}.
$$

Indeed $\prod_{k\ge2}(1-1/k^2)^2=1/4$, while removing frequency one from the denominator divides its full product by $D_1=4$. The verifier sums the power series in $\alpha$ in the real basis $1,\alpha$ using $\alpha^2=3\alpha-6$. The squared norm is $a^2+3ab+6b^2$. The omitted magnitude is bounded using $|\pi\sqrt\alpha|<12$ and the scalar tail below. With computed partial norm below 100 and tail below one, the squared norm error is at most 201 times the tail.

For (E7) [the interval calculation](../verification/check_constants.py) uses the even ODE fundamental solutions centered at $\pi$, with initial pairs $(R,R'')=(1,0),(0,1)$ and zero odd derivatives. Their even derivatives of order $2j$ at the center are bounded by $5^j$ by the recurrence. Evaluate at $t=\pi+\pi s$, $0\le s\le1$, using degree 128 polynomials for each of the first four fields, including derivative zero. The omitted error for each is bounded by $27\sum_{k>128}12^k/k!\le54\cdot 12^{129}/129!$. Enlarge the constant interval coefficient by that amount. This is a pointwise enclosure, so the resulting interval polynomial is safe under products and termwise integration with nonnegative monomial moments. Determine the two multipliers by the conditions $R'(2\pi-)=0$, $R'''(2\pi-)=-\pi$. The determinant interval excludes zero. By reflection, integration over s is the angular mean for all the even products in (E7). Odd derivative mid-values in delta terms are inserted separately. Polynomial expectations over marks are evaluated at the nodes 0 through 4 with signed weights integrating the Lagrange basis against the exact moments. Degree four separately in each mark suffices. The script verifies those moments.

All numerical enclosures use the elementary integer interval operations of [the arithmetic routines](../verification/directed.py) with 210 digits after the decimal point. The Machin identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ uses 100 alternating terms and a one-term enclosure. The fixed precision is a convenience. Insufficient precision enlarges the bounds, and the script rejects a wide result. This computation is not kernel-verified, and its numerical correctness is separate from the probability proof.
