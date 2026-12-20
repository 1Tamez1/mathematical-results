# Note F20. Exact bounds up to the eight axes for one four-cube trial

## 1. Scope

For the generalized affine area in the original four-cube with zero volume coefficient, the conditional approach of Note [F16](F16-TrialContinuation.md), F19 requires simultaneous tests on one invariant trial. Here is a specific homogeneous function with a check of the singular end of those tests. The coefficients in §8 define the function on the entire punctured space. The estimates are local to the eight axis neighborhoods specified below. In particular we leave open positivity of the gauge Hessian everywhere, the remaining chart, pressure and coercivity estimates, existence of a stationary root in the prescribed enclosure and the global comparison for that root. There is no uniqueness conclusion here.

Use Note [F16](F16-TrialContinuation.md) (1)–(2) and §3, Note [F19](F19-TrialTolerances.md) (2)–(4) for notation. In a physical chart at one of the eight signed coordinate vectors write $`q(X)=q(n_{\rm pole}+X)`$, $`R=|X|,\ \theta=X/R,\ A=9/2,\ \lambda=A/2,\ H=D^2q,\ \widehat H=R^{2-A}H`$. Put $`S=2^{-24}`$. Let $`\mathcal D`$ in each chart be $`0<s\le S`$ in the variables of §2. It contains $`0<R\le1.49\sqrt S`$ and lies in $`0<R<.00037`$.

**F1.** The function in §2 is signed-permutation invariant, degree one, smooth off the poles and $`C^2`$ on the punctured space, with
$$
 q=1+C R^A+O_*(R^{A+1}),\qquad .360634<a:=AC<.360635 .                 \tag{1}
$$
Stars include every fixed number of cylinder derivatives. On $`\mathcal D`$ it has $`H>0`$ and satisfies
$$
 \begin{split}
 \|B_{\rm end}-I\|_{\rm op}&\le .75R^{3/2},\qquad 0\le q-1\le .1R^A,\\
 R^A |r_q|&<10^{-9},\qquad
  \left\|e^{t/2}R^A b(q,B_{\rm end})r_q\right\|_{L^2(\mathcal D,dt\,d\theta)}
        <8\cdot10^{-12},\qquad t=\log(.08/R).                           \tag{2}
 \end{split}
$$
Here the sphere at one pole is the whole two-sphere. The weight uses .08 even though the domain is much smaller.

**F2.** Note [F19](F19-TrialTolerances.md) (3) and (4) hold for every row-one center $`0<|X_*|\le.00035`$, using its whole ball. In the union $`\mathcal D_8`$ of the eight chart regions, for free tests in F16, with its norm squared integral (2) restricted to $`\mathcal D_8`$,
$$
 \left|\int_{\mathcal D_8}\mathscr R(q)\psi\right|
       \le 10^{-15} N_{\mathcal D_8}(\psi),\qquad
 \int_{\mathcal D_8}|\mathscr R(q)| q\,dX < 2\cdot10^{-11}.              \tag{3}
$$
The integrals use only free Euler densities. The second bound is for the integral in [F16](F16-TrialContinuation.md) (9), excluding the point masses.

## 2. Definition and coordinates

All coefficient integers below are in the single array in §8. Write $`D=2^{114}`$. On the simplex $`y_0+\cdots+y_3=1,\ y_i\ge0`$, take
$$
 |u_i|=\sqrt{1-(1-y_i)^\lambda},\qquad
 q(u)=1+\left(3\prod_{i=0}^3(1-y_i)\right)^\lambda\mathcal P(y).
                                                                         \tag{4}
$$
Use either sign and extend positively homogeneously. Every ray meets this section exactly once by strict increase of $`\sum_i[1-(1-u_i^2)^{1/\lambda}]`$ up to the first $`|u_i|=1`$. Away from the axes all absolute coordinates on the section are below one and the radial derivative is positive, giving a smooth parameterization across zero coordinates. Values at the axes in (4) are one.

Define the polynomial part of $`\mathcal P`$ by the rows $`(i,j,n,v)`$ of the array named jac. Set
$$
 L_i^*(t)=\sum_{d=0}^{2i}(-4)^d\frac{2i}{2i+d}{2i+d\choose2d}t^d
 \quad(i>0),\quad L_0^*=1,\qquad
 J_{ijn}(t)=\sum_{d=0}^n(-1)^d{n+4j\choose n-d}{n+4j+4i+d\choose d}t^d.
$$
For each of the three partitions of the four coordinates into pairs, use both orders of the pairs. For pairs $`(a',b'),(c',d')`$ of coordinate values add
$$
 \frac vD (a'+b')^{2i}L_i^*(b'/(a'+b'))\,
       (c'+d')^{2j}L_j^*(c'/(c'+d')) J_{ijn}(c'+d').
$$
Interpret by polynomial extension. The identities $`L_i^*(t)=L_i^*(1-t)`$ and
$`J_{ijn}(1-t)=(-1)^n J_{jin}(t)`$ are checked coefficientwise on the finite list in §8. In particular the order within each pair is immaterial.

For a three-coordinate probability vector $`z`$, put $`E=3\sum_{i<j}z_i z_j,\ T=27z_1z_2z_3`$. Use angular rows $`(k_h,l_h,c_{h0},\ldots,c_{hh})`$ numbered from zero to form
$$
   A_h(z)=D^{-1}\sum_{d=0}^h c_{hd} E^{k_d} T^{l_d}.
$$
For every poles row $`(m,h,p,r,w,c')`$, add to $`\mathcal P`$
$$
 \frac{c'}D\sum_{l=0}^3(1-y_l)^{m/D} y_l^p
       \left(1+\frac{D(1-y_l)}{w}\right)^{-r}
       A_h\left((y_j/(1-y_l))_{j\ne l}\right).
$$
Use factor one for $`r=0`$ and continuous extension at the vertices. All $`m/D\ge.847`$. This finishes a symmetric definition. The fitting procedure plays no role in the certificate.

At the first axis set $`v_i`$ equal to the signed square root of $`y_i,\ 1\le i\le3`$, and use
$$
 \rho=|v|,\quad s=\rho^2=1-y_0,\quad n=v/\rho,\quad z_i=n_i^2,\quad
 x=s/S,\quad P=s^\lambda,\quad D_0=\sqrt{1-P},\qquad
 L(y)=\{1-(1-y)^\lambda\}/y .
$$
Then with $`F_i=v_i\sqrt{L(y_i)}`$ and $`U=R/\rho`$,
$$
 X_i=F_i/D_0,\qquad
 q(X)=g(v)/D_0,\qquad g=1+P V,\qquad
 V=\left(3\prod_{i=1}^3(1-y_i)\right)^\lambda\mathcal P(y).                \tag{5}
$$
On $`0<s\le S`$, $`1.49<U<1.51`$ by $`L(y)=\lambda\int_0^1(1-ty)^{5/4}dt`$. The image is star shaped along physical rays, since $`s=\sum_i[1-(1-X_i^2(1-s^\lambda))^{1/\lambda}]`$ has a right side increasing radially and decreasing in $`s`$. This proves the radial inclusions in §1. At zero $`V=V_0+O_*(s^{.847})`$ with constant $`V_0`$, since a polar term at $`l=0`$ carries $`s^{m/D}`$ and the other terms are analytic in $`y_1,y_2,y_3`$ at zero. Thus
$$
                a=A(V_0+1/2)(2/3)^A.                                    \tag{6}
$$
This gives the expansion in (1). Indeed on rescaled annuli $`X=(3/2)v+O_*(\rho^3)`$ with inverse $`v=(2/3)X+O_*(R^3)`$ by differentiation of (5), and tangential derivative estimates on such annuli give the $`C^2`$ extension.

## 3. Pressure and Hessian formulas

Write $`J=dX/dv,\ \eta_i=L(y_i)/[\lambda(1-y_i)^{\lambda-1}]`$,
$`F_i/F_i'=v_i\eta_i,\ a_0=D_0-\sum_i v_i\eta_i \partial_i D_0`$, with primes in $`v_i`$. For any scalar $`f(v)`$, define
$$
 \xi(f)=\frac{f-\sum_i v_i\eta_i\partial_i f}{a_0},\quad
 K(f)=D_v^2 f-\xi(f)D_v^2 D_0-
   \operatorname{diag}\left[(\partial_i f-\xi(f)\partial_i D_0) F_i''/F_i'\right].
$$
We use ordinary Euclidean derivatives in the identities below.
$$
 K(f)=D_0 J^tD_X^2(f/D_0)J,\qquad
 \det J=a_0\prod_i F_i'/D_0^4,\qquad
 J^{-1}=D_0 G,\quad
 G_{ij}=\delta_{ij}/F_i'+v_i\eta_i(\partial_j D_0)/(a_0 F_j').              \tag{7}
$$
In fact apply the first and second chain rules to the homogeneous extension of $`f/D_0`$ on the section $`(D_0,F)`$. Its first partial derivative in coordinate zero is $`\xi(f)`$ by Euler's identity. This gives the first identity. The rest follow by the rank-one inverse formula. The denominator $`a_0`$ is positive since $`F_i'>0,\ \partial_i D_0`$ has opposite sign to $`v_i`$.

Put
$$
 M=K(g)/s^{5/4},\quad W=s^{-3}g^{-3}(\det M)^{-4/5}
             (a_0\prod_i F_i')^{8/5},\quad N=s K(W)/W.
$$
We first use $`M`$ to check $`H>0`$. Then
$$
 \widehat H=U^{-5/2}D_0 G^t M G,\qquad
 Z:=P r_q=3P-\frac{g}{5}\operatorname{tr}(M^{-1}N).                      \tag{8}
$$
Indeed $`W_c=q^{-3}(\det H)^{-4/5}=W/D_0`$ by (7). The stress of [F16](F16-TrialContinuation.md) (1) is $`W_c\operatorname{cof}H`$. The cofactor of a Hessian is divergence free by commutation of derivatives in the alternating products. Thus
$`r_q=3-(q/5)\operatorname{tr}(H^{-1}D_X^2 W_c)/W_c`$, giving (8).

For details of the evaluation let $`\delta_i=s\partial_{y_i}`$, treating $`y_1,y_2,y_3`$ as independent and $`y_0=1-s`$.
Put $`g_i=\delta_i g/P,\ g_{ij}=(\delta_i+\lambda-1)g_j`$, and write
$`D_i=\delta_i D_0/P=-\lambda/(2D_0),\ D_{ij}=(\lambda-1)D_i-P\lambda^2/(4D_0^3)`$.
For entries $`h_i,h_{ij}`$ and scalar $`\xi`$ set
$$
 T(h,\xi)_{ij}=2\delta_{ij}(h_i-\xi D_i)
       \left(\eta_i^{-1}+\frac{5y_i}{2(1-y_i)}\right)
          +4n_i n_j(h_{ij}-\xi D_{ij}).
$$
Here $`\delta_{ij}`$ denotes Kronecker delta. The parenthesis is $`1-v_i F_i''/F_i'`$ by differentiating $`F_i`$. Use
$$
 \begin{split}
 M&=T(g,\xi(g)),\\
 w_i&=\delta_i\log W,\quad w_{ij}=(\delta_i-1)w_j+w_iw_j,\\
 N&=T\left(w,\frac{P}{a_0}(1-2\sum_i z_i\eta_i w_i)\right).             \tag{9}
 \end{split}
$$
These follow directly from the $`v`$-derivatives of functions of the squares. Only logarithmic derivatives of $`W`$ are needed, using $`F_i'=\lambda(1-y_i)^{5/4}/\sqrt{L(y_i)}`$.

Matrices in (7)–(9) can be kept as pairs $`(d,Q)`$ representing $`\operatorname{diag}(d)+\operatorname{diag}(n)Q\operatorname{diag}(n)`$. In products contract the two inner $`n`$'s as $`z_i`$. In determinant and trace calculations replace $`n_i n_j`$ by $`z_j`$ by diagonal similarity and continuity. Use
$$
 \Delta=\widehat H/a-I-(A-2)\theta\theta^t,\quad
 B_{\rm end}-I=D_\theta\Delta D_\theta,\quad
 D_\theta=I+(\sqrt{2/7}-1)\theta\theta^t .
$$
The pairs for $`\Delta,B_{\rm end}-I`$ have vanishing constant radial terms entry by entry in both components, including redundant entries. Indeed in (9) at zero $`M=A(V_0+1/2)(I+(A-2)nn^t)`$, $`G=(2/3)I,\ U=3/2,\ \theta=n`$, with the indicated diagonal and outer product parts separately. Moreover $`w_i=-3,\ w_{ij}=12`$ there, so $`N=-6I+48nn^t`$. Hence the constant radial term of $`Z`$ vanishes by $`-12+42/(A-1)=0`$.

## 4. Series enclosures and exact arithmetic

Here we give the norm calculation including its error rule. The full finite replay is in §8. Use absolutely summable coefficients in the monomials $`x^\nu z_1^i z_2^j`$, with nonnegative exponents, $`D\nu,i,j`$ integral and $`z_3=1-z_1-z_2`$. For order $`d=0,\ldots,4`$ take the sum of absolute coefficients times
$$
           (1+\lceil\nu\rceil+2(i+j))^d .
$$
This is submultiplicative by subadditivity of ceilings. Both $`\delta_l`$ and $`\delta_l-1`$ take order $`d`$ to $`d-1`$ with norm at most one for $`d>0`$. On a monomial the first acts by $`\nu-i-j`$ times itself plus the partial derivative in $`z_l`$ for $`l=1,2`$, with no partial for $`l=3`$. These identities also justify termwise differentiation by local absolute convergence on the open chart. Every positive radial exponent that occurs is at least $`3/4`$. Indeed the generating exponents are $`1,\lambda,m/D`$, and expressions involving apparent shifts by negative exponents were normalized in (8)–(9) before any series calculation. In particular removing a true vanishing radial constant term permits a factor $`x^{3/4}`$ outside the remaining bound.

The computation uses integers in units $`1/K_0,\ K_0=2^{310}`$ (named K in the code). An object of class A gives a finite numerator dictionary, a norm order and a numerator error for that whole order. Each key packs $`D\nu`$ above two 12-bit angular indices. Index sums in products are checked before using addition of keys. The stored norm field bounds the true series norm times $`K_0`$. For entries known to have zero constant radial term, posnorm removes the stored terms of radial exponent zero, keeping all the error. This is valid since the coefficient projection is contractive. The same projection principle is used at $`V_0`$ in (6).

* In addition the errors add. Integer scaling by a rational charges the absolute rounding remainder at each coefficient with the indicated weight. Products at the smaller order charge $`\epsilon_1\|v_2\|+\epsilon_2\|v_{1,\mathrm{stored}}\|`$ in addition to rounding, where the second series in the first term includes its error. Using norms of higher order there is safe. For sparsity, in large products whole groups of coefficient products below a threshold are skipped and their total product of weighted absolute values is charged using prefix sums. After accumulation each removed coefficient is charged in full. Other coefficients use integer floors with the exact positive fractional remainder included in the error. The size threshold $`2^{-171}`$ has no effect on validity.
* The power of $`S`$ in a radial monomial is enclosed by splitting off the integer part of $`24\nu`$. For a fractional part $`0<f<1`$, write $`2^{-f}=(1-1/2)^f`$. The first subtracted term is $`f/2`$, then the ratios are $`(j-f)/(2j+2)<1/2`$. Use lower and upper integers at every recurrence and include the last upper term once more for the tail. Constants involving square roots or the fourth root of three use integer root bounds.
* To evaluate $`(1+h)^\alpha`$ at $`\|h\|\le1/2`$, the next norm ratio bound at index $`j`$ is $`r=\|h\||\alpha-j|/(j+1)`$. Every subsequent ratio bound is at most $`\max(r,\|h\|)`$, by monotonicity of $`(\alpha-j)/(j+1)`$ to $`-1`$. Whenever $`r\le1/2`$, twice $`r`$ times the current term norm bounds the whole omitted tail. The finite nonnegative integer powers use products instead. Reciprocals first scale by the stored positive constant and check the same half-norm condition. For $`L(y)`$ the absolute ratio multiplier $`|j+1-\lambda|/(j+2)`$ is at most one, so twice the first omitted term norm suffices as well.
* For the polynomial part, single out $`a'=y_0`$, use $`u'=c'+d'`$, expand the first pair with $`(a'+b')^{2i-p}=(1-u')^{2i-p}`$ in degree $`p`$ of $`b'`$, and the second with $`(u')^{2j-r}`$ in degree $`r`$ of $`c'`$. The transposed pairs are included by the identities of §2. Sum cyclically in the three small coordinates. After exact combination, evaluate terms of total degree through eight by the rules above. At higher total degree $`m=i+j+k`$, for each basis monomial $`y_1^i y_2^j y_3^k`$ charge $`3^k(1+3m)^4 S^m`$ before the coefficient, by the expansion of $`z_3^k`$.
* Work at order four for $`V`$, order two for $`M,\Delta,B_{\rm end}-I`$, and order zero for $`N,Z`$. Use (5), (7)–(9) with the pair and similarity conventions above. In particular the matrix called M in the determinant calculation uses $`z_j`$ on the right, whereas M0 in the physical Hessian calculation is a pair. With $`T_0=\sum_i z_i L(y_i)/\lambda`$, the factor $`U^{-5/2}D_0`$ in (8) is $`(2/3)^{5/2} T_0^{-5/4}(1-P)^{7/4}`$.

For pairs take the sum of the maximum entry norm of the diagonal part and the maximum entry norm of the array part. This bounds the operator norm, since for unit vectors $`u'`$, $`\sum_i|n_i u'_i|\le1`$. The computation checks (1) for $`a`$ and gives
$$
     \|\Delta\|_{(2)}<\epsilon:=3\cdot10^{-5},\quad
     \|B_{\rm end}-I\|_{(0)}<2.2\cdot10^{-6},\quad
     \|Z\|_{(0)}<1.3\cdot10^{-10}.                                       \tag{10}
$$
Here subscripts in parentheses denote the series bounds. The bound on $`\Delta`$ gives $`H>0`$, as required before using the pressure formula.

## 5. The weighted pressure integral

For $`Z`$, keep the stored terms without angular powers and with absolute coefficients strictly greater than $`2^{-110}`$, omitting radial exponent zero. For these terms use the exact quadratic integral
$$
 \int_0^1\left(\sum c_\nu x^\nu\right)^2 x^{-3/2}dx
             =\sum_{\nu,\nu'}\frac{c_\nu c_{\nu'}}{\nu+\nu'-1/2}.
$$
Each summand in units $`1/K_0^2`$ is rounded up by taking floor plus one, including for negative terms. Take the integer square root of the total plus a unit outside that square root. Charge the omitted series in order zero, including all coefficient errors, since $`\|x^{3/4}\|_{L^2(x^{-3/2}dx)}=1`$. The resulting test is
$$
 \left(\int_0^1\sup_{n}|Z(x,n)|^2x^{-3/2}dx\right)^{1/2}
      <3\cdot10^{-14}.                                                    \tag{11}
$$

Here are the changes of coordinates used with these estimates. On $`0\le y\le S`$, $`|L'|\le1.5,\ |L''|\le.3`$ by the integral in §2. Hence $`|(\sqrt L)'|\le.51,\ |(\sqrt L)''|\le.4,\ |F_i''|\le4\rho`$. The first two derivatives of $`1/D_0`$ in $`s`$ have absolute value at most one. From $`X=F/D_0`$ one gets
$$
 \|J-1.5I\|_{\rm op}\le10s,\qquad \rho|D_v^2 X|\le50s<10^{-4},
 \qquad \det J<3.5,\qquad \|J^{-1}\|_{\rm op}<.68 .
$$
For example $`|F_i'-1.5|\le1.53s,\ |F|\le1.5\rho`$,
$`|\nabla_v D_0^{-1}|\le2\rho,\ |D_v^2 D_0^{-1}|\le2\sqrt3+4s`$.
All unsubscripted tensor norms here are Frobenius.

By (10), $`(1-\epsilon)\widehat H_0\le\widehat H\le(1+\epsilon)\widehat H_0`$, where $`q_0=1+CR^A`$ and $`\widehat H_0=a(I+(A-2)\theta\theta^t)`$. Thus $`\|\widehat H\|_{\rm op}\le1.27`$. Radial integration gives $`|\nabla q|\le .37 R^{A-1},\ 0\le q-1\le.1R^A`$. Using $`R\ge1.49\sqrt{Sx}`$ and the factor $`x^{3/4}`$ in (10) gives the bound on $`B_{\rm end}-I`$ in (2), and $`b(q,B_{\rm end})\le1.001`$. Also $`R^A r_q=U^A Z`$, giving the pointwise pressure bound. For the weighted integral use $`dt\,d\theta=dX/R^3`$ as positive measures and $`dX=(\det J)\rho^2d\rho\,dn`$. Its square is bounded by
$$
 \frac{.08}{2\sqrt S}\, 4\pi(1.001)^2(3.5)(1.51)^5
                 (3\cdot10^{-14})^2 < (8\cdot10^{-12})^2 .
$$
This proves (2). For (3), write $`c_0=a^{3/5}(A-1)^{1/5}<.71`$. Then
$$
  R^3\mathscr R(q)=-c_0 R^A b(q,B_{\rm end})r_q .
$$
The bound on the scalar integral follows from (2) by Cauchy–Schwarz, using $`8(1.001)(.71)\sqrt{4\pi(.00037)/.08}`$ times the one-pole bound. For the weak estimate, [F16](F16-TrialContinuation.md) §2 twice along the rays, dropping the nonnegative outer boundary terms on the left of the Hardy inequalities, gives
$$
 \|R^{-A/2}\psi\|_{L^2(\mathcal D_8,dt\,d\theta)}
 \le \frac{1}{(A/2)(A/2-1)}
       \sup_{\mathcal D_8}
       \frac{\|\widehat H\|_{\rm op} q^{3/2}}{(\det\widehat H)^{1/10}}
          N_{\mathcal D_8}(\psi) \le 2 N_{\mathcal D_8}(\psi).
$$
Indeed $`R^{2-A/2}|D^2\psi|\le R^{A/2}\|\widehat H\|_{\rm op}|D_q\psi|`$ and $`\det\widehat H>.15`$. Pair with $`R^{A/2}R^3\mathscr R(q)`$, bounded in the same norm by $`\sqrt8(.00037)^{A/2}(.71)(8\cdot10^{-12})`$, proving (3).

## 6. The ball tests

For an entry series $`f`$ of order two,
$$
 \rho\partial_{v_i} f=2 n_i\delta_i f,\qquad
 \rho^2\partial_{v_i v_j} f=2\delta_{ij}\delta_i f+
                     4n_i n_j(\delta_i-1)\delta_j f .
$$
The bounds on the right are two and six times its norm. The corresponding bounds for each $`n_l`$ on the left are one and six. By products the bounds for entries with a factor $`n_i n_j`$ are four and $`6+8+14=28`$ times the series norm. Thus
$$
 |\Delta|\le2\epsilon,\quad \rho|D_v\Delta|\le21\epsilon,\qquad
               \rho^2|D_v^2\Delta|\le252\epsilon .
$$
For the zeroth order use the operator bound in size three. For the other two use $`\sqrt{27}`$ and $`9`$ times the respective entry bounds. Since $`\rho|D_X^2 v|\le.68^3\cdot10^{-4}`$, (7) and the bounds of §5 yield
$$
           R|D_X\Delta|\le24\epsilon,\qquad
                   R^2|D_X^2\Delta|\le310\epsilon .
$$
Differentiating $`H-H_0=aR^{A-2}\Delta`$ gives
$$
 |D^j(q-q_0)|\le a R^{A-j} e_j\epsilon,\qquad e_3=29,\quad e_4=450.
$$
For the second derivative of $`R^{A-2}`$ use $`(A-2)\sqrt{2+(A-3)^2}R^{A-4}`$. In the normalization of [F19](F19-TrialTolerances.md) (4) the model tensor norms with its own metric are
$$
 C^0_3=\sqrt{\frac{7(A-2)^2}{a(A-1)}},\qquad
 C^0_4=\frac1a\sqrt{13\left(\frac{(A-2)(A-3)}{A-1}\right)^2+24(A-2)^2}.
$$
Indeed in a frame with first vector $`\theta`$, after division by $`aR^{A-j}`$, the third derivative has radial component $`(A-2)(A-1)`$ and six mixed components $`A-2`$. The fourth has radial component $`(A-2)(A-1)(A-3)`$, twelve mixed components $`(A-2)(A-3)`$ and the purely transverse tensor $`A-2`$ times the sum over three pairings of Kronecker deltas. Applying $`H_0^{-1/2}`$ in each slot gives the formulas. The actual tests are bounded by
$$
       (1-\epsilon)^{-j/2}(C_j^0+a^{1-j/2}e_j\epsilon)
$$
which are below $`7,50`$, respectively. The other tests of (3) and (4) in F19 follow from §5 and $`\lambda_{\min}(\widehat H)>.35,\ \det\widehat H<.18`$. Finally the whole chart ball at $`r\le.00035`$ lies in $`\mathcal D`$, since the radius is at most $`.008r/\sqrt{.3}`$, and $`.00035(1+.008/\sqrt{.3})<1.49\sqrt S`$.

## 7. Inputs and limits

Both results below concern the original four-cube. Their normalizations transfer to the present piece of each chart. We use no statement of sufficiency for partial checks.

* Note [F16](F16-TrialContinuation.md), TrialContinuation, §§1–3, pressure, energy, end matrix and radial bounds.
* Note [F19](F19-TrialTolerances.md), TrialTolerances, §1 (2)–(4), end and full ball tolerances.

A bound by absolute coefficients alone on the radial sum of (11) would lose the cancellation between nearby exponents. The squared integral uses these cross terms explicitly. Extending the same small-parameter expansion about zero over the rest of the chamber is problematic, already because of the finite radii of the factors with $`r>0`$. The checks here move the remaining pressure and physical derivative requirements to a region separated from zero. The test in the first line of [F19](F19-TrialTolerances.md) (2) for the total pressure still needs the complementary region. No assertion is made for different coefficients or a limiting trial.

## 8. Certificate

For reproducibility the first block after the transcript specifies axis20.py (UTF-8, Unix newlines, one final newline). The last block gives the single-line array axis48-v1.json (ASCII, omit the final newline). The computation uses only Python 3 standard library integer operations with assertions on. Its transcript follows.

```text
a bracket (millionths) 360634 360635
Delta ceil times 10^9 27358
B-I ceil times 10^9 2124
Z ceil times 10^11 13
moments 252 ceil times 10^16 18 277 295
OK
```

```python
# Note F20. Python 3, standard library. Run with assertions enabled.
from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
import json
from math import comb, isqrt
from pathlib import Path

if not __debug__: raise RuntimeError("Enable assertions")
D=2**114
B=310
K=1<<B
cut=K>>171
S0=24
width=12
mask=(1<<width)-1
p0=2*width
j1=1<<width
rad=D<<p0
def ceil(a,b):return -((-a)//b)
def unpack(k):return k>>p0,(k>>width)&mask,k&mask
@lru_cache(None)
def wt(k,d):
    a,i,j=unpack(k)
    return (1+ceil(a,D)+2*(i+j))**d
def sqrtint4(z):
    lo=0;hi=K*2
    assert hi**4>=z*K**4
    while hi-lo>1:
        u=(lo+hi)//2
        if u**4<z*K**4:lo=u
        else:hi=u
    return hi
@lru_cache(None)
def powerX(n):
    # Enclose K*2^(-n/D) to within explicit absolute error
    h,z=divmod(n,D)
    if z==0:return K>>h, int(h>B)
    if h>=B:return 0,1
    # (1-1/2)^(z/D)=1-sum(t_j)
    a=K*z//(2*D);b=ceil(K*z,2*D)
    lo=K-b;hi=K-a
    for j in range(1,B+5):
        a=a*(D*j-z)//(2*D*(j+1))
        b=ceil(b*(D*j-z),2*D*(j+1))
        lo-=b;hi-=a
    x=(lo-b)>>h
    return x,ceil(hi,1<<h)-x
class A:
    __slots__=("d","z","e","norm","depth")
    def __init__(self,z=None,e=0,d=4):
        assert 0<=d<=4 and e>=0
        self.d=d; self.z=z or {};self.e=e
        self.norm=sum(wt(k,d)*abs(c) for k,c in self.z.items())+e
        self.depth=max((max((k>>width)&mask,k&mask) for k in self.z),default=0)
    @classmethod
    def mon(cls,k,c=K,e=0,d=4):
        return cls({k:c} if c else {},e*wt(k,d),d)
    @classmethod
    def radial(cls,m):
        x,e=powerX(m*S0)
        return cls.mon(m<<p0,x,e)
    def degree(self,d):
        assert d<=self.d
        return self if d==self.d else A(self.z,self.e,d)
    def __neg__(self):return A({k:-v for k,v in self.z.items()},self.e,self.d)
    def __add__(self,q):
        if type(q) is int:q=A.mon(0,K*q)
        d=min(self.d,q.d)
        if len(self.z)<len(q.z):return q+self
        z=self.z.copy()
        for k,c in q.z.items():
            n=z.get(k,0)+c
            if n:z[k]=n
            elif k in z:del z[k]
        return A(z,self.e+q.e,d)
    __radd__=__add__
    def __sub__(self,q):return self+(-q)
    def __rsub__(self,q):return q+(-self)
    def scale(self,a,b=1):
        assert type(a) is int and type(b) is int and b>0
        if not a:return A(d=self.d)
        if a==b:return self
        z={};e=self.e*abs(a)
        for k,v in self.z.items():
            n=v*a; w=n//b
            if w:z[k]=w
            e+=(n-w*b)*wt(k,self.d)
        return A(z,ceil(e,b),self.d)
    def __mul__(self,q):
        if type(q) is int:return self.scale(q)
        d=min(self.d,q.d)
        assert self.depth+q.depth<=mask
        if len(self.z)>len(q.z):return q*self
        v=defaultdict(int)
        e=self.e*q.norm+q.e*(self.norm-self.e)
        if len(self.z)*len(q.z)<5000:
            for k,a in self.z.items():
                for j,b in q.z.items():v[k+j]+=a*b
        else:
            # charge all skipped products as errors by submultiplicativity
            h=sorted((abs(b)*wt(j,d),j,b) for j,b in q.z.items())
            sums=[0]
            for m,j,b in h:sums.append(sums[-1]+m)
            vals=[m for m,j,b in h]
            for k,a in self.z.items():
                w=abs(a)*wt(k,d)
                i=bisect_right(vals,(cut*K)//w) if w else len(vals)
                e+=w*sums[i]
                for _,j,b in h[i:]:v[k+j]+=a*b
        z={}
        for k,n in v.items():
            r=n>>B
            if abs(r)<cut:
                e+=abs(n)*wt(k,d)
            else:
                e+=(n-(r<<B))*wt(k,d);z[k]=r
        return A(z,ceil(e,K),d)
    __rmul__=__mul__
    def __pow__(self,n):
        assert type(n) is int and n>=0
        if n==0:return A.mon(0,d=self.d)
        if n==1:return self
        h=self**(n//2)
        return (h*h)*self if n%2 else h*h
    def pow1(self,a,b=1):
        # (1+self)^(a/b). Convergent binomial with a rigorous geometric tail.
        assert type(a) is int and type(b) is int and b>0
        if a>=0 and a%b==0:return (1+self)**(a//b)
        q=self.norm
        assert q<=K//2
        r=f=A.mon(0,d=self.d)
        for j in range(300):
            v=abs(a-b*j)*q; h=b*(j+1)*K
            if v*2<=h:
                tail=ceil(2*f.norm*v,h)
                if tail<=cut:
                    return A(r.z,r.e+tail,self.d)
            f=(f*self).scale(a-j*b,b*(j+1))
            r=r+f
        raise ArithmeticError
    def inv(self):
        c=self.z.get(0,0)
        assert c>0
        return (self.scale(K,c)-1).pow1(-1).scale(K,c)
    def di(self,i):
        # x=s/S, u=y1/s, v=y2/s, delta_i=s*d/dy_i
        d=self.d-1; assert d>=0
        z=defaultdict(int);e=D*self.e
        for k,v in self.z.items():
            a,b,c=unpack(k)
            h,r=divmod((a-(b+c)*D)*v,D)
            if h:z[k]+=h
            if r:e+=r*wt(k,d)
            if i==0 and b:z[k-j1]+=b*v
            if i==1 and c:z[k-1]+=c*v
        return A({k:v for k,v in z.items() if v},ceil(e,D),d)
    def posnorm(self):
        return sum(abs(v)*wt(k,self.d) for k,v in self.z.items() if k>=1<<p0)+self.e
def unit():return A.mon(0)
s=A.radial(D);t=A.radial(D*9//4)
z0=A.mon(j1);z1=A.mon(1)
z=[z0,z1,1-z0-z1]
y=[s*u for u in z]
Y=[1-s,*y]

@lru_cache(None)
def li(i):
    if i==0:return (1,)
    m=2*i
    return tuple((-4)**j*m*comb(m+j,2*j)//(m+j) for j in range(m+1))
def polynomial(data):
    l=data["jac"]
    maxd=max(2*(i+j)+n for i,j,n,_ in l)
    h=defaultdict(lambda:[0]*(maxd+1))
    for i,j,n,v in l:
        for i0,j0,a,b,sign in ((i,j,4*j,4*i,1),(j,i,4*i,4*j,(-1)**n)):
            row=h[i0,j0]
            c=v*sign
            for k in range(n+1):
                row[k]+=c*((-1)**k)*comb(n+a,n-k)*comb(n+a+b+k,k)
    # components for one distinguished b and other c,d with u=c+d
    pair=defaultdict(int)
    for (i,j),row in h.items():
        p=row[:maxd-2*(i+j)+1]
        for m in range(2*i,-1,-1):
            v=li(i)[m]
            for n,u in enumerate(li(j)):
                v0=v*u
                for d,a in enumerate(p):
                    pair[m,n,d+2*j-n]+=v0*a
            p=[a-b for a,b in zip(p+[0],[0]+p)]
    m0=defaultdict(int)
    for (b,c,u),v in pair.items():
        if v:
            for j in range(u+1):
                m0[b,c+j,u-j]+=comb(u,j)*v
    # transposition symmetry c,d and sum over 3 pair partitions
    assert all(v==m0.get((b,d,c),0) for (b,c,d),v in m0.items())
    z=defaultdict(int)
    for (b,c,d),v in m0.items():
        if v:
            z[b,c,d]+=v;z[c,d,b]+=v;z[d,b,c]+=v
    return {i:v for i,v in z.items() if v}

def test_data(data):
    assert data["shift"]==114
    assert [len(data[k]) for k in ("jac","angular","poles")]==[1033,14,353]
    for i,j,n,v in data["jac"]:
        assert min(i,j,n)>=0 and n+2*i+2*j<=48
        for p in (i,j):
            row=li(p)
            for k,t in enumerate(row):
                assert t*(2*p+k)==(-4)**k*2*p*comb(2*p+k,2*k)
                assert t==sum((-1)**k*comb(l,k)*row[l] for l in range(k,len(row)))
        row=[(-1)**k*comb(n+4*j,n-k)*comb(n+4*(i+j)+k,k) for k in range(n+1)]
        for k in range(n+1):
            assert sum(comb(l,k)*row[l] for l in range(k,n+1))==(-1)**n*comb(n+4*i,n-k)*comb(n+4*(i+j)+k,k)
    for h,row in enumerate(data["angular"]):
        assert len(row)==3+h and min(row[:2])>=0
    for m,h,p,r,w,a in data["poles"]:
        assert m*1000>=847*D and 0<=h<14 and min(p,r)>=0 and (w>0 or r==0)

def basepoly(p,n=8):
    # materialize the low total degrees and enclose the rest
    z=A()
    yp=[[u**m for m in range(n+1)] for u in y]
    tail=0
    for (i,j,k),a in p.items():
        m=i+j+k
        if m<=n:
            z=z+(yp[0][i]*yp[1][j]*yp[2][k]).scale(a,D)
        else:
            tail+=ceil(abs(a)*(3**k)*(1+3*m)**4*K,D<<(m*S0))
    return A(z.z,z.e+tail)
def angles(triple,data):
    a,b,c=triple
    B=3*(a*b+b*c+a*c);C=27*a*b*c
    raw=[(B**row[0])*(C**row[1]) for row in data["angular"]]
    return [sum((v.scale(t,D) for t,v in zip(row[2:],raw)),A()) for row in data["angular"]]
def poles(i,data):
    u=Y[i];b=1-u
    if i==0:ang=angles(z,data)
    else:
        inv=b.inv()
        ang=angles([Y[j]*inv for j in range(4) if j!=i],data)
    @lru_cache(None)
    def ss(m):
        return A.radial(m) if i==0 else (-u).pow1(m,D)
    @lru_cache(None)
    def powers(p):return u**p
    @lru_cache(None)
    def denom(w,r):
        if r==0:return unit()
        if i==0:return b.scale(D,w).pow1(-r)
        return (-u).scale(D,w+D).pow1(-r).scale(w**r,(w+D)**r)
    bins=[A() for v in ang]
    for m,h,p,r,w,a in data['poles']:
        bins[h]=bins[h]+(powers(p)*denom(w,r)*ss(m)).scale(a,D)
    return sum((v*u for v,u in zip(ang,bins)),A())
def phi(data,poly):
    assert data["shift"]==114
    p=basepoly(poly)
    for i in range(4):
        z=poles(i,data)
        p=p+z
    fac=A.mon(0,9*sqrtint4(3),9)
    for u in y:fac=fac*(-u).pow1(9,4)
    V=fac*p
    return V

I=range(3)
def minor(M,i,j):
    k=(i+1)%3;l=(i+2)%3
    r=(j+1)%3;o=(j+2)%3
    return M[k][r]*M[l][o]-M[k][o]*M[l][r]
def scalevals(V):
    qc=1+t*V
    D0=(-t).pow1(1,2)
    a=9*D//4
    Dc=-(-t).pow1(-1,2).scale(9,8)
    D2=Dc.scale(5,4)-(t*(-t).pow1(-3,2)).scale(81,64)
    g=[V.di(i)+V.scale(9,4) for i in I]
    G=[[g[j].di(i)+g[j].scale(5,4) for j in I] for i in I]
    # analytic M(y)=(1-(1-y)^alpha)/y
    def Lser(v):
        q,term=A(),unit().scale(9,4)
        for j in range(25):
            q=q+term
            term=(term*v).scale(4*(j+1)-9,4*(j+2))
            if term.norm<=cut:
                assert v.norm*2<=K
                return A(q.z,q.e+2*term.norm)
        raise ValueError
    L=[Lser(v) for v in y]
    eta=[(L[i]*(-y[i]).pow1(-5,4)).scale(4,9) for i in I]
    b=[eta[i].inv()+(y[i]*(1-y[i]).inv()).scale(5,2) for i in I]
    zero=D0-2*t*sum((z[i]*eta[i]*Dc for i in I),A())
    ib=zero.inv()
    lam=ib*(qc-2*t*sum((z[i]*eta[i]*g[i] for i in I),A()))
    def pull(P,PP,x):
        diag=[(P[i]-x*Dc)*b[i]*2 for i in I]
        M=[[((PP[i][j]-x*D2)*z[j])*4 + (diag[i] if i==j else 0) for j in I] for i in I]
        return M
    M=pull(g,G,lam)
    return qc,D0,g,G,L,eta,b,zero,ib,lam,M,pull
def euler(V):
    qc,D0,g,G,L,eta,b,zero,ib,lam,M,pull=scalevals(V)
    C=[[minor(M,i,j) for j in I] for i in I]
    detM=sum((M[0][i]*C[0][i] for i in I),A())
    iw=detM.inv()
    iwg=qc.inv()
    def wi(i):
        w=-3-3*qc.di(i)*iwg-(detM.di(i)*iw).scale(4,5)
        v=zero.di(i)*ib
        for j in I:
            v=v-((y[j].di(i)*(1-y[j]).inv()).scale(5,4)+(L[j].di(i)*L[j].inv()).scale(1,2))
        return w+v.scale(8,5)
    w=[wi(i) for i in I]
    ww=[[w[j].di(i)-w[j]+w[i]*w[j] for j in I] for i in I]
    mul=t*ib*(1-2*sum((z[i]*eta[i]*w[i] for i in I),A()))
    N=pull(w,ww,mul)
    tr=sum((N[i][j]*C[i][j] for j in I for i in I),A())
    Z=3*t-(qc*tr*iw).scale(1,5)
    return Z,detM,M

def sqrt_ab(a,b):
    v=isqrt(a*K*K//b)
    return A.mon(0,v,1)
def product(A0,B0):
    d,M=A0; e,N=B0
    return ([d[i]*e[i] for i in I],[[d[i]*N[i][j]+M[i][j]*e[j]+sum((M[i][k]*z[k]*N[k][j] for k in I),A()) for j in I] for i in I])
def trans(M0):
    d,M=M0
    return d,list(zip(*M))
def delta(M0,B0,f):
    d,M=M0; e,N=B0
    return ([f*d[i]-e[i] for i in I],[[f*M[i][j]-N[i][j] for j in I] for i in I])
def axisH(V):
    qc,D0,g,G,L,eta,b,zero,ib,lam,M,pull=scalevals(V)
    # normalized target C and A*C
    a=(A.mon(0,V.z[0],V.e)+unit().scale(1,2)).scale(9*16,2*81)*sqrt_ab(2,3)
    im=a.inv()
    Di=-(-t).pow1(-1,2).scale(9,8)
    Dij=Di.scale(5,4)-(t*(-t).pow1(-3,2)).scale(81,64)
    M0=([(g[i]-lam*Di)*b[i]*2 for i in I],[[4*(G[i][j]-lam*Dij) for j in I] for i in I])
    SL=[(v.scale(4,9)-1).pow1(1,2) for v in L]
    FI=[SL[i].scale(2,3)*(-y[i]).pow1(-5,4) for i in I]
    p=t*Di*ib*2
    P0=(FI,[[eta[i]*p*FI[j] for j in I] for i in I])
    # U^2/(9/4)
    UU=sum((z[i]*L[i] for i in I),A()).scale(4,9)
    Ui=(UU-1).pow1(-1,2)
    fac=(UU-1).pow1(-5,4)*(-t).pow1(7,4)*sqrt_ab(2,3).scale(4,9)
    fac=fac*im
    M1=product(trans(P0),product(M0,P0))
    n=[u*Ui for u in SL]
    c=sqrt_ab(2,7)-1
    Href=([unit() for i in I], [[(n[i]*n[j]).scale(5,2) for j in I] for i in I])
    D0=([unit() for i in I], [[c*n[i]*n[j] for j in I] for i in I])
    change=delta(M1,Href,fac)
    B0=product(D0,product(change,D0))
    return a,change,B0
def flatten(m):
    return [*m[0],*[x for row in m[1] for x in row]]

def momrad(V,powcut=110):
    # For the scalar leading part with no angular powers, integrate against x^(-3/2)
    terms=[(k>>p0,v) for k,v in V.z.items() if not (k%(1<<p0)) and k and abs(v)>K>>powcut]
    included=sum(abs(v) for m,v in terms)
    err=V.posnorm()-included
    # floor of contribution per ordered pair incremented by 1
    val=sum((a*b*D)//(m+n-D//2)+1 for m,a in terms for n,b in terms)
    return (len(terms),isqrt(val)+1,err)

def run():
    buf=Path(__file__).with_name("axis48-v1.json").read_bytes()
    assert sha256(buf).hexdigest()=="48009c1dd17d339ca42117da556a4d081bec8cfde97932be58b5e1ee60917a44"
    data=json.loads(buf)
    test_data(data)
    V=phi(data,polynomial(data))
    a,H,B0=axisH(V)
    assert a.z.keys()=={0}
    assert (a.z[0]-a.e)*10**6>360634*K and (a.z[0]+a.e)*10**6<360635*K
    print("a bracket (millionths)",360634,360635)
    for label,P,d,bnd in [("Delta",H,2,30000),("B-I",B0,0,2200)]:
        v=[u.degree(d).posnorm() for u in flatten(P)]
        dsum=max(v[:3])+max(v[3:])
        print(label,"ceil times 10^9",ceil(dsum*10**9,K))
        assert dsum*10**9<bnd*K
    Z=euler(V)[0]
    assert Z.d==0 and Z.posnorm()*10**11<13*K
    print("Z ceil times 10^11",ceil(Z.posnorm()*10**11,K))
    l,n,e=momrad(Z)
    assert (n+e)*10**14<3*K
    print("moments",l,"ceil times 10^16",ceil(n*10**16,K),ceil(e*10**16,K),ceil((n+e)*10**16,K))
    print("OK")

if __name__=="__main__":run()
```

```json
{"shift":114,"jac":[[0,0,0,38547506462162627802030546092032],[1,0,0,-43165562936368815577059345563648],[1,0,1,63855022048527904900905363832832],[0,0,4,-22253401705414249612234561945600],[1,0,2,-1526750533615862859564308234240],[1,0,3,-33171486740591679630437330714624],[1,0,4,-2306971553073875132519863549952],[2,0,2,-6767785309080905216252390146048],[0,0,6,-1856428955000402623563038720000],[1,0,5,-16223968385107290436109665828864],[2,1,1,45321411047926982517848241340416],[0,0,8,3000828737332168935604425326592],[1,0,6,-2925589825858442461708271222784],[2,1,2,34236718149425404752051199541248],[3,0,2,-2121716640512586462769935548416],[1,0,7,-6982546025051030137553981276160],[2,0,5,-10645086537283948930103785816064],[2,1,3,-60599962439737682049162375331840],[0,0,10,2285961571686927717959875952640],[1,0,8,-864060176178487701352537391104],[2,2,2,132726819426398133088943104589824],[1,1,6,4372816423444394549695326715904],[2,1,4,15080260347891951223148292079616],[1,0,9,3110754063672715840241493082112],[2,0,7,-3739749717011619216665390088192],[2,1,5,-18476199479276589523654611566592],[3,1,3,-44436710389512719982183848083456],[0,0,12,1643123321212249475940937105408],[1,0,10,2104484511910530098283115708416],[3,0,6,-612998975059493170552888098816],[4,0,4,2987602614221624118950546636800],[2,0,8,1368630237934513680950006644736],[1,1,8,1807755524527777051716509237248],[3,2,2,332832832125750130479069109682176],[6,0,1,897446908969786930102943088640],[5,1,1,131749491085400877031781576998912],[5,0,3,2404107130680134985991988445184],[4,2,1,41750264014731232403965511467008],[4,1,3,-41216224558222481653252136894464],[1,0,12,2450492903882683830808432607232],[6,0,2,823365311557560958870773301248],[6,1,0,-47926798800122125974335937052672],[5,0,4,1777992834774251144529068425216],[3,3,2,334340175324296798829162228875264],[5,1,2,9346915990204345722462271438848],[4,2,2,493346399102190112665884115861504],[4,3,0,9720873864774492340921836689686528],[1,0,13,891198765700034569410223013888],[2,0,11,323861236104339542984194260992],[3,2,5,12348396014128010885159565918208],[2,1,9,-1494985662065995679188769570816],[4,1,5,-7165651461234361072494913257472],[4,0,7,269658397100876490197193195520],[3,0,9,98473001728957534950423265280],[4,4,0,2042080343827614618975536743972864],[6,2,0,1207992939960175022274015802687488],[7,1,0,-6783676536309008076568312938496],[6,0,4,357343751638880732429699514368],[8,0,0,683855954729982654316583845888],[7,0,2,413936940830316566864837214208],[5,2,2,34887075302081738937754055606272],[6,1,2,2738011231465347336280855281664],[5,3,0,-3323806965250831563161511248527360],[5,0,6,343701452751995503661060980736],[1,0,15,305888859499033750642567938048],[2,0,13,133038285083330490713109430272],[4,3,3,105750553834343746790319353495552],[2,1,11,-760800476572725237062949666816],[3,0,11,81486347766393476553954557952],[3,1,9,114261331430360294573838696448],[3,2,7,1718340607029132153757445914624],[5,1,5,-4775452450354190877579043405824],[4,0,10,135766922811266621754996424704],[6,3,0,-1601315916964566212441597095706624],[2,0,14,154386852354432207134365057024],[5,0,8,152219624499632291820697812992],[2,1,12,462794725309980677336329093120],[4,2,6,5928195185717264053732114432000],[1,1,14,9280263305985337934934441984],[3,0,12,57802480101651053938259001344],[2,2,10,615321744787638884825655410688],[5,1,6,678357470132543626478973091840],[4,1,8,1082644034358216847086692859904],[7,2,0,430708036268501430496119463346176],[5,2,5,-2719898325557586029210641629184],[3,2,9,335255385351595804128454901760],[2,0,15,54745216396904298572777783296],[1,0,17,85793318432878717298641207296],[2,1,13,-110139344500750192419117465600],[5,3,3,48444914203120439912312220942336],[3,1,11,-118058220150779495225967509504],[4,2,7,-514831297331775667519625363456],[4,3,5,-3934038762083825409482058366976],[5,1,7,-1112147736543667705978315341824],[3,0,14,10166772433291776262754271232],[5,2,6,1318154763193560369721698680832],[2,1,14,-15151936896988619302808584192],[7,0,6,21328909335141693905195499520],[4,4,4,-15057465145221679515686028705792],[8,0,4,25502871274676199178746462208],[1,0,18,28068941195686991409394483200],[4,3,6,-1395141754620063623614029627392],[6,3,2,28221521536233130066051919249408],[1,1,16,8591554375239263780817862656],[5,3,4,-4716425925602495643421297868800],[3,2,10,-344258850018717289556121485312],[0,0,20,15854775705620829286520848384],[6,1,6,-193390126896038038585647038464],[1,0,19,12291021938051513805627719680],[3,2,11,100730991459915063614486085632],[3,0,15,3448780065079372574971920384],[5,4,3,-55413068164970561817251705520128],[2,0,17,5585865296663525012686241792],[2,1,15,-13560967096963864110869512192],[6,0,9,10005313867908537030927187968],[6,1,7,-61568174417585101945272532992],[3,1,13,1746100251755262078418419712],[4,3,7,-41629043201084142427012333568],[4,2,9,-163671148473987816683793809408],[4,1,11,-52515994478137108932597907456],[6,0,10,2479224632449901732242128896],[5,5,2,9398115305394422489635956457472],[7,0,8,3070641279739150614778609664],[10,1,0,287158313076549171748376936448],[9,2,0,28544403395196756003325535584256],[10,0,2,4090633348629351688644329472],[11,0,0,8150629078303579504426090496],[8,2,2,1580950479803396549327036874752],[9,1,2,206974099381856812017565827072],[6,5,0,99470407960505567649696902545408],[6,4,2,14296629283199927762978502344704],[7,3,2,-18251102262542923583460785258496],[8,1,4,52461532071361502586433699840],[8,0,6,3993119266394769639939768320],[8,3,0,-188960273087564872370250242326528],[9,0,4,1551260373809143339609489408],[1,0,21,2064574137647180859983265792],[3,2,13,23068891494191061094199459840],[4,0,15,660673825717429654438019072],[3,0,17,813302737300417870567571456],[7,1,7,-23833972793889350440431124480],[2,0,19,51961973724812070906494976],[4,3,9,-84739734131687079083054727168],[3,1,15,662182861460511459003858944],[2,1,17,-6090560884787325998293057536],[4,2,11,5773213822694038997945024512],[6,4,3,-14192581198447601315730790809600],[5,3,7,79471239215004670058678976512],[6,0,11,1904097868172176948105052160],[6,2,7,-15214482867791803183039250432],[5,2,10,16289294479503002976900874240],[3,0,18,685599323707917675719032832],[5,3,8,96197857149649807340789039104],[1,0,22,1149802667165421781295038464],[0,0,24,666228871113487958191112192],[4,0,16,-12206827730977069377519616],[6,0,12,-411817683130395290599686144],[1,1,20,-660745040451299864332992512],[4,2,12,-1266608891075302121736765440],[6,1,10,-8893738283969410988018499584],[4,1,14,-2675669667149974806644916224],[3,1,16,-2257420386531453016574263296],[2,0,20,1253269112801013079249780736],[5,0,14,-161492692094467244799557632],[4,4,8,62769090888151764156668706816],[6,3,6,650759632408995614385527324672],[2,1,18,-1198257176198673302915383296],[7,4,2,-10477208529541042523340028248064],[7,1,8,-14706350782970457574065831936],[2,0,21,159619078461896565735817216],[6,4,5,-211731727701858600269838811136],[7,2,7,28783583433948802716023128064],[10,0,5,191693321219355921249992704],[9,1,5,354256402485922617878380544],[10,1,3,21595909472125753204951482368],[11,0,3,-160922744099400528791863296],[7,3,5,-238925021798790640680432566272],[11,1,1,5912780158768993477295341568],[7,5,1,78850398176112232982474915840000],[8,0,9,148446751216427615456854016],[6,5,3,5855681729360542443813608620032],[10,2,1,650227305619855368924245786624],[8,2,5,50793164262573040596968013824],[12,0,1,-133991438290624846869037056],[9,0,7,389292916825058362011942912],[0,0,26,100389069048093144145461248],[9,0,8,91611748219569982410850304],[1,0,24,151074295896903201889189888],[6,1,12,-1025258755590349015826300928],[4,3,12,-3190969850855610752962658304],[5,4,8,-85870681864013768650076979200],[4,1,16,148232389795489652504788992],[5,5,6,80037458960119144090272006144],[4,4,10,-8485762273924819401723346944],[1,1,22,-67373251466340189016686592],[5,0,16,-21600331931617372957310976],[3,3,14,-338865381600446719050383360],[2,1,20,-51131636088007093146091520],[6,0,14,-99769647825556713341190144],[7,3,6,-39679625550870767461279465472],[3,2,16,694427858869424956314222592],[2,0,22,79764670006467030299967488],[8,3,4,-213621981048875184824164286464],[2,2,18,383102428110727665250467840],[3,0,20,26281851403043179226726400],[8,1,8,-1808864792647048993848688640],[7,0,13,-15455700777476350774607872],[3,0,21,-88641186972444464573841408],[10,2,3,-68303883511218213985965834240],[10,0,7,62168704267534769514872832],[5,1,15,-217382608009090361745997824],[10,3,1,-5063790570197501556863335923712],[11,1,3,7563628221556483995906080768],[9,3,3,-1002643320885285281866478256128],[6,1,13,-811427021257465404697083904],[9,0,9,-9060926860648223894142976],[7,6,1,265682784054286942864286303649792],[9,1,7,37930431273307109232476160],[8,5,1,106308534635714926652098177138688],[11,2,1,-884976589013835642410712956928],[12,1,1,6845539278974891341916405760],[8,4,3,7665157867532158048392819245056],[8,1,9,-549137979718303354869252096],[10,1,5,5918147933463839220397244416],[3,1,19,69432271861293215446466560],[9,0,10,2825780055959391021563904],[11,3,0,-4046508890136176032365366214656],[14,0,0,34188791272626630755876864],[13,1,0,11485506066521260616383987712],[8,0,12,5520679927798266933018624],[8,6,0,55174601982155133818937127469056],[10,3,2,-791429484319954804498161991680],[11,2,2,12470439259203914105440174080],[12,2,0,109275655128612748711803486208],[12,0,4,-37664099741990804357382144],[13,0,2,-25944915598562010008125440],[10,4,0,-6882225492155828071629450117120],[9,5,0,28466298899322418539065140838400],[12,1,2,3558377773385361194953474048],[10,0,8,9926572466565428610596864],[11,1,4,2481189645848802981757059072],[10,2,4,6062419073182203299349135360],[9,3,4,-112114744858814261318035439616],[10,1,6,622417213916027021030326272],[8,5,2,-2556463923581439329631488442368],[9,4,2,1047525184686531785333198028800],[7,7,0,-75311766911244768370589370941440],[8,1,10,-82715821836423946443948032],[7,5,4,382042601403648645654506373120],[3,0,23,-32787380579892426906271744],[9,3,5,-35923033500051793062884540416],[12,0,5,-11806161994825432997822464],[9,4,3,440944898663947989794884157440],[9,1,9,-40823204835496117250555904],[13,0,3,-21444916548196546339930112],[13,1,1,-2590830178603793421457948672],[10,0,9,4591051517265707796529152],[12,1,3,1171293190783843602586927104],[10,1,7,274164743762882657746157568],[11,3,1,-2727191419825547994498129199104],[11,2,3,-6891361421214932575912460288],[10,2,5,2895544100348967509500624896],[8,6,1,114402154799921159523955720060928],[11,0,7,7262834403656831646826496],[10,4,1,16695145944845353269536279756800],[11,1,5,1135688797553685317059346432],[9,5,1,89524521773098915380851797655552],[10,3,3,-154316891405080110572018597888],[12,2,1,-323714352756913502606313127936],[7,6,3,1248060097909964961643442995200],[3,2,20,-31838092100962339965108224],[11,0,8,1931976036378056274739200],[6,3,12,-226920534588886748284059648],[5,2,16,-14110098493088129016135680],[7,4,8,17318500340090276181612429312],[3,0,24,-10303544278723983621226496],[2,1,24,2755849941337046415048704],[10,0,10,-959911178337458528976896],[5,0,20,-9808511286101590868492288],[7,5,6,216315714175564381005610483712],[6,1,16,-29950762948856619122819072],[8,0,14,2629680730412237390348288],[3,1,22,-23605257783636099191537664],[4,0,22,-9455690471682653173055488],[0,0,30,1686675504022436821598208],[4,3,16,-110363925120990441264644096],[1,1,26,7443555115528269957431296],[6,0,18,-10509339669811350690856960],[3,3,18,-80968704915524160468287488],[4,2,18,11248926374345775809298432],[2,0,26,1304654130219424824688640],[8,1,12,51436549759007444294434816],[8,3,8,-5522577377288904071385710592],[1,0,28,7148083294225055801671680],[7,1,14,14120565101561478473842688],[4,4,14,370820166291052554780409856],[5,3,14,-251540127455952806887817216],[6,1,17,-11226948829667489837219840],[9,0,13,-1294068995573324667944960],[5,0,21,-5631935869110545656315904],[8,3,9,-3899442981595972935069204480],[5,4,13,-324147884416115275282251776],[8,1,13,-65972104464799457412644864],[9,6,1,-4473105028810354715934416961536],[15,0,1,-4073169920464123125039104],[11,2,5,-100990283429099669028864000],[12,3,1,-344087300367322915538506612736],[7,2,13,96700124437843989112029184],[9,5,3,-1036869799624836601251023028224],[13,2,1,60043993476237515676333375488],[11,3,3,99642927772944409288826159104],[6,0,19,-4657407413683991512875008],[14,1,1,539957303325295710536990720],[10,1,9,77898207490031284138278912],[11,4,1,-8431242263048615631447232872448],[8,0,15,-5339673804703546778583040],[10,5,1,17438535785395687577046982066176],[10,0,11,815224764450676165050368],[8,7,1,116077422852962072878026739154944],[11,1,7,-53594529647807066305200128],[9,1,11,12139414281447836265480192],[12,4,0,1425061744824447051564194988032],[13,1,4,147775835925765462933110784],[9,7,0,-38183482014319040534147980328960],[12,2,4,175215200637198900750450688],[12,1,6,77024678522588695671865344],[12,3,2,-64446819837916519211749867520],[15,1,0,598239143246856048101818368],[13,3,0,-167325430775786214978834399232],[15,0,2,-2811124076150521319129088],[16,0,0,236047736086524304818176],[11,4,2,21618155158625019219622756352],[14,1,2,147288919812544797465378816],[12,0,8,-641123349055085802946560],[13,2,2,229557056717607108576542720],[13,0,6,-1845906662783776362332160],[8,7,2,-1280954476148001801168870178816],[14,0,4,-3098961251648049206263808],[11,3,4,-15706734765611668114839175168],[14,2,0,842778866081056382194286592],[11,0,10,-525001093028381989011456],[11,2,6,34128640274516128225558528],[9,6,2,-483652678884071636990490050560],[11,1,8,20458236172015737233211392],[8,6,4,-229380389027463173858268282880],[10,5,2,-30833061976551429887812960256],[8,8,0,22468661871204153731052193447936],[10,4,4,16865572461565377274093502464],[10,0,12,-509885453706966245310464],[9,1,12,-1669589850924194732179456],[11,5,0,14312115036476020405114217955328],[8,6,5,19122044677862662667461722112],[8,3,11,224482401884927557338398720],[8,4,9,330277443975451746150383616],[15,1,1,72305600091419891411714048],[9,3,9,-243771641500789598532403200],[11,2,7,74786154103628460833374208],[16,0,1,-1381149941025992605696000],[14,0,5,-1281890597191032575623168],[9,7,1,2837781022488397573081962381312],[15,0,3,-1471294433277911597318144],[14,1,3,67154587785053604845453312],[11,1,9,8752860360955844819419136],[13,1,5,62466654639415378464210944],[13,0,7,-800648413955234593767424],[11,5,1,339281366705168929923394437120],[11,3,5,-5939187390751380920271372288],[14,2,1,-667485734614990409175138304],[10,4,5,19805566460228436685511196672],[12,1,7,20398493846387467986403328],[9,5,5,-56263961332250343159881531392],[12,0,9,-684720972216591737421824],[7,5,9,-2208722923343363088838557696],[12,3,3,-17113679784674232686694367232],[12,2,5,224827346846734577584570368],[11,4,3,15432867570962394054014271488],[9,2,11,-54965314322687853080870912],[10,6,1,-2060069439272512773354216751104],[3,2,24,8552464366967692470517760],[10,2,10,-2104682754481947070693376],[5,3,18,-32994583228960494294401024],[13,0,8,-342342367068361083322368],[15,1,2,-19976384710817002477846528],[13,3,2,42329367120286970049820884992],[14,2,2,709046713163330622192615424],[12,3,4,9538370628566883753049194496],[12,1,8,8825608910407189730951168],[8,8,2,-24103826092019872819121062150144],[8,7,4,1427293135713680926244994023424],[15,0,4,-894303038714292125827072],[13,1,6,5892856520289501128425472],[9,6,4,991435002249475494969398525952],[14,1,4,-13804069829357701783617536],[17,0,0,-352201305261148876046336],[14,3,0,1548681164527026736805489672192],[9,7,2,-33574867942740558505780021559296],[8,6,6,203905059294445676839168901120],[12,4,2,-361263739158125745550563213312],[14,0,6,-509944516460812192186368],[11,2,8,248467713083980396216975360],[9,8,0,1544528630342320395681097607806976],[16,1,0,120304587834673049444024320],[11,4,4,-22184982564380249773811171328],[11,1,10,7949488157536722425479168],[10,6,2,-20650146002293644710040905449472],[12,0,10,-357999140574631175389184],[15,2,0,-68608494302025367592693137408],[11,3,6,1282286681112588378968162304],[11,5,2,-6577579689959634665857993408512],[9,4,8,-3537425721742500586749689856],[8,5,8,14659495103516221894859685888],[7,1,19,571743618619823620096000],[14,2,3,-86630354780846926868774912],[8,2,15,-8213197475855555079700480],[12,0,11,-75134499417387452858368],[10,7,1,7903607585712222650545729437696],[17,0,1,-292766245285149695541248],[13,4,1,354110297042729030786505244672],[10,0,15,-25615773232529982619648],[13,3,3,-1206193832306902826706010112],[11,1,11,635072791341132536610816],[16,1,1,11483335273245226687266816],[12,3,5,-882347134083592626037063680],[15,2,1,1246814798891059877089640448],[15,0,5,-286497871826414232141824],[14,3,1,-42681117579287278329285050368],[12,2,7,31505872439742430636408832],[10,6,3,-927445319230381041708466962432],[12,4,3,-62352694063672283064912838656],[10,2,11,-1717595105780286405738496],[14,1,5,10978861863139546746585088],[15,1,3,22954878052509859736190976],[16,0,3,-326293054067859827720192],[13,1,7,6340885905487235569942528],[12,5,1,-170275623779777322915939221504],[11,5,3,365718658140830093731965173760],[13,0,9,-71199628121061873156096],[9,8,1,-20737311869052153483584610500608],[8,7,5,16743859762826129954134032384],[14,0,7,-224845242974244935041024],[13,2,5,25215368542583874272624640],[12,6,0,47284353873488248714506337779712],[14,0,8,-73575960158756694654976],[15,1,4,4699033527573299022790656],[14,4,0,-986287042711930247956697972736],[10,4,8,2739028218376049390056898560],[18,0,0,-5208202540349671866368],[16,2,0,-114954074674086940745138176],[15,2,2,-176902170591324215699308544],[13,1,8,1563663203272002824568832],[12,4,4,400261386570491735908024320],[17,1,0,20453011901487712242237440],[9,9,0,149409517194854538635563036049408],[14,1,6,3668689265326741212102656],[17,0,2,-132293793633441157218304],[16,0,4,-135244621533796030742528],[14,2,4,-52422659243667068574236672],[13,5,0,428710537801260525916646277120],[15,0,6,-109713712470803951386624],[16,1,2,3955287511947821113671680],[10,5,6,40613623693886796381609263104],[11,7,0,-94124536221155426665880119934976],[11,5,4,103609087901973236736805830656],[15,3,0,-33437075240540886178616836096],[13,2,6,71396646254377072731357184],[13,0,10,-52361812855304155561984],[13,3,4,-2699726350432838606617837568],[12,2,8,-3661177851833787602698240],[11,1,12,842395413940996770103296],[10,8,0,-101985646328020671789550765342720],[12,5,2,25797496158852759221648228352],[12,3,6,559797516753852358933348352],[11,6,2,1198900786441337676030002855936],[11,0,14,-26892633205325839728640],[14,3,2,-22303350542668503755750637568],[8,8,4,-459760800542829461272499585024],[11,3,8,-159607479247617749239726080],[13,4,2,-305652051747379513569899970560],[6,3,19,-2977281259957743544958976],[10,1,15,-261894950693677232553984],[16,0,5,-51244805442661754339328],[12,4,5,-4366634851407430155751129088],[6,0,25,-32678472186952631189504],[11,2,11,10348443480699662894104576],[18,0,1,-48308814245559755866112],[7,6,11,266384221824384618175922176],[13,5,1,2340142109683019062132965638144],[10,8,1,84224003511418993364502136750080],[8,2,17,1974662020191070179033088],[16,2,1,-320597622761932858538852352],[11,1,13,595111955280543996706816],[10,0,17,-17784429173648891314176],[10,5,7,462493820082649213364600832],[15,3,1,2033808393475591082277339136],[11,0,15,-3894914371074801008640],[12,0,13,-31433108944034885271552],[11,6,3,190836713327931153540546822144],[17,0,3,-48928787379258333855744],[13,4,3,34172109835687132122019004416],[13,3,5,897718109153075564480823296],[15,2,3,175979537812328959275171840],[12,3,7,-132265544330909972237910016],[11,7,1,-49913734487653034322295875698688],[13,1,9,763483053210650737115136],[12,5,3,-216054089591267893750909632512],[14,4,1,-431821688146393481282647490560],[10,7,3,1992483745808962686059148214272],[17,1,1,9706003482514043929886720],[14,0,9,-23090571850509115719680],[16,1,3,-4952888426259687745257472],[14,2,5,-82237078634576222472896512],[1,1,34,6535616997901188726784],[5,1,26,-175174479572738439643136],[11,4,8,483371405441749136516841472],[8,8,6,17441389977035339734498410496],[10,6,6,16443735895455571422383964160],[18,1,0,9443359561944316271132672],[17,2,0,235897993025406208411959296],[7,1,22,-27874133245764489445376],[15,0,8,-14709352229869983891456],[16,3,0,-35925822734659021546132078592],[9,7,6,5598185096737922234091307008],[16,2,2,-10719625348569071517433856],[12,4,6,875602398454187014607601664],[10,9,0,846791653765737161718424265555968],[13,6,0,-44922580993401551614069836873728],[15,3,2,-3652542879073665398484238336],[12,5,4,14677979611620269443040411648],[17,1,2,-3532616342218123918704640],[16,1,4,1637785371072304525606912],[14,2,6,27408188450987458676391936],[13,2,8,5417191251934093212909568],[14,0,10,-16987004693930976477184],[14,1,8,346621862392626210144256],[15,4,0,92377048385547933794466529280],[11,5,6,7372326552040947656710684672],[13,0,12,-11597111674221933625344],[11,7,2,6557797856143505612846862958592],[16,0,6,-21911084866113950973952],[15,2,4,105288099734567624323891200],[15,1,6,1579948891583795811057664],[13,1,10,-1658521173415837040640],[11,8,0,-517667789099462267932420381605888],[14,3,4,-778884578920767252359806976],[13,3,6,-108659894417651387751989248],[14,4,2,-109103224414025278639659024384],[17,0,4,-32170942788049301405696],[12,7,0,-303011807713100738741810881363968],[11,1,14,137668316168089910640640],[12,6,2,4348658710980940091510898032640],[13,4,4,-16242500889887436966876676096],[1,0,37,-552696446325852209152],[8,0,23,-6849626381360518135808],[10,1,17,-26823790442601445851136],[10,3,13,2955961894190004849082368],[5,2,25,-41649994519404146065408],[12,7,1,-14020046720970624633110043557888],[8,4,15,-1134100617734084431446016],[5,1,27,-8877380538684253667328],[6,5,17,-513014354462375499792384],[7,1,23,-9463929356879273132032],[6,2,23,-55366360149442573631488],[6,4,19,264198207721817289785344],[9,4,13,-1468566583891968797966336],[2,1,33,4990250395737197117440],[11,3,11,957414439450294970482688],[9,1,19,-23168930318244688953344],[7,4,17,979379418630189763002368],[8,2,19,-1249847293657460244480],[9,5,11,-56119697448311656533721088],[4,3,25,-24815710670479243083776],[5,3,23,-9229792424550331318272],[8,5,13,-12132028669672114060525568],[6,0,27,-7942983071010339684352],[8,7,9,110834848323513992343453696],[5,4,21,13931573019625612378112],[7,2,21,-32527617225321370091520],[7,0,25,-8591028521056268713984],[4,1,29,-4866866564625876385792],[4,0,31,-3995927728343446192128],[5,0,29,-3990791887245009747968],[6,1,25,-19294280812936384479232],[9,2,17,-125608239374883386032128],[10,0,19,-4046183155256044027904],[4,2,27,-25256736526369409728512],[9,0,21,-7080809226345117646848],[12,3,9,5807579348245353154478080],[7,3,19,288981395413581686636544],[6,5,18,2390713001287515897856],[20,0,0,469936212090087276544],[12,3,10,-1643415569130471892713472],[7,6,14,-40798805326827702190080],[19,0,2,-3447001187557521227776],[11,3,12,-205527556536906511548416],[13,1,12,37416268802040050745344],[14,3,6,-20142419904638765146046464],[19,1,0,380771735362870620192768],[8,7,10,1858041715107374540259328],[18,1,2,49924865719296505937920],[16,0,8,-2195492484926954274816],[17,0,6,-2893861897138277449728],[18,0,4,-3303433660660096958464],[10,7,6,3948117188961080310960750592],[9,8,6,-4592192065804379082809409536],[11,4,10,-1233711437703565333757952],[10,9,2,259854067442143117595677556736],[16,1,6,100516545821405253468160],[15,2,6,908255851742651721187328],[11,7,4,1995479654559747046624985088],[15,4,2,-2785093917788453135468986368],[17,1,4,115034166426366438801408],[12,4,8,2692637210970722316320768],[11,8,2,-386133654012540621942987685888],[15,0,10,-1904909702950661652480],[11,9,0,1447087243902140565040398336],[16,3,2,-91451713727255573839216640],[17,2,2,1074167559138430102274048],[12,5,6,641918949424793534379065344],[14,0,12,-1260611639866310524928],[13,4,6,-9284189655424566925721600],[15,1,8,49691849122419094585344],[9,9,4,-1919873080002166371339206656],[16,2,4,1977898340912785944215552],[12,7,2,80371644964891992349225254912],[14,1,10,24758979340004640161792],[14,2,8,623832939844192591413248],[17,3,0,-144014643242086715648638976],[14,5,2,-25704949668324695986510233600],[9,7,8,595804455194232805436424192],[8,8,8,-599594080629898432244350976],[13,6,2,74009621995722683470684618752],[12,2,12,-118788316013472748929024],[10,1,19,8307763741902187266048],[12,6,5,-3073797049516528698069614592],[18,2,1,-1440722721892936332607488],[17,3,1,-7518749154042817640660992],[13,2,11,59257295118814742052864],[16,3,3,-29295243554664060985278464],[16,2,5,934048170765198582349824],[19,0,3,-1216679580915641352192],[13,6,3,40745524608703972494360444928],[16,4,1,-3007671031129522908216426496],[15,3,5,-21706670549388915199967232],[17,2,3,960508006411004360523776],[14,1,11,9959673010935564337152],[19,1,1,2606483605334930751488],[13,5,5,-650387437824496801241104384],[18,1,3,-18311577869360845291520],[15,5,1,-70425963481821381323833475072],[12,1,15,1955705689788974891008],[12,8,1,4163816591764115967869018177536],[20,0,1,-1110490489024513179648],[13,0,15,-92697540746224009216],[18,0,5,-1306365258297697107968],[15,4,3,319919262295445323676385280],[17,1,5,16950731781690907164672],[11,8,3,217760365470168667238235635712],[14,3,7,-8013383726619859080970240],[17,0,7,-1119344000118496165888],[13,4,7,4691333834050827286740992],[14,6,1,-865524653724923314890617126912],[16,1,7,38161826466632113848320],[10,9,3,511825708057447148723453820928],[14,4,5,240621311990715723882168320],[15,0,11,-503812249341851533312],[15,2,7,90059160282024021852160],[13,7,1,-1510526068768211182070708305920],[14,0,13,-84995394539116134400],[14,2,9,340614194952344426250240],[16,0,9,-468745134993378902016],[14,5,3,278307232565237115806285824],[11,7,5,27580810949455016552724168704],[7,5,18,44669074366412263260160],[6,2,26,634999890595181494272],[12,1,16,-2643372259559607369728],[18,3,0,-2159795833433747858864996352],[4,3,28,3591780938579243433984],[6,0,30,-381450969969741529088],[16,5,0,369320234284572723517226745856],[21,0,0,162931336502258204672],[14,3,8,2592010107824084554350592],[13,3,10,1276947650366898983403520],[11,3,14,185670386249147753693184],[14,6,2,223653548353014750514811764736],[5,2,28,-457650185860669046784],[14,7,0,-1076919168748391945301038989312],[16,3,4,10727786371330539624857600],[12,9,0,-93661341961227079981800624226304],[9,1,22,-1633514694951795163136],[8,2,22,-7536609526934300262400],[10,0,22,-210911256303705096192],[10,3,16,94022491445852802908160],[12,2,14,-27412916944174441299968],[7,1,26,1138029601918465081344],[15,5,2,-16434568879150463170587394048],[8,0,26,-314278600280408260608],[17,4,0,1093559476878017566901010432],[7,3,22,-10832155321406828052480],[15,1,10,-4477559927460805476352],[15,6,0,885526185438063457020330115072],[11,10,0,194004027673090945762659632414720],[11,2,16,-4236625736370364612608],[10,2,18,-3188004371898571423744],[9,4,16,282842233344903023165440],[9,2,20,-12872129005082453737472],[11,1,18,-1580399264850148851712],[19,2,0,40308895225366377729622016],[11,0,20,-57708276157620895744],[6,1,28,88323471807067389952],[8,1,24,439360926539384225792],[13,8,0,-51788524645530297612487897382912],[9,0,24,-518686840018281037824],[16,4,2,-5377522445137671068334424064],[9,5,14,-544134729962332123824128],[9,7,10,-16744127950109046732750848],[5,5,22,-17401408623826283003904],[10,4,14,945795109383885910179840],[7,0,28,-363587122032651665408],[15,3,6,-2820831723659523556114432],[5,1,30,-823765178786743975936],[9,8,9,-50972970923673738331291648],[13,6,5,23034856149000143241216],[20,1,1,-1728871952807774650368],[10,2,19,94312697718352543744],[11,2,17,-67717725975582343168],[18,3,1,-4469339603521302056402944],[21,0,1,-113355268610510651392],[20,0,3,-124247574402703294464],[12,9,1,-228158737861844686854888095744],[11,8,5,-2023451795067981896391589888],[17,4,1,192768085035322862433468416],[15,0,13,-38725893676913999872],[12,7,5,110738501172689444200775680],[10,3,17,2784968601270708338688],[16,0,11,-64656504994753961984],[19,0,5,-113601080973477183488],[15,3,7,-601675877388710876020736],[14,2,11,12386097784285328048128],[19,2,1,-19704274737114034208768],[17,1,7,3218529296917837905920],[14,7,1,35141851549760752926664425472],[17,2,5,32594600102923824267264],[19,1,3,1144320164224062586880],[16,5,1,2043337659095759672479580160],[18,0,7,-93429238379408965632],[16,1,9,1500603604769801502720],[18,1,5,4003774602935950901248],[13,3,11,36719128143498529734656],[17,3,3,-3330251683320286551212032],[14,6,3,-113459531768288721630134272],[14,5,5,-22595061781328771822911488],[15,2,9,16108951499457607761920],[16,4,3,-48900581166840093033365504],[16,3,5,-1567210818352968068235264],[15,5,3,141058169863554870726885376],[11,10,1,801004884473391228788085358592],[15,1,11,1173429495650509520896],[15,4,5,3838650023904629827305472],[17,0,9,-72874183062609256448],[13,8,1,-77597581841531918722808152064],[10,9,5,2003853366260234702100103168],[14,4,7,3307255031677695146590208],[14,1,13,1435126196805750226944],[13,2,13,-1551358344382112595968],[3,3,32,9298329240037134336],[20,1,2,-740145082273116323840],[5,3,28,160126554816274432],[11,10,2,19323548100924845318131941376],[17,2,6,14742979295618227240960],[16,5,2,-48447380549875667604340736],[18,4,0,19083695936255163887517696],[14,0,16,-7580920621923322880],[17,4,2,3804690209990548255670272],[22,0,0,30773397328245686272],[17,1,8,1027481900860782936064],[15,6,2,186178912204409931414110208],[15,0,14,-9330777448766806016],[14,5,6,2124709378433099191287808],[20,0,4,-33162922619400552448],[16,3,6,-319254698042828880084992],[8,7,14,19338549861583482257408],[12,1,18,-5307345313263150080],[16,1,10,688001566687378276352],[17,3,4,-602121290563357314646016],[12,9,2,24940071822312554884149280768],[19,0,6,-29854772013712613376],[14,6,4,56357280849086233400311808],[19,1,4,797450872755671531520],[11,9,4,267737764398881221782798336],[16,2,8,8364214871036996354048],[19,2,2,41857326884096684589056],[17,0,10,-14404170368691181568],[16,4,4,-3057146264339458237136896],[15,3,8,-104600945043846346047488],[14,7,2,2862221076779617769979117568],[12,10,0,-1040968256657146645273859063808],[18,1,6,1233916785770561536000],[18,2,4,19006060774643921321984],[15,5,4,-14383886054817184278904832],[15,4,6,-235064914963559897628672],[15,2,10,1542408857818511441920],[20,2,0,-103015348426266694909952],[21,0,2,-37855604852377862144],[14,4,8,478107908566404422434816],[16,6,0,-33262150668263251920491118592],[18,0,8,-22596871493085925376],[15,1,12,211595131077787189248],[19,3,0,2446099229050351009136640],[13,8,2,11971631921066336849699536896],[16,0,12,-8796570405635923968],[13,7,4,83175312521818432925073408],[11,11,0,27277040970908056765929095168],[13,1,16,31892075016166301696],[14,2,12,174399282439285506048],[17,5,0,-2483719476588808714219159552],[10,10,4,-765599440269019031573364736],[4,2,33,57142933687596195840],[17,2,7,9718858427259242414080],[6,3,27,129941529543425884160],[12,9,3,76223271478759414001030922240],[8,3,23,31361211868295938048],[7,6,19,3392871637603694149632],[14,0,17,-6511591830751598592],[4,3,31,-12381549080375617536],[5,0,35,-4794214876122958848],[5,2,31,1790070312292352000],[6,2,29,-15410612478848653312],[5,4,27,-124631629207671324672],[3,2,35,39046269136369754112],[4,0,37,-7012670496666805248],[4,1,35,5670943473253376000],[7,5,21,-4502608845384612577280],[8,7,15,158527743477055477514240],[2,0,41,-10191052542313814016],[11,6,11,3864157541801434474872832],[3,1,37,1992322834986225920],[6,4,25,258398156344028954624],[1,0,43,-5715519338760195072],[2,1,39,-13475271367564580864],[9,8,11,2658632040270602415636480],[5,3,29,-135100885725287284736],[12,1,19,-11182909256202045440],[9,0,27,-2706186302836645888],[9,2,23,129698741712086237184],[3,0,39,-7002211063560084480],[12,2,17,543681247092308246528],[5,1,33,-2955057341994513408],[7,2,27,9839485446379368448],[6,5,23,120829877555973029888],[11,7,9,18890358462391622662356992],[11,1,21,24912932351287787520],[10,5,15,-215704240259074785017856],[10,1,23,79601326999694475264],[7,3,25,409185390728655011840],[8,6,17,-4931059605849879085056],[11,4,15,-34003482752902450118656],[9,4,19,-4338942295630907179008],[10,4,17,-7713539706356995457024],[9,5,17,-52435331142012958146560],[8,1,27,5913951467189542912],[9,1,25,37701995945101172736],[10,2,21,766861351713142996992],[11,10,3,-201262668556491937422021492736],[11,0,23,285460620964102976],[11,2,20,-15665132084023437312],[14,8,2,-1241355032707953228572000256],[6,4,26,20436094118827515904],[20,3,0,91270331711388737601536],[16,7,0,31478079540803468021060337664],[21,2,0,-7607072179654323339264],[9,0,28,66088990235131408],[19,4,0,15704304959218303769772032],[17,1,10,20770089749141311488],[16,6,2,103556995109060580300816384],[19,3,2,-85837317678568898035712],[19,0,8,-1219611852266445312],[22,0,2,-2270394086946475008],[17,5,2,-16180960296658131444826112],[12,10,2,-9401146119221004340616495104],[23,0,0,3970938345167669760],[15,3,10,570206417036716539904],[18,4,2,-248363505626558899421184],[17,4,4,721158851800395069521920],[16,0,14,-446456926786256896],[21,1,2,-107151050289644601344],[17,6,0,1012679673924952762380976128],[14,3,12,314111623079110377472],[15,6,4,-1132647512405444673929216],[17,0,12,-726441453887996800],[15,2,12,305389712269917945856],[13,10,0,1345817018882841204193904033792],[18,5,0,-977290213110791997510123520],[20,2,2,1421043157118671650816],[15,7,2,-672590583516490983320584192],[11,11,2,-4187271658925436658476122112],[22,1,0,-395153452342785212416],[19,1,6,68613350002149351424],[18,1,8,48483699013423472640],[15,5,6,98805149279474944049152],[20,0,6,-1519126191872119040],[16,1,12,17993224889110472704],[15,4,8,81393407744026769096704],[21,0,4,-1664387591610599936],[20,1,4,52523845957542084608],[13,4,12,-4396534452978867240960],[13,9,2,4369567601955808770533621760],[14,5,8,-287293099236507716157440],[19,2,4,1742138799228393357312],[16,3,8,-8195276620361397960704],[11,8,8,6289827823203115130159104],[18,0,10,-887558421528556032],[16,2,10,282583926653364469760],[18,3,4,-23432096822759700561920],[15,1,14,18543529930546651136],[12,11,0,-1312636523464488500517025087488],[14,2,14,8611239183908375552],[16,4,6,-79443695763909672697856],[17,3,6,-26484327016872240218112],[14,7,4,35413264371031715818242048],[15,8,0,-97074905695450617248892321792],[5,3,31,-1270094997725366016],[15,0,17,-141910914027863856],[13,0,21,-162814176016713792],[13,8,5,218695205469775278488158208],[3,0,41,-181810296255526816],[5,2,33,611068196472917760],[15,2,13,60068086537748578304],[4,3,33,178791103262225600],[10,3,21,-49263306845680369664],[11,2,21,5343350923267829760],[18,3,5,1797628096179463258112],[3,2,37,438479853161513024],[6,3,29,-2829587330992911872],[14,6,7,799357647018594565881856],[7,6,21,18512714170321608704],[4,2,35,557738207321567872],[6,4,27,1138780512721663616],[2,0,43,-203875672588180128],[13,3,15,-240119828588436914176],[5,0,37,-132892814841104736],[6,2,31,1616820319326078976],[10,4,19,-14308963705090985984],[7,0,33,-141232340270849200],[14,0,19,-70410489706040544],[11,3,19,-74157934873784647680],[6,1,33,226693386520010400],[15,1,15,162750328297719776],[11,9,7,-36414223947725982530535424],[17,3,7,-8305997063180586582016],[10,7,13,-47712327222837817376768],[6,5,25,22707704930177318912],[9,4,21,-65746862164991270912],[7,4,25,6093414968680835072],[2,1,41,-388825971653678464],[4,1,37,62905566680306008],[7,5,23,27840027077502242816],[11,1,23,46535528601638952],[7,2,29,1114359626606138112],[4,0,39,-143674800898768720],[5,4,29,-1358113711081633280],[1,0,45,-1358500923288325],[9,8,13,-71254757652296756101120],[6,0,35,-120606187779446752],[11,6,13,20919080052147835895808],[8,6,19,-272881389046096297984],[14,3,13,-375886650852649730048],[8,2,27,901306312945573376],[8,3,25,-8761173370610879488],[8,0,31,-132997690485497824],[12,6,11,-102931861501328295460864],[3,1,39,-90162355974576496],[14,5,9,-190119345924074331176960],[4,1,38,38237247194177200],[8,2,28,355252271184481920],[11,1,24,-105498325655838032],[19,4,2,191460985727502149222400],[11,9,8,-2641645023540556574228480],[12,3,18,4079617561995109888],[21,3,0,-58756844819391226839040],[23,0,2,-60092375347446912],[12,1,22,-308301456996963200],[15,5,8,3416951693130143891456],[16,6,4,-2522263108754836480327680],[20,4,0,2876344552245892114022400],[22,2,0,-1616186054221072433152],[14,10,0,101968093142410545439648514048],[12,0,24,-22596379988339008],[15,8,2,735416398979549440610664448],[19,3,4,1040158886986115973120],[18,4,4,-89196605335221890449408],[19,5,0,55609013825769371628208128],[24,0,0,257543917911795456],[17,7,0,-2635249681615131375155806208],[22,0,4,-22305655202162336],[23,1,0,-30445345290226749440],[19,2,6,-65939213981809786880],[20,3,2,-23805878630783263965184],[17,0,14,-9774366257408510],[15,9,0,-1598531585518022219190501376],[21,2,2,220779618580640071680],[20,1,6,1903362359390701568],[16,7,2,7841916164485824091521024],[17,1,12,284050626282613280],[17,4,6,-17729664772564662091776],[15,0,18,-4161843429694065],[18,5,2,3175053034232014193033216],[15,7,4,11245727465526459312898048],[16,4,8,-916113898476313247744],[17,6,2,-12604288790359673000689664],[16,0,16,-7259712939928803],[18,2,8,45788478675598295040],[19,0,10,-13542201919579922],[16,8,0,-58087962213219234272879050752],[14,9,2,-1205869767019603785269903360],[21,1,4,2291631378209633280],[14,4,12,731779365956471357440],[18,6,0,946846967829495486615650304],[18,1,10,1592042874035057664],[22,1,2,-8421920226987869184],[19,1,8,-169997434770554048],[20,2,4,-49328448501264236544],[14,6,8,11109260085153551613952],[16,5,6,211759254624185209585664],[15,1,16,-102806408341368704],[12,12,0,204712223818948941368214421504],[13,11,0,-29678047515490488854528393216],[15,3,12,-62518758576707207168],[13,2,18,634284176804454784],[13,10,2,-842353170865642649786777600],[17,3,8,-697972277765913051136],[14,8,4,74711763449946324110147584],[16,3,10,69820146124340912128],[14,1,18,225520079245640160]],"angular":[[0,0,-20769187434139305902435966889492480],[1,0,-47588186769834375794693213201104896,79313644616390700111464983506714624],[0,1,-26475623002035433700830188308267008,92664680507124336159240930568699904,-113256831730930074186382900388167680],[2,0,-61490914126135977285783806936088576,368945484756816859838882821932318720,118426945724410753850471556262658048,-444101046466539649021423627158945792],[1,1,-39157974496826943965059464193638400,358948099554250059266495367224492032,-709919574673964938992120953374244864,-406807846161484453196223222546169856,858816564118690835938788091673706496],[0,2,-24205075299498176633987929017942016,314665978893484887812895407456911360,-1122697134570590957198816759148183552,-470542181400908690065158476887228416,2195863513204246013873652043501010944,-935275200068476438497253965711802368],[3,0,-68048388497166943194026087555268608,884629050463174199902198875207761920,1149261672396609552463270141208035328,-2937422103461059423350940198649200640,-1791940897092083033552990338629500928,189163318641304262253481381687459840,2583318452207283492695395392727023616],[2,1,-49222807623308624624843320467652608,861399133407903061533698621637132288,-2441998178200821549954780268515557376,-2493955586247649524778031692856164352,7170122310461977183619724380290940928,885200285242219618547527120926539776,1991700641794996613595641899164631040,-5975101925384980986349770316909117440],[1,2,-36006433814131430950908766149672960,816145833120327358303220997086511104,-4256427226898376614127269781839020032,-2688605413794842896059205982537908224,16674785091616416778308077005127548928,-6599304197496403531233196133524176896,2199768065832143463230855818210443264,-14176283090918195893094316497707204608,8138236589230816160850440952387469312],[4,0,-72884291715332713060376814953693184,1652043945547660809575876558996897792,4729380706862040612762375026462687232,-10446748479198588150760936817337303040,-16736392912411325137737682940332081152,701848735036623083925345245945921536,22135229335769693117449288537497141248,14612850585890318551272784057958662144,-1836270906957136267970346339193061376,-14743322466121422426643465147915436032],[0,3,-21855998921003333513143688336769024,622895969248582804909233367943217152,-4510228221781296818818428988886614016,-2487258210541245798445774175054331904,22882775536978703169762297688960794624,-16563297268714917990641486076366028800,2404349603523267472835677441304297472,-24844945903072322678747676113629085696,30366044992644004510259850632558018560,-78387582013761810071552,-7872678331426232267848813335644471296],[3,1,-53562755790958611514228938886873088,1526538540041462202610867458241724416,-4891073126019367751518306304142606336,-8406376950520107089938977126703169536,25576215890165849271322626292765949952,16909739960907954380178253837571719168,16753239727938867833310213499894366208,-56680637192826794189926091500770295808,-24923764214687646983991531436098191360,-10915891249613183174078390262004973568,2688322142213265368661376893364207616,42450688192939823861245586486698442752],[2,2,-45387097472419261054950178656616448,1588548411532907409232968757530329088,-11271129205636148674301632506224443392,-9011229977325408761630515976084652032,72209611325816821332987654923219894272,-26341443306431377852443213703799635968,17001250261522106168922755979527847936,-138528705834618495820518078358333947904,74651580366433304513277549983024807936,-10389652937596742308498367674195116032,6327854464050322784217512570964148224,85426035264681115487859667933446799360,-61696581024491736241890859378827853824],[5,0,-76894092496401028372057250705965056,2691293237378155630589009034032971776,13499185127170113071191531880638840832,-27489638067511279131585439987570573312,-81379581225502975507181188064726745088,-3905618669296000062352305002620387328,102140986199567900133496263804121513984,161097870329167449671952449572901486592,-2386107721659512669851841594359021568,-155546781367767070762113584179674349568,-1371733104623607169300551414644211712,-103597649323542993954332977663997640704,13374397770079451363105217158326517760,82952271100844875792733170154749296640]],"poles":[[17601195354529304163342556596273152,0,3,5,140367328226231572440197103616,60035918739763836311635492864],[17601195354529304163342556596273152,0,3,5,401049509217804532896988397568,640977809683184288303989915648],[17601195354529304163342556596273152,0,3,5,1145855740622298725736033288192,1018365857532355773653571338240],[17601195354529304163342556596273152,0,3,5,3273873544635139377231510372352,1404068882986689014652941107200],[17601195354529304163342556596273152,0,3,5,9353924413243255685204288733184,2349574861894136896292585996288],[17601195354529304163342556596273152,0,3,5,26725498323552160387326432772096,4236862128295485997435852947456],[17601195354529304163342556596273152,0,3,5,76358566638720458249504093634560,5939970782385070060902193037312],[17601195354529304163342556596273152,0,3,5,218167333253487080186692725899264,-5880281274283196366004433190912],[17601195354529304163342556596273152,0,3,5,623335237867105861039014602080256,-150580067781984861600797052370944],[17601195354529304163342556596273152,0,3,5,1780957822477445440781631499534336,-4974768656580192807498837177401344],[17601195354529304163342556596273152,0,3,5,5088450921364130407265413730664448,30460935534633877060633736521973760],[17601195354529304163342556596273152,0,3,5,14538431203897516437548186036338688,-13696303131929274164872429898301440],[17601195354529304163342556596273152,0,10,0,20769187434139310514121985316880384,-12512658996147351913022378056089600],[20769187434139310514121985316880384,1,3,6,26725498323552160387326432772096,-194679450359824140663259136],[20769187434139310514121985316880384,1,3,6,76358566638720458249504093634560,-3846423517523345799378894848],[20769187434139310514121985316880384,1,3,6,218167333253487080186692725899264,-56384311219847581808824680448],[20769187434139310514121985316880384,1,3,6,623335237867105861039014602080256,-604263115551275031408788111360],[20769187434139310514121985316880384,1,3,6,1780957822477445440781631499534336,-18135058611357412272639024562176],[20769187434139310514121985316880384,1,3,6,5088450921364130407265413730664448,-629728329612060951145408393904128],[20769187434139310514121985316880384,1,3,6,14538431203897516437548186036338688,963222820435896341057328010756096],[20769187434139310514121985316880384,1,10,0,20769187434139310514121985316880384,-100797733969795745605885502685184],[35202390709058608326685113192546304,0,3,5,140367328226231572440197103616,-125451441171640531502775298158493696],[35202390709058608326685113192546304,0,3,5,401049509217804532896988397568,-72780128925172624261441362337988608],[35202390709058608326685113192546304,0,3,5,1145855740622298725736033288192,26755687420261573800412548582866944],[35202390709058608326685113192546304,0,3,5,3273873544635139377231510372352,36889634131640338625124931779690496],[35202390709058608326685113192546304,0,3,5,9353924413243255685204288733184,20586281599850531846699277405388800],[35202390709058608326685113192546304,0,3,5,26725498323552160387326432772096,5034520794917885324956387126542336],[35202390709058608326685113192546304,0,3,5,76358566638720458249504093634560,-4242427952244124833046653564878848],[35202390709058608326685113192546304,0,3,5,218167333253487080186692725899264,-2527026982008229361284228262658048],[35202390709058608326685113192546304,0,3,5,623335237867105861039014602080256,39000425673190387601887196262432768],[35202390709058608326685113192546304,0,3,5,1780957822477445440781631499534336,301769659898546349776483133484433408],[35202390709058608326685113192546304,0,3,5,5088450921364130407265413730664448,-197422746613081034434064316708683776],[35202390709058608326685113192546304,0,3,5,14538431203897516437548186036338688,-59413347989366402147306186226008064],[35202390709058608326685113192546304,0,10,0,20769187434139310514121985316880384,-50268198512099454392910839298392064],[36346078009743793399713474304540672,0,3,5,140367328226231572440197103616,257054303911003413550169983234867200],[36346078009743793399713474304540672,0,3,5,401049509217804532896988397568,145133725622669968868290245815173120],[36346078009743793399713474304540672,0,3,5,1145855740622298725736033288192,-44357857427968539003859188379025408],[36346078009743793399713474304540672,0,3,5,3273873544635139377231510372352,-60325125115891839657908522283171840],[36346078009743793399713474304540672,0,3,5,9353924413243255685204288733184,-31442132655306712649896873131245568],[36346078009743793399713474304540672,0,3,5,26725498323552160387326432772096,-6589372807657403664151847949565952],[36346078009743793399713474304540672,0,3,5,76358566638720458249504093634560,6516194339807182894270521809043456],[36346078009743793399713474304540672,0,3,5,218167333253487080186692725899264,2998203002077069394062352597385216],[36346078009743793399713474304540672,0,3,5,623335237867105861039014602080256,-52091370282848030260313129635282944],[36346078009743793399713474304540672,0,3,5,1780957822477445440781631499534336,-405432976219931361982537287652605952],[36346078009743793399713474304540672,0,3,5,5088450921364130407265413730664448,540427947592486168882440348077391872],[36346078009743793399713474304540672,0,3,5,14538431203897516437548186036338688,-41818133288525574791512380309241856],[36346078009743793399713474304540672,0,10,0,20769187434139310514121985316880384,-13690748573723211802029271675830272],[36346078009743793399713474304540672,1,3,6,26725498323552160387326432772096,118835716674729493458841501696],[36346078009743793399713474304540672,1,3,6,76358566638720458249504093634560,1012317137958452077167823028224],[36346078009743793399713474304540672,1,3,6,218167333253487080186692725899264,7354502430935347098097354276864],[36346078009743793399713474304540672,1,3,6,623335237867105861039014602080256,34946715707178382304321743093760],[36346078009743793399713474304540672,1,3,6,1780957822477445440781631499534336,425160674701321509865881493045248],[36346078009743793399713474304540672,1,3,6,5088450921364130407265413730664448,-603442793290557547474265271435264],[36346078009743793399713474304540672,1,3,6,14538431203897516437548186036338688,661566262532364491888140627214336],[36346078009743793399713474304540672,1,10,0,20769187434139310514121985316880384,-863221712383662852832050548834304],[38370382788668614677464541913153536,1,3,6,26725498323552160387326432772096,-300877345259907377623858151424],[38370382788668614677464541913153536,1,3,6,76358566638720458249504093634560,-2136039433218619608829687496704],[38370382788668614677464541913153536,1,3,6,218167333253487080186692725899264,-13851753616702289836660664303616],[38370382788668614677464541913153536,1,3,6,623335237867105861039014602080256,-59155897851850894017563763671040],[38370382788668614677464541913153536,1,3,6,1780957822477445440781631499534336,-695166486546031461379990154641408],[38370382788668614677464541913153536,1,3,6,5088450921364130407265413730664448,-1528652608219306703853816857493504],[38370382788668614677464541913153536,1,3,6,14538431203897516437548186036338688,2041238811067470824397722840203264],[38370382788668614677464541913153536,1,10,0,20769187434139310514121985316880384,552545870982475332696066832203776],[41538374868278621028243970633760768,2,3,7,218167333253487080186692725899264,-2077664120150879195317577711616],[41538374868278621028243970633760768,2,3,7,623335237867105861039014602080256,-5279675320356364220173104709632],[41538374868278621028243970633760768,2,3,7,1780957822477445440781631499534336,34099137562175940903744560955392],[41538374868278621028243970633760768,2,3,7,5088450921364130407265413730664448,806336639662279257443964695871488],[41538374868278621028243970633760768,2,3,7,14538431203897516437548186036338688,114690586043415120176736444088320],[41538374868278621028243970633760768,2,10,0,20769187434139310514121985316880384,-957426474503151447424509048520704],[41538374868278621028243970633760768,3,3,7,218167333253487080186692725899264,-2155778336626605696887709237248],[41538374868278621028243970633760768,3,3,7,623335237867105861039014602080256,-2781217088833523255754197303296],[41538374868278621028243970633760768,3,3,7,1780957822477445440781631499534336,-129530263805359965584068817453056],[41538374868278621028243970633760768,3,3,7,5088450921364130407265413730664448,916177055158041977142322090999808],[41538374868278621028243970633760768,3,3,7,14538431203897516437548186036338688,-2359715666215190289303049491972096],[41538374868278621028243970633760768,3,10,0,20769187434139310514121985316880384,1568662960815561333851290037387264],[46730671726813448656774466962980864,0,3,5,140367328226231572440197103616,-14889044043661252118087628607218253824],[46730671726813448656774466962980864,0,3,5,401049509217804532896988397568,-1687952066315619027750596452359864320],[46730671726813448656774466962980864,0,3,5,1145855740622298725736033288192,2074773058865563829880948513931526144],[46730671726813448656774466962980864,0,3,5,3273873544635139377231510372352,1076660791657549060626937743312683008],[46730671726813448656774466962980864,0,3,5,9353924413243255685204288733184,351185048758865114753198887469580288],[46730671726813448656774466962980864,0,3,5,26725498323552160387326432772096,77626415095444414286838995051610112],[46730671726813448656774466962980864,0,3,5,76358566638720458249504093634560,-1202339127851847747679363834839040],[46730671726813448656774466962980864,0,3,5,218167333253487080186692725899264,-7879047041662306986708053061009408],[46730671726813448656774466962980864,0,3,5,623335237867105861039014602080256,29497765698591944861018653483597824],[46730671726813448656774466962980864,0,3,5,1780957822477445440781631499534336,67500054792483614488187163331526656],[46730671726813448656774466962980864,0,3,5,5088450921364130407265413730664448,1183459166212311081163522977340325888],[46730671726813448656774466962980864,0,3,5,14538431203897516437548186036338688,47007576529643516673303069262348288],[46730671726813448656774466962980864,0,10,0,20769187434139310514121985316880384,218465583700137312061718529828716544],[57115265443883103913835459621421056,2,3,7,218167333253487080186692725899264,294230557386797450038428389343232],[57115265443883103913835459621421056,2,3,7,623335237867105861039014602080256,407874452575042236109313447821312],[57115265443883103913835459621421056,2,3,7,1780957822477445440781631499534336,-942244901130866979189237506637824],[57115265443883103913835459621421056,2,3,7,5088450921364130407265413730664448,-4024432116855358838835386372849664],[57115265443883103913835459621421056,2,3,7,14538431203897516437548186036338688,-7630355663439727449970588243722240],[57115265443883103913835459621421056,2,10,0,20769187434139310514121985316880384,6234360994736634869840723448954880],[57115265443883103913835459621421056,3,3,7,218167333253487080186692725899264,421530667254743067170042571390976],[57115265443883103913835459621421056,3,3,7,623335237867105861039014602080256,139506839475193793916719310307328],[57115265443883103913835459621421056,3,3,7,1780957822477445440781631499534336,3625363519796773485203643902722048],[57115265443883103913835459621421056,3,3,7,5088450921364130407265413730664448,-1250591363514449462274558655463424],[57115265443883103913835459621421056,3,3,7,14538431203897516437548186036338688,-6288365251666680886945718648963072],[57115265443883103913835459621421056,3,10,0,20769187434139310514121985316880384,1491421949036132378055151538143232],[59139570222807925191586527230033920,2,3,7,218167333253487080186692725899264,-528131804363779063814703974187008],[59139570222807925191586527230033920,2,3,7,623335237867105861039014602080256,-656808301240285424557274051903488],[59139570222807925191586527230033920,2,3,7,1780957822477445440781631499534336,1625106652426152700063115544363008],[59139570222807925191586527230033920,2,3,7,5088450921364130407265413730664448,14848221998495910947689222174146560],[59139570222807925191586527230033920,2,3,7,14538431203897516437548186036338688,-4879798667803675189204153786171392],[59139570222807925191586527230033920,2,10,0,20769187434139310514121985316880384,2623359410709431897453708802260992],[59139570222807925191586527230033920,3,3,7,218167333253487080186692725899264,-719937994039817619857376026820608],[59139570222807925191586527230033920,3,3,7,623335237867105861039014602080256,-221029898902283540709621744271360],[59139570222807925191586527230033920,3,3,7,1780957822477445440781631499534336,-5909547892856583204703937121746944],[59139570222807925191586527230033920,3,3,7,5088450921364130407265413730664448,-15224906383362719774674116335894528],[59139570222807925191586527230033920,3,3,7,14538431203897516437548186036338688,9943390194796034517961005716209664],[59139570222807925191586527230033920,3,10,0,20769187434139310514121985316880384,16165350616652673610701838351335424],[62307562302417931542365955950641152,4,3,8,623335237867105861039014602080256,3117540287308218622707197018112],[62307562302417931542365955950641152,4,3,8,1780957822477445440781631499534336,28462668909210755454027173986304],[62307562302417931542365955950641152,4,3,8,5088450921364130407265413730664448,807094961577102607473140104691712],[62307562302417931542365955950641152,4,3,8,14538431203897516437548186036338688,-5208219221045944810097052504555520],[62307562302417931542365955950641152,4,10,0,20769187434139310514121985316880384,4369544634003808475673924831543296],[62307562302417931542365955950641152,6,3,8,623335237867105861039014602080256,-850966594571129818527194677248],[62307562302417931542365955950641152,6,3,8,1780957822477445440781631499534336,26832090114580323612198694813696],[62307562302417931542365955950641152,6,3,8,5088450921364130407265413730664448,-166231495196520022407224007589888],[62307562302417931542365955950641152,6,3,8,14538431203897516437548186036338688,-1224835424838117249512106574741504],[62307562302417931542365955950641152,6,10,0,20769187434139310514121985316880384,1365835432902822889014827298062336],[77884452878022414427957444938301440,4,3,8,623335237867105861039014602080256,-293266325016711812337446263193600],[77884452878022414427957444938301440,4,3,8,1780957822477445440781631499534336,-712158670458562197268422058835968],[77884452878022414427957444938301440,4,3,8,5088450921364130407265413730664448,10324920001556386900940591074377728],[77884452878022414427957444938301440,4,3,8,14538431203897516437548186036338688,-11897113691380744670694013386358784],[77884452878022414427957444938301440,4,10,0,20769187434139310514121985316880384,2418258207790204848937472343670784],[77884452878022414427957444938301440,6,3,8,623335237867105861039014602080256,65027164789445983086252906250240],[77884452878022414427957444938301440,6,3,8,1780957822477445440781631499534336,-776412278238565503028108942376960],[77884452878022414427957444938301440,6,3,8,5088450921364130407265413730664448,10087998971679527791046488498372608],[77884452878022414427957444938301440,6,3,8,14538431203897516437548186036338688,-621955421683126488901616991731712],[77884452878022414427957444938301440,6,10,0,20769187434139310514121985316880384,-7551506016381893575115097778421760],[79908757656947235705708512546914304,4,3,8,623335237867105861039014602080256,482877815469578673981559750524928],[79908757656947235705708512546914304,4,3,8,1780957822477445440781631499534336,1129713696828670284918714687029248],[79908757656947235705708512546914304,4,3,8,5088450921364130407265413730664448,-13282799384137077713740261209669632],[79908757656947235705708512546914304,4,3,8,14538431203897516437548186036338688,2310565201282702719686052390371328],[79908757656947235705708512546914304,4,10,0,20769187434139310514121985316880384,10039861520698091688457038639136768],[79908757656947235705708512546914304,6,3,8,623335237867105861039014602080256,-103082948622730256459126527754240],[79908757656947235705708512546914304,6,3,8,1780957822477445440781631499534336,1259121180093803854565384243904512],[79908757656947235705708512546914304,6,3,8,5088450921364130407265413730664448,-15150344723282267101107637134032896],[79908757656947235705708512546914304,6,3,8,14538431203897516437548186036338688,11381495204367404285780258552020992],[79908757656947235705708512546914304,6,10,0,20769187434139310514121985316880384,-2408211964949892643719059630718976],[83076749736557242056487941267521536,5,3,9,623335237867105861039014602080256,-28846625456345844460540179513344],[83076749736557242056487941267521536,5,3,9,1780957822477445440781631499534336,-1868214938872481329523150890729472],[83076749736557242056487941267521536,5,3,9,5088450921364130407265413730664448,11332782038204675881069542343966720],[83076749736557242056487941267521536,5,3,9,14538431203897516437548186036338688,-22989453464813708570420522719903744],[83076749736557242056487941267521536,5,10,0,20769187434139310514121985316880384,13912286258318843632057625624969216],[83076749736557242056487941267521536,7,3,9,623335237867105861039014602080256,-20464770535144553849286373146624],[83076749736557242056487941267521536,7,3,9,1780957822477445440781631499534336,-94740653161453694579577018384384],[83076749736557242056487941267521536,7,3,9,5088450921364130407265413730664448,1274237552535444427946817606385664],[83076749736557242056487941267521536,7,3,9,14538431203897516437548186036338688,-894027361913684675469290940399616],[83076749736557242056487941267521536,7,10,0,20769187434139310514121985316880384,-259540086177955482234475914461184],[83076749736557242056487941267521536,9,3,9,623335237867105861039014602080256,11307770543192813741640914042880],[83076749736557242056487941267521536,9,3,9,1780957822477445440781631499534336,21472984397595526141267054428160],[83076749736557242056487941267521536,9,3,9,5088450921364130407265413730664448,585203495369834923717792800702464],[83076749736557242056487941267521536,9,3,9,14538431203897516437548186036338688,3189844658376515085567651313876992],[83076749736557242056487941267521536,9,10,0,20769187434139310514121985316880384,-3810356820320479277350007171186688],[98653640312161724942079430255181824,5,3,9,623335237867105861039014602080256,-20596321724760549989365567427969024],[98653640312161724942079430255181824,5,3,9,1780957822477445440781631499534336,80052095903378242344380781624819712],[98653640312161724942079430255181824,5,3,9,5088450921364130407265413730664448,-265483242974908325844051217520525312],[98653640312161724942079430255181824,5,3,9,14538431203897516437548186036338688,1181897394896803791623232738557952],[98653640312161724942079430255181824,5,10,0,20769187434139310514121985316880384,3530419325981102755372981949562880],[98653640312161724942079430255181824,7,3,9,623335237867105861039014602080256,2058646678730403598953196782878720],[98653640312161724942079430255181824,7,3,9,1780957822477445440781631499534336,3529529551654135247122139524890624],[98653640312161724942079430255181824,7,3,9,5088450921364130407265413730664448,-24795824611819904384115464831238144],[98653640312161724942079430255181824,7,3,9,14538431203897516437548186036338688,8205847815458906865945967153119232],[98653640312161724942079430255181824,7,10,0,20769187434139310514121985316880384,-5299150563057037165908498426363904],[98653640312161724942079430255181824,9,3,9,623335237867105861039014602080256,-782151181886049692520034145927168],[98653640312161724942079430255181824,9,3,9,1780957822477445440781631499534336,-937583349923163651309068642942976],[98653640312161724942079430255181824,9,3,9,5088450921364130407265413730664448,-12267952710179208682690451796393984],[98653640312161724942079430255181824,9,3,9,14538431203897516437548186036338688,5667642034260968914568158484889600],[98653640312161724942079430255181824,9,10,0,20769187434139310514121985316880384,322411110897522609220510017388544],[100677945091086546219830497863794688,5,3,9,623335237867105861039014602080256,27247065442029241677449403094269952],[100677945091086546219830497863794688,5,3,9,1780957822477445440781631499534336,-121467750087035380652082997141438464],[100677945091086546219830497863794688,5,3,9,5088450921364130407265413730664448,402462107789030902391920397645774848],[100677945091086546219830497863794688,5,3,9,14538431203897516437548186036338688,9951569386624579126429696430964736],[100677945091086546219830497863794688,5,10,0,20769187434139310514121985316880384,-826106310470466046580702941544448],[100677945091086546219830497863794688,7,3,9,623335237867105861039014602080256,-2880760061518273472727645232824320],[100677945091086546219830497863794688,7,3,9,1780957822477445440781631499534336,-5465972262091781237081577522987008],[100677945091086546219830497863794688,7,3,9,5088450921364130407265413730664448,37108618600212628175499848134426624],[100677945091086546219830497863794688,7,3,9,14538431203897516437548186036338688,12132304831102537866682743654449152],[100677945091086546219830497863794688,7,10,0,20769187434139310514121985316880384,-4680795657101470074157357114327040],[100677945091086546219830497863794688,9,3,9,623335237867105861039014602080256,1234289630155671429248900726259712],[100677945091086546219830497863794688,9,3,9,1780957822477445440781631499534336,1233356727750579035884989049733120],[100677945091086546219830497863794688,9,3,9,5088450921364130407265413730664448,17206889422989821671066068037140480],[100677945091086546219830497863794688,9,3,9,14538431203897516437548186036338688,7353020736367335537070767779872768],[100677945091086546219830497863794688,9,10,0,20769187434139310514121985316880384,3148243641672127758504814696202240],[103845937170696552570609926584401920,8,3,10,1780957822477445440781631499534336,-75156116412526130670362895056896],[103845937170696552570609926584401920,8,3,10,5088450921364130407265413730664448,-3601207545743452235733444952326144],[103845937170696552570609926584401920,8,3,10,14538431203897516437548186036338688,3126611859522369900566480580247552],[103845937170696552570609926584401920,8,10,0,20769187434139310514121985316880384,518229617331712412121480340439040],[103845937170696552570609926584401920,11,3,10,1780957822477445440781631499534336,23726858959328904115635141738496],[103845937170696552570609926584401920,11,3,10,5088450921364130407265413730664448,711789251680731973280125333536768],[103845937170696552570609926584401920,11,3,10,14538431203897516437548186036338688,1653107740982207052211194683195392],[103845937170696552570609926584401920,11,10,0,20769187434139310514121985316880384,-2387431182570253039001000621375488],[103845937170696552570609926584401920,13,3,10,1780957822477445440781631499534336,-10473772907928229349796683448320],[103845937170696552570609926584401920,13,3,10,5088450921364130407265413730664448,210833873330933609916127414059008],[103845937170696552570609926584401920,13,3,10,14538431203897516437548186036338688,1300358559993814595331263261835264],[103845937170696552570609926584401920,13,10,0,20769187434139310514121985316880384,-1494868362568102952680420781588480],[119422827746301035456201415572062208,8,3,10,1780957822477445440781631499534336,9436129052178731943455913580429312],[119422827746301035456201415572062208,8,3,10,5088450921364130407265413730664448,58795223365322024421915257160597504],[119422827746301035456201415572062208,8,3,10,14538431203897516437548186036338688,-33895596934204769694110298199293952],[119422827746301035456201415572062208,8,10,0,20769187434139310514121985316880384,2971415894019931259806684761030656],[119422827746301035456201415572062208,11,3,10,1780957822477445440781631499534336,-1136791771653779996595415431512064],[119422827746301035456201415572062208,11,3,10,5088450921364130407265413730664448,-9371996267806808550166320245637120],[119422827746301035456201415572062208,11,3,10,14538431203897516437548186036338688,-682267507880311447342215845642240],[119422827746301035456201415572062208,11,10,0,20769187434139310514121985316880384,-1842242014713145811556209101111296],[119422827746301035456201415572062208,13,3,10,1780957822477445440781631499534336,656755444817692123644328471953408],[119422827746301035456201415572062208,13,3,10,5088450921364130407265413730664448,-3200992164525492539688215556128768],[119422827746301035456201415572062208,13,3,10,14538431203897516437548186036338688,-4281071811298636333399814279528448],[119422827746301035456201415572062208,13,10,0,20769187434139310514121985316880384,-1726829403602560510528576567640064],[121447132525225856733952483180675072,8,3,10,1780957822477445440781631499534336,-13814646897248694293464723576848384],[121447132525225856733952483180675072,8,3,10,5088450921364130407265413730664448,-97014687082018776160350960225353728],[121447132525225856733952483180675072,8,3,10,14538431203897516437548186036338688,-4267178774677804772181766509166592],[121447132525225856733952483180675072,8,10,0,20769187434139310514121985316880384,11642953272599261183929333963554816],[121447132525225856733952483180675072,11,3,10,1780957822477445440781631499534336,1684493681498484432177422208598016],[121447132525225856733952483180675072,11,3,10,5088450921364130407265413730664448,15756831441445310044324701904306176],[121447132525225856733952483180675072,11,3,10,14538431203897516437548186036338688,18039370303325707348825529101844480],[121447132525225856733952483180675072,11,10,0,20769187434139310514121985316880384,2593470226253324832564252573171712],[121447132525225856733952483180675072,13,3,10,1780957822477445440781631499534336,-977020910720560833489243404763136],[121447132525225856733952483180675072,13,3,10,5088450921364130407265413730664448,5095111419671399223121578475651072],[121447132525225856733952483180675072,13,3,10,14538431203897516437548186036338688,13438432155639288926206645860564992],[121447132525225856733952483180675072,13,10,0,20769187434139310514121985316880384,3115911186302510172500105432662016],[124615124604835863084731911901282304,10,3,11,1780957822477445440781631499534336,66093013370303118858079518588928],[124615124604835863084731911901282304,10,3,11,5088450921364130407265413730664448,-458115690033622487822587047968768],[124615124604835863084731911901282304,10,3,11,14538431203897516437548186036338688,-6630381296647861706476436475346944],[124615124604835863084731911901282304,10,10,0,20769187434139310514121985316880384,7022176542871493760531558687571968],[124615124604835863084731911901282304,12,3,11,1780957822477445440781631499534336,36764226484549201133815044505600],[124615124604835863084731911901282304,12,3,11,5088450921364130407265413730664448,1129908486958363276834555606073344],[124615124604835863084731911901282304,12,3,11,14538431203897516437548186036338688,2572768260367542274134014026579968],[124615124604835863084731911901282304,12,10,0,20769187434139310514121985316880384,-3742077709641250427755755693146112],[140192015180440345970323400888942592,10,3,11,1780957822477445440781631499534336,-1542911771446570661989410158936064],[140192015180440345970323400888942592,10,3,11,5088450921364130407265413730664448,38218514273812773600389700524179456],[140192015180440345970323400888942592,10,3,11,14538431203897516437548186036338688,137533870465007651786028824395776],[140192015180440345970323400888942592,10,10,0,20769187434139310514121985316880384,-20046468522544654749237800658272256],[140192015180440345970323400888942592,12,3,11,1780957822477445440781631499534336,-2412448214667721302965124455202816],[140192015180440345970323400888942592,12,3,11,5088450921364130407265413730664448,-20099449609957187572629597801414656],[140192015180440345970323400888942592,12,3,11,14538431203897516437548186036338688,3648904896098792235838218285613056],[140192015180440345970323400888942592,12,10,0,20769187434139310514121985316880384,-145168715055740303506810916044800],[142216319959365167248074468497555456,10,3,11,1780957822477445440781631499534336,3036381053734207087601942802726912],[142216319959365167248074468497555456,10,3,11,5088450921364130407265413730664448,-56170247600682915557350458248921088],[142216319959365167248074468497555456,10,3,11,14538431203897516437548186036338688,18016279723492196444267935774539776],[142216319959365167248074468497555456,10,10,0,20769187434139310514121985316880384,-20060977139918637008640260190502912],[142216319959365167248074468497555456,12,3,11,1780957822477445440781631499534336,3413264248498187451440572997304320],[142216319959365167248074468497555456,12,3,11,5088450921364130407265413730664448,31832693967631699166447081095168000],[142216319959365167248074468497555456,12,3,11,14538431203897516437548186036338688,20640294096963783980231898058194944],[142216319959365167248074468497555456,12,10,0,20769187434139310514121985316880384,5043586204679818040734498682830848],[17601195354529304163342556596273152,0,3,5,49128564879181044196803870720,-32265742355715548711015677952],[20769187434139310514121985316880384,1,3,6,49128564879181044196803870720,-4576604510618342156926976],[20769187434139310514121985316880384,1,3,6,140367328226231572440197103616,-1427999273471096091836416],[20769187434139310514121985316880384,1,3,6,401049509217804532896988397568,4701411952976421625790464],[20769187434139310514121985316880384,1,3,6,1145855740622298725736033288192,6440046775950384694296576],[20769187434139310514121985316880384,1,3,6,3273873544635139377231510372352,12768716493090572640190464],[20769187434139310514121985316880384,1,3,6,9353924413243255685204288733184,25555308766116463203319808],[35202390709058608326685113192546304,0,3,5,49128564879181044196803870720,-1815947443563515593773791594938368],[36346078009743793399713474304540672,1,3,6,49128564879181044196803870720,-76591877872247357709014269952],[36346078009743793399713474304540672,1,3,6,140367328226231572440197103616,-154027611376508914644564312064],[36346078009743793399713474304540672,1,3,6,401049509217804532896988397568,-43300016998545430953118924800],[36346078009743793399713474304540672,1,3,6,1145855740622298725736033288192,8599109823768739248846405632],[36346078009743793399713474304540672,1,3,6,3273873544635139377231510372352,12649912006627666765193150464],[36346078009743793399713474304540672,1,3,6,9353924413243255685204288733184,3109268714255031609564594176],[41538374868278621028243970633760768,2,3,7,1145855740622298725736033288192,-482900283745951894881429356544],[41538374868278621028243970633760768,2,3,7,3273873544635139377231510372352,94782734652374692527616294912],[41538374868278621028243970633760768,2,3,7,9353924413243255685204288733184,-483682933616850944588351799296],[41538374868278621028243970633760768,2,3,7,26725498323552160387326432772096,-792264482546112894332259270656],[41538374868278621028243970633760768,2,3,7,76358566638720458249504093634560,-1089578767948148081425928683520],[41538374868278621028243970633760768,3,3,7,1145855740622298725736033288192,132704446497497033800968830976],[41538374868278621028243970633760768,3,3,7,3273873544635139377231510372352,-689801652924914692706785034240],[41538374868278621028243970633760768,3,3,7,9353924413243255685204288733184,261591507075559462091410636800],[41538374868278621028243970633760768,3,3,7,26725498323552160387326432772096,-254759138816686101551751626752],[41538374868278621028243970633760768,3,3,7,76358566638720458249504093634560,-48510373831848146450662817792],[46730671726813448656774466962980864,0,3,5,49128564879181044196803870720,-3522093739133388595223042088031485952],[57115265443883103913835459621421056,2,3,7,1145855740622298725736033288192,-491719260763444884278907898953728],[57115265443883103913835459621421056,2,3,7,3273873544635139377231510372352,-411115376873200328512546296299520],[57115265443883103913835459621421056,2,3,7,9353924413243255685204288733184,-114236801632035579459083490557952],[57115265443883103913835459621421056,2,3,7,26725498323552160387326432772096,-100334848492459667484363645255680],[57115265443883103913835459621421056,2,3,7,76358566638720458249504093634560,-56692473042207616552612122329088],[57115265443883103913835459621421056,3,3,7,1145855740622298725736033288192,819486876112766419809695554338816],[57115265443883103913835459621421056,3,3,7,3273873544635139377231510372352,-38059291825291158609162093461504],[57115265443883103913835459621421056,3,3,7,9353924413243255685204288733184,-340027885993287762283765409251328],[57115265443883103913835459621421056,3,3,7,26725498323552160387326432772096,-54136824857091929542636058181632],[57115265443883103913835459621421056,3,3,7,76358566638720458249504093634560,20224045520766920853253091491840],[62307562302417931542365955950641152,4,3,8,26725498323552160387326432772096,12785806776927060840113242112],[62307562302417931542365955950641152,4,3,8,76358566638720458249504093634560,49744851153665811025380769792],[62307562302417931542365955950641152,4,3,8,218167333253487080186692725899264,168881202209283396318990958592],[62307562302417931542365955950641152,6,3,8,26725498323552160387326432772096,-102943485906779589728737951744],[62307562302417931542365955950641152,6,3,8,76358566638720458249504093634560,-316318064335371053374136909824],[62307562302417931542365955950641152,6,3,8,218167333253487080186692725899264,-269172012615384426075008270336],[74637118188379213261715905424916480,2,3,7,1145855740622298725736033288192,-13085485084388046485477079214043693056],[74637118188379213261715905424916480,2,3,7,3273873544635139377231510372352,227366428974194704517330447349317632],[74637118188379213261715905424916480,2,3,7,9353924413243255685204288733184,-179609501682798169623231886746714112],[74637118188379213261715905424916480,2,3,7,26725498323552160387326432772096,-61705985415156362992549301535637504],[74637118188379213261715905424916480,2,3,7,76358566638720458249504093634560,-13938453149821414665600352953303040],[74637118188379213261715905424916480,2,10,0,20769187434139310514121985316880384,1243426671278419464585983037538304],[77884452878022414427957444938301440,4,3,8,26725498323552160387326432772096,3155990737024255767220414578688],[77884452878022414427957444938301440,4,3,8,76358566638720458249504093634560,-6014460856677141572526391951360],[77884452878022414427957444938301440,4,3,8,218167333253487080186692725899264,1198876635481939797095567327232],[77884452878022414427957444938301440,6,3,8,26725498323552160387326432772096,1526771158636699252913441079296],[77884452878022414427957444938301440,6,3,8,76358566638720458249504093634560,-32386123866418282680056125849600],[77884452878022414427957444938301440,6,3,8,218167333253487080186692725899264,-10283231903250006657212243509248],[83076749736557242056487941267521536,5,3,9,76358566638720458249504093634560,-86121891194113369825365517664256],[83076749736557242056487941267521536,5,3,9,218167333253487080186692725899264,-133494231597444215864172816105472],[83076749736557242056487941267521536,7,3,9,76358566638720458249504093634560,-799327604372047571980151422976],[83076749736557242056487941267521536,7,3,9,218167333253487080186692725899264,-2383780828201557995534178844672],[83076749736557242056487941267521536,9,3,9,76358566638720458249504093634560,608828338075901750040269422592],[83076749736557242056487941267521536,9,3,9,218167333253487080186692725899264,1970436183086210980665339412480],[98653640312161724942079430255181824,5,3,9,76358566638720458249504093634560,-13917015940805495870733719093379072],[98653640312161724942079430255181824,5,3,9,218167333253487080186692725899264,-16073236527212901485671976716468224],[98653640312161724942079430255181824,7,3,9,76358566638720458249504093634560,477258995030738848900438659432448],[98653640312161724942079430255181824,7,3,9,218167333253487080186692725899264,808465866964648244907762295767040],[98653640312161724942079430255181824,9,3,9,76358566638720458249504093634560,24779160720308535602384310632448],[98653640312161724942079430255181824,9,3,9,218167333253487080186692725899264,-55742336941984256203121871552512],[103845937170696552570609926584401920,8,3,10,218167333253487080186692725899264,5584918639766611509775400173568],[103845937170696552570609926584401920,8,3,10,623335237867105861039014602080256,17942059253472119768454344474624],[103845937170696552570609926584401920,11,3,10,218167333253487080186692725899264,-281039405469761745808749756416],[103845937170696552570609926584401920,11,3,10,623335237867105861039014602080256,1282385530317522309262948171776],[103845937170696552570609926584401920,13,3,10,218167333253487080186692725899264,-1708446519893406949939676708864],[103845937170696552570609926584401920,13,3,10,623335237867105861039014602080256,-1246750519884815792396541362176],[113247339538017983711201002340220928,3,3,7,1145855740622298725736033288192,-1764778642165344834959184916379906569521856512],[113247339538017983711201002340220928,3,3,7,3273873544635139377231510372352,49354245656079983296061301089291078964609024],[113247339538017983711201002340220928,3,3,7,9353924413243255685204288733184,39199569640445394222785073689413537497088],[113247339538017983711201002340220928,3,3,7,26725498323552160387326432772096,8761382164105957301045459672730867597312],[113247339538017983711201002340220928,3,3,7,76358566638720458249504093634560,-385699937746005612049185015587357589504],[119422827746301035456201415572062208,8,3,10,218167333253487080186692725899264,-102891085326689644527435066114048],[119422827746301035456201415572062208,8,3,10,623335237867105861039014602080256,109786924327381041778632238825472],[119422827746301035456201415572062208,11,3,10,218167333253487080186692725899264,34773992425485481733772730695680],[119422827746301035456201415572062208,11,3,10,623335237867105861039014602080256,5029443902468639489931868110848],[119422827746301035456201415572062208,13,3,10,218167333253487080186692725899264,-19753453197847835785301929754624],[119422827746301035456201415572062208,13,3,10,623335237867105861039014602080256,32545829558896863399711720079360],[124615124604835863084731911901282304,10,3,11,623335237867105861039014602080256,-1004683486722611124861468147712],[124615124604835863084731911901282304,12,3,11,623335237867105861039014602080256,3637575610244754810606421278720],[140192015180440345970323400888942592,10,3,11,623335237867105861039014602080256,116666400844722849545440884424704],[140192015180440345970323400888942592,12,3,11,623335237867105861039014602080256,-66365303540046415426113868136448],[151966005280207749499010552434786304,4,3,8,26725498323552160387326432772096,-979426113750186840216214262439217318592512],[151966005280207749499010552434786304,4,3,8,76358566638720458249504093634560,31370128972842175988685865361636350492672],[151966005280207749499010552434786304,4,3,8,218167333253487080186692725899264,-326918767425008225324701972321930313728],[190734288892973640920913817550979072,5,3,9,76358566638720458249504093634560,-6438370372000572319114700017611380860873867264],[190734288892973640920913817550979072,5,3,9,218167333253487080186692725899264,-20983991308183256090767229319568754951061504],[190734288892973640920913817550979072,6,3,8,26725498323552160387326432772096,960443465654006438131080309370988628834286305280],[190734288892973640920913817550979072,6,3,8,76358566638720458249504093634560,371903266798938305944121891116583166018584576],[190734288892973640920913817550979072,6,3,8,218167333253487080186692725899264,1097685324094303590224451000883604306788352],[229529372426719646851878502482837504,7,3,9,76358566638720458249504093634560,-7982403188341390050024510996131191941548153503744],[229529372426719646851878502482837504,7,3,9,218167333253487080186692725899264,-2781088180696032439553016342764435621705416704],[268340563405350295353074060709855232,8,3,10,218167333253487080186692725899264,350667314518551946390818262243089704042201350144],[268340563405350295353074060709855232,8,3,10,623335237867105861039014602080256,383013767935949048141670891050628358621626368],[268340563405350295353074060709855232,9,3,9,76358566638720458249504093634560,-14005730964763465696542124282978489984464166473170944],[268340563405350295353074060709855232,9,3,9,218167333253487080186692725899264,-1509908889334586119920526739748832576141623558144],[307162187774128159444630746861404160,10,3,11,623335237867105861039014602080256,1868040096796700599106836221782335744636878848],[307162187774128159444630746861404160,11,3,10,218167333253487080186692725899264,-10478586448816307846798713297346847946469955076096],[307162187774128159444630746861404160,11,3,10,623335237867105861039014602080256,361973887249224560909311896596199401951592448],[345990955706736969051103317802876928,12,3,11,623335237867105861039014602080256,54960307921409880389882770857069744109014482944],[345990955706736969051103317802876928,13,3,10,218167333253487080186692725899264,7822504819793269008476901518164088515141111382016],[345990955706736969051103317802876928,13,3,10,623335237867105861039014602080256,1324658255954919913666974671581298308088332288]]}
```
