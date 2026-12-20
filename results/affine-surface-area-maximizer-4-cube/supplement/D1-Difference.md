# Note D1. Finite order of disagreement and a single sequence of tests at one cube contact

## 1. Statements

Maximize generalized affine surface area among all compact convex subsets of the four-dimensional cube $`[-1,1]^4`$. Take a facet normal $`n`$, say $`e_4`$, and use coordinates $`x\in n^\perp=\mathbb R^3`$ from its center, with inward height $`u_M(x)`$ on the facing boundary of a global maximizer $`M`$. Put $`r=|x|`$, $`\theta=x/r`$, $`a=9/2`$, and use the common $`C>0`$ from Note [T1](T1-Tangent.md), so that $`u_M=C r^a+o(r^a)`$. In the following, $`O_*(r^b)`$ means the same bound after any fixed number of applications of $`r\partial_r`$ and smooth angular derivatives. Define
$$
            \lambda_j=\frac{9+\sqrt{81+56j(j-2)}}4\quad (j\ge3).
$$

**D1.** At every contact,
$$
              u_M=C r^a+d_M r^{\lambda_3}+O_*(r^7),
              \qquad \lambda_3=(9+\sqrt{249})/4.                         \tag{1}
$$
The coefficient $`d_M`$ may be zero. The first nonconstant angular term exists. More precisely, subtracting its spherical average at each radius, $`u_M`$ has the form
$$
             r^{\lambda_j}Y_l(\theta)+O_*(r^{\lambda_j+\epsilon})
                                                                          \tag{2}
$$
for some $`\epsilon>0`$, some even $`l\ge4`$, $`j=l`$ or $`l+3`$, and a nonzero signed-permutation-invariant degree $`l`$ spherical harmonic $`Y_l`$ on $`\mathbb S^2`$. In particular $`\lambda_j\ge8`$. The statement concerns the angular part after subtraction of the full spherical average.

**D2.** For any distinct global maximizers $`M,N`$, at **each** contact, $`u_M-u_N`$ has the form (2), allowing also $`l=0,\ j=3`$. The radial possibility occurs exactly when $`d_M\ne d_N`$, and then $`Y_0=d_M-d_N`$. Otherwise the difference takes both signs on every sufficiently small sphere around the contact.

**D3.** Choose any two different tangential coordinate axes $`e_1,e_2`$. Set
$$
       \theta_k=\frac{e_1+k^{-1}e_2}{|e_1+k^{-1}e_2|},\qquad
       b_k=n+e^{-k}\theta_k,\qquad k=1,2,\ldots .
$$
For each pair $`M\ne N`$, the difference $`h_M(b_k)-h_N(b_k)`$ of the ordinary degree-one supports is eventually of constant nonzero sign, and in fact
$$
              h_M(b_k)-h_N(b_k)\ \sim\ c\,k^{-j_0}
                                 \exp(-2\lambda_j k/7)                  \tag{3}
$$
for a nonzero real $`c`$, integer $`0\le j_0\le l`$, and the $`j,l`$ of D2. Thus equality on **any infinite subsequence** of this fixed sequence suffices for equality of maximizers. All tests are in a single three-dimensional subspace. No uniform starting index over pairs, finite truncation, or uniqueness is claimed.

We use the Note [T1](T1-Tangent.md) and Note [W1](W1-Separation.md) theorems only for their 4D cube conclusions. The proof below obtains an initial power improvement by an explicit spectral calculation and the contact flux. Ruling out agreement to every power is a separate step, using a coupled second-order system and its energy. The indicial polynomial by itself would leave that possibility open.

## 2. Annular convergence and the linearized equation

We work on a sufficiently small punctured graph neighborhood, where W1 gives a smooth strictly positively curved affine maximal graph. Write
$$
   A=D^2u,\quad F=(\det A)^{1/5},\quad R(A)=F A^{-1},\qquad
                       \partial_i\partial_j R(A)^{ij}=0.                  \tag{4}
$$
The model $`u_0=C r^a`$ solves (4) off zero. In fact with $`\theta`$ radial, the radial and tangential eigenvalues of $`R(D^2u_0)`$ are $`L_0/r,(a-1)L_0/r,(a-1)L_0/r`$, where $`L_0=(Ca)^{-2/5}(a-1)^{-4/5}`$. This tensor has zero double divergence off zero by the radial divergence formula.

The rescalings $`s^{-a}u(sy)`$ tend in $`C^\infty`$ on compact annuli to $`C|y|^a`$ as $`s\downarrow0`$. To give details, T1 gives uniform convergence there. On a closed ball with a slightly larger closed ball in the punctured region, convexity gives bounded gradients and uniform convergence of the gradients to those of the smooth model. This follows by bounding directional derivatives using difference quotients in a fixed basis. Any sequence $`s_i\downarrow0`$ has a common positive modulus of strict convexity on the smaller ball. For each fixed separation $`\eta>0`$ the heights above tangent planes at pairs at distance at least $`\eta`$ are bounded below by the corresponding positive model bound divided by two for the tail. The finitely many remaining smooth strictly convex graphs have their own positive bounds. Apply [Trudinger–Wang, The affine Plateau problem, Theorem 4.2](https://arxiv.org/pdf/math/0405541#page=17) on such balls, with zero right side. The estimate supplies uniform interior $`C^{4,\alpha}`$ control for these locally uniformly convex solutions with common modulus. The rescaled equations are unchanged by dilation and height scaling. Passage to smaller balls now gives convergence in $`C^4`$, hence uniform ellipticity there. Ordinary interior Schauder estimates applied after differentiation give convergence in every order. A finite cover and the arbitrary sequence prove the assertion. This argument uses a common modulus on buffered balls, without assuming a curvature estimate uniform over all optimizers.

In particular, for a smooth radial cutoff $`\chi`$ equal to one near zero and supported in the graph patch,
$$
         \int R(D^2u):D^2\chi\,dx
            =4\pi(1-2(a-1))L_0=-3\Omega/2.                              \tag{5}
$$
Here $`\Omega`$ is the common optimal area. The integral is unchanged if $`\chi`$ is shrunk radially since its difference is a test off zero. The scaling of $`R`$ is $`r^{-1}`$, so the annular convergence reduces the integral to the model. For that model integrate $`4\pi L_0\int(r\chi''+2(a-1)\chi')\,dr`$ and use T1 for $`C`$. In particular the fluxes of $`u_M,u_N,u_0`$ coincide. The derivative of the model flux with respect to the coefficient $`C`$ is nonzero.

For a positive definite $`A`$, put $`\beta=1/5`$. The negative linearization of $`R`$ is the symmetric matrix map
$$
 \mathcal L_A(H)=F\{A^{-1}H A^{-1}
                  -\beta\operatorname{tr}(A^{-1}H)A^{-1}\}.               \tag{6}
$$
It is positive definite as a quadratic form on symmetric matrices, since $`3\beta<1`$. If $`\phi=u-v`$ with $`u,v`$ any of $`u_M,u_N,u_0`$, integration along their segment of Hessians gives
$$
 \int D^2\psi:\left(\int_0^1\mathcal L_{D^2(v+s\phi)}\,ds\right)
                    (D^2\phi)\,dx=0.                                   \tag{7}
$$
Use either compactly supported tests away from the pole, or a cutoff as in (5). The latter option will remove a neutral mode.

## 3. Frozen polynomial

Put $`t=-\log r`$, and write $`\phi=r^{a/2}z(t,\theta)`$. The Hessian takes the form $`r^{a/2-2}\mathcal H z`$, with a fixed second-order operator $`\mathcal H`$ on the cylinder. Equivalently, on $`\phi=r^\lambda Y_l(\theta)`$ the matrix after division by $`r^{\lambda-2}`$ in radial and orthonormal angular blocks is
$$
 H_\lambda=
 \begin{pmatrix}
 \lambda(\lambda-1)Y_l &(\lambda-1)(\nabla Y_l)^T\\
 (\lambda-1)\nabla Y_l&\nabla^2 Y_l+\lambda Y_l I
 \end{pmatrix}.                                                         \tag{8}
$$
Use the round sphere throughout. At the model, (6) carries a factor
$`(Ca)^{-7/5}(a-1)^{1/5} r^{-7/2}`$ with the inverse matrix in the two contractions replaced by $`\operatorname{diag}(c,1,1)`$, $`c=1/(a-1)=2/7`$. The powers of $`r`$ cancel in the weak form on writing also the test as $`r^{a/2}`$ times a cylinder function, with measure $`dt\,d\theta`$.

For a normalized harmonic of eigenvalue $`L=l(l+1)`$ of $`-\Delta_{\mathbb S^2}`$, pairing (8) with its exponent $`\nu=a-\lambda`$ in the adjoint expression yields, up to the positive common factor,
$$
 \begin{split}
  &c^2\lambda(\lambda-1)\nu(\nu-1)+2c(\lambda-1)(\nu-1)L
       +L(L-1)-(\lambda+\nu)L+2\lambda\nu\\
  &\hspace{25mm}-\beta [c\lambda(\lambda-1)+2\lambda-L]
                              [c\nu(\nu-1)+2\nu-L].
 \end{split}
$$
Indeed the angular Hessian pairing uses $`\int|\nabla^2Y_l|^2=L(L-1)`$ by integration by parts and the unit Ricci curvature, and the cylinder adjoint reverses the sign of $`\partial_t`$. The angular forms diagonalize in an orthonormal harmonic basis by the same calculation. Dividing by $`c^2(1-\beta)=16/245`$ gives
$$
 \begin{split}
      &[(\lambda-a/2)^2-A_L]^2-B_L
         =[(\lambda-a/2)^2-m_l][(\lambda-a/2)^2-m_{l+3}],\\
  A_L&=\tfrac72 L+\tfrac{165}{16},\qquad
  B_L=\tfrac{441}{16}(4L+1),\qquad
  m_j=\tfrac{81}{16}+\tfrac72j(j-2).                                    \tag{9}
 \end{split}
$$
Thus the normalized frozen operator acting on $`z`$ is
$$
  P_0=(\partial_t^2-\mathcal A_0)^2-\mathcal B,\qquad
  \mathcal A_0=\tfrac72(-\Delta_{\mathbb S^2})+\tfrac{165}{16},\qquad
  \mathcal B=\tfrac{441}{16}(-4\Delta_{\mathbb S^2}+1).
$$
The four roots for each $`l`$ are simple since $`m_{l+3}>m_l>0`$. Signed permutations remove all odd $`l`$ and all of degree two, since an invariant quadratic is scalar. Among the allowed degrees, the only $`\lambda=a`$ mode is radial. All $`\lambda>a`$ arise from $`j=3`$ with $`l=0`$, or from $`j=l,l+3`$ for even $`l\ge4`$. The latter two families have opposite parities of $`j`$ and do not overlap. The lowest two candidate exponents are $`\lambda_3`$ and $`\lambda_4=8`$.

## 4. A power improvement and mode extraction

First $`u-u_0=O_*(r^{a+\gamma})`$ for any $`0<\gamma<\lambda_3-a`$. Here and below a bound on all cylinder derivatives is meant separately in each fixed order. Put $`Z=r^{-a}(u-u_0)`$, tending to zero with every cylinder derivative by §2. Suppose $`e^{\gamma t}\|Z(t,\cdot)\|_\infty`$ were unbounded. Take successive record times tending to infinity on a fixed tail $`t\ge T`$. For each, one may replace it by a later time $`t_i`$ where $`\|Z\|_\infty`$ attains its maximum over the remaining tail. This preserves the record property because the exponential factor increases. Write $`M_i=\|Z(t_i,\cdot)\|_\infty>0`$. Then
$$
  \|Z(t_i+s,\cdot)/M_i\|_\infty
        \le \begin{cases} e^{-\gamma s}, &T-t_i\le s\le0,\\1,&s\ge0.\end{cases} \tag{10}
$$
On every compact cylinder strip the translated equations (7) for these quotients have smooth coefficients converging in all orders to the frozen equation, conjugated to the normalization $`r^{-a}`$ in place of $`r^{-a/2}`$. Equivalently, rescale $`u,v`$ by $`e^{-t_i}`$ in the spatial coordinates and by $`e^{a t_i}`$ in height. On fixed annuli the segment Hessians then converge smoothly to the model and (6) gives uniform ellipticity. Interior estimates for this linear fourth-order equation give subsequential smooth local convergence, with a nonzero limit by the norm at $`s=0`$. One may obtain these estimates by the interior elliptic estimates for a scalar strongly elliptic operator with smooth bounded coefficients, followed by differentiation and Sobolev embedding. The leading quartic is uniformly a positive average of squares of positive definite quadratics on each such annulus.

In every harmonic degree the entire limit is a combination of $`e^{-(\lambda-a)s}`$ over the roots in (9). Bound (10) forces $`a\le\lambda\le a+\gamma`$, leaving only a constant radial mode. But (7) with a fixed cutoff equal to one near zero passes to this limit after rescaling and division by $`M_i`$, as only a fixed compact annulus enters. A nonzero radial constant in this normalization corresponds to differentiating $`C r^a`$ in $`C`$, contradicting the nonzero derivative in (5). This proves the claimed power bound in value. The same interior estimates on shifted strips give all derivatives. In particular we may use the rate $`\gamma=1`$.

For any of the differences in (7) this proves $`z=O(e^{-(a/2+1)t})`$ with all derivatives. After dividing by the model normalization, the equation is $`P_0 z=E`$, where on a tail
$$
            z=O(e^{-\sigma t})
       \quad\Longrightarrow\quad E=O(e^{-(\sigma+1)t})                     \tag{11}
$$
in all orders. Indeed the dimensionless Hessians $`r^{2-a}D^2u`$ now differ from the model by $`O(e^{-t})`$ with all derivatives, so the coefficients of the cylinder equation do also. The following extraction works for any such solution having only even harmonic degrees and no degree two.

Take $`\sigma`$ off the spectrum of decay rates $`\pm\sqrt{m_l},\pm\sqrt{m_{l+3}}`$ and assume the left bound in (11). Choose $`\sigma<\tau<\sigma+1`$ off that spectrum as well. Then $`z`$ equals a finite sum of homogeneous modes with rates strictly between $`\sigma`$ and $`\tau`$, plus $`O(e^{-\tau t})`$ with all derivatives. To see this, multiply $`z`$ by a cutoff zero below $`T`$ and one above $`T+1`$. Its image under $`P_0`$ is now supported on a half-line and satisfies the bound on the right in (11). Solve the resulting equation in the class bounded after multiplication by $`e^{\tau t}`$ on the entire line. On a harmonic of degree $`l`$, factor the operator as a product of the four $`\partial_t+\rho`$ over its rates. Each factor is inverted by integrating the weighted equation from $`-\infty`$ for $`\rho>\tau`$, or from $`+\infty`$ for $`\rho<\tau`$, with norm bound $`1/|\rho-\tau|`$ on weighted suprema. Time derivatives commute with these inverses on the smooth data. The angular coefficients of the weighted right side decay faster than any power of $`l`$, uniformly with each fixed time derivative, by applying powers of the sphere Laplacian. The inverses preserve this decay. Summing by sphere Sobolev embedding gives the claimed remainder in every order. The cutoff function times $`z`$ minus this solution satisfies the homogeneous equation on the full line. Boundedness at the two ends with weights $`e^{\sigma t}`$ at $`+\infty`$ and $`e^{\tau t}`$ at $`-\infty`$ leaves precisely the stated finite list.

Starting at $`\sigma=a/2+1`$, we may advance in increments between $`1/3`$ and $`2/3`$ avoiding the discrete spectrum. Until the first nonzero homogeneous mode the assumed bound improves at each step. Either there is a first mode followed by a strictly better power, or the solution decays faster than every exponential with all derivatives. For $`u-u_0`$, to see the specific error in (1), first advance to $`\sigma=\lambda_3-a/2-1/8`$ with no intervening rate. Then take $`\tau=7-a/2`$, possible since $`7-\lambda_3+1/8<1`$. The only intervening allowed mode is the radial one at $`\lambda_3`$. This establishes (1), whether or not its coefficient vanishes.

## 5. The square of a second-order operator

We exclude superexponential decay of a nonzero difference. For this it is useful to retain the square principal symbol of a linearization at a **single** Hessian. We give details, since a general segment average of squares need not be a square.

Write hats for the dimensionless matrices $`\widehat A_u=r^{2-a} D^2u`$. In (7) the common power of $`r`$ in the coefficients was removed by the normalization in §3. Hence on the cylinder the operator is a positive constant times
$$
        \mathcal H^\dagger
        \left(\int_0^1\mathcal L_{\widehat A_{v+s\phi}}\,ds\right)
        \mathcal H ,
$$
where the adjoint uses $`dt\,d\theta`$. Replace the middle coefficient by $`\mathcal L`$ at the midpoint and call the normalized new operator $`P`$, with the constant chosen as in (9). Taylor's formula about the midpoint shows that the omitted matrix map is a smooth coefficient times two factors of $`\widehat A_u-\widehat A_v=r^{-a/2}\mathcal H z`$, with indices contracted. Including the right factor $`\mathcal H z`$, every term is cubic in $`\mathcal H z`$ before the two outer derivatives. At least one of the three factors remains undifferentiated after those derivatives. Use it as the factor $`\mathcal H z`$ of order at most two on $`z`$. The other two factors, with the two powers of $`r^{-a/2}`$ distributed to them, are $`O(e^{-t})`$ each with all derivatives by §4, including if derivatives fall on a power of $`r`$. Thus the equation of this particular smooth $`z`$ has the form
$$
                       Pz=E_2 z,                                         \tag{12}
$$
where $`E_k`$ will denote any differential operator of order at most $`k`$ with smooth coefficients $`O(e^{-t})`$ in all orders. Coefficients here may depend on the given solutions. The construction also works for the exact linearization at one $`u`$, in which case there is no midpoint error.

By (6) and the principal part of (8), the leading polynomial of $`P`$ is the square of a positive definite quadratic $`c^{ij}\xi_i\xi_j`$. With the normalization in (9) its matrix tends to $`\operatorname{diag}(1,\tfrac72 g_{\mathbb S^2}^{-1})`$ at the exponential rate above. Set
$$
            L_*=\operatorname{div}(c\,d\,\cdot)-165/16
$$
using the cylinder measure. Both $`P`$ and $`L_*^2`$ are formally self-adjoint with real coefficients. Their difference has order at most two, because the order-four symbols cancel and a real formally self-adjoint scalar operator cannot have odd leading order. Its limit is $`-\mathcal B`$ by (9). Consequently
$$
                         L_*^2 z=\mathcal B z+ E_2 z .                     \tag{13}
$$

We remove mixed time and angular leading terms by a change of angular variables fixing $`t`$. If the old angular coordinate is $`x`$ and the new is $`y`$, choose $`x=F_t(y)`$ by the time-dependent flow of the angular vector field $`c^{ta}/c^{tt}`$ with terminal value $`F_\infty(y)=y`$. This field is $`O(e^{-t})`$ in every order. The flow exists on a tail, is a diffeomorphism and differs from the identity by $`O(e^{-t})`$ in all orders. For instance the equation $`x(t)=y-\int_t^\infty b(s,x(s))\,ds`$ is a contraction in local coordinates for large $`t`$ by the integrable derivative bound on $`b`$. Differentiation gives the estimates and the maps invert by the finite-time flow followed to infinity. The inverse coordinates solve $`\partial_t y+b^a\partial_a y=0`$, giving the cancellation. This leaves the constant leading limits of all operators unchanged up to decaying coefficient errors. In these coordinates write $`L_*=a_1 L`$ with $`a_1=c^{tt}=1+O(e^{-t})`$ pulled back, so
$$
 \begin{split}
   L&=\partial_t^2-\mathcal A(t)+E_1,\qquad
   \mathcal A(t)=\nabla^*(b_t\nabla)+165/16,\qquad b_t=\tfrac72 I+O(e^{-t}),\\
   W&=L z,\qquad L W=\mathcal B z+E_2 z+E_1 W .                           \tag{14}
 \end{split}
$$
Here $`b_t`$ is a symmetric positive angular tensor, $`\nabla`$ the round derivative and $`\nabla^*`$ its adjoint. The fixed limiting angular operator $`\mathcal B`$ is written in the new coordinates. All errors are in the stated all-order coefficient sense. The last line uses $`L_*^2 z=a_1^2 L W+a_1[L,a_1]W`$, with the commutator a decaying first-order operator. We use $`z`$ also for the pullback.

## 6. A coupled energy argument

We now exhibit a symmetric positive system for (14) up to integrably small errors. Define a pair consisting of a one-form and a scalar by
$$
             D z=(\tfrac{21}{2}d_{\mathbb S^2}z,\tfrac{21}{4} z),\qquad
             U=D z,\qquad Y=(U,W).
$$
Thus $`D^*D=\mathcal B`$. Use $`\mathcal A_U(t)`$ on these pairs, given by $`\mathcal A(t)`$ with the round connection on each component, adding $`7/2`$ times the identity on the one-form component only. At the limit this gives
$`\mathcal A_{U,0}D=D\mathcal A_0`$ by the unit Ricci curvature on $`\mathbb S^2`$, equivalently by the Hodge Laplacian commuting with the differential. Then
$$
 \begin{split}
      Y''&=\mathcal C(t)Y+E,\qquad
      \mathcal C(t)=
        \begin{pmatrix}\mathcal A_U(t)&D\\ D^*&\mathcal A(t)\end{pmatrix},\\
   \|E(t)\|&\le C_1 e^{-t}\big(\|Y'(t)\|+\|Y(t)\|_{H^1}\big).               \tag{15}
 \end{split}
$$
The norms and inner products here are on the fixed round sphere, unmarked norms in $`L^2`$. For the first row apply $`D`$ to $`Lz=W`$. Commuting through the angular operators leaves derivatives of order at most two with decaying coefficients, since the order-three principal parts agree and the limiting operators intertwine. For the second row use the last equation of (14). All angular derivatives of $`z`$ up to order two and mixed derivatives up to order two are controlled by $`U,U'`$ and $`\nabla U`$. Any $`z_{tt}`$ in an error is controlled by these and $`W`$ via the first equation of (14). This proves the norm estimate even for the full $`E_2 z`$ error.

The operator $`\mathcal C(t)`$ is symmetric. For large $`t`$, with $`X`$ a smooth vector of these types, there are constants $`c_2,C_2>0`$ such that
$$
 c_2\|X\|_{H^1}^2\le\langle \mathcal C(t)X,X\rangle\le C_2\|X\|_{H^1}^2,\qquad
 |\langle\mathcal C'(t)X,X\rangle|\le C_2 e^{-t}\|X\|_{H^1}^2 .             \tag{16}
$$
Indeed for an orthonormal scalar harmonic basis $`y_i`$ the vectors $`D y_i/\sqrt{B_{L_i}}`$ are orthonormal and eigenvectors of $`\mathcal A_{U,0}`$ with eigenvalues $`A_{L_i}`$. The cross terms with $`W`$ in the limit thus cost at most the fraction $`\sup_{L\ge0}\sqrt{B_L}/A_L<1`$ of the diagonal form by Cauchy–Schwarz. The orthogonal complement in the pair space has no cross term and the diagonal form is positive there. The strict fraction follows since
$$
   A_L^2-B_L=\tfrac{49}4 L^2-\tfrac{609}{16}L+\tfrac{20169}{256}
$$
has negative discriminant and the ratio tends to zero at infinity. The diagonal form controls the $`H^1`$ norm. Perturbation by the decaying angular coefficients and their derivatives proves (16).

Suppose now that $`z`$ decays faster than every exponential with every derivative, as does $`Y`$. Put
$$
 \begin{split}
   H&=\|Y\|^2,\quad J=-\langle Y,Y'\rangle,\quad
   K=\|Y'\|^2-\langle\mathcal C(t)Y,Y\rangle,\\
   I(t)&=\int_t^\infty \left(\|Y'\|^2+\langle\mathcal C(s)Y,Y\rangle\right) ds .
 \end{split}
$$
Integration of $`-J'`$ from $`t`$ to infinity gives $`J=I+O(e^{-t}) I`$ by (15)–(16). Also $`K'=2\langle E,Y'\rangle-\langle\mathcal C'Y,Y\rangle`$, so $`|K|\le C_3 e^{-t} I`$. If $`H=0`$ anywhere sufficiently far out, $`J=0`$ implies $`I=0`$, hence $`Y=0`$ on a tail. Otherwise $`N=J/H`$ is nonnegative there and
$$
 N'=-2\frac{\|Y'+N Y\|^2}{H}+
                   \frac{K-\langle Y,E\rangle}{H}.
$$
In fact $`\|Y'+NY\|^2=\|Y'\|^2-N^2H`$. By (15)–(16) and the bound on $`K`$,
$$
 \frac{|\langle Y,E\rangle|}{H}
 \le C_4 e^{-t}\left(\frac{\|Y'\|}{\sqrt H}+\sqrt{e^{-t}N}\right)
 \le C_5 e^{-t}\left(\frac{\|Y'+NY\|}{\sqrt H}+N+1\right).
$$
Absorbing the first term by the negative square yields $`N'\le C_6e^{-t}(1+N)`$. Integration shows $`N`$ is bounded above. But $`H'/H=-2N`$ then precludes superexponential decay of a positive $`H`$. We conclude that $`Y`$, hence $`z`$, is zero on a tail. This argument requires no prior control of the number of angular modes of the difference.

## 7. Disagreement, angular asymmetry and the probes

For $`M\ne N`$, equality of the graphs on a punctured neighborhood would give equality of supports on an open free patch by positivity of the Hessians and strict convexity. W1 gives analytic continuation on the connected punctured sphere and then equality everywhere by continuity. Thus the vanishing alternative in §6 cannot hold for distinct maximizers. By (9) and §4 the first nonzero mode has the form in D2. Each harmonic coefficient inherits the signed permutations from the graphs. A nonzero harmonic of positive degree has mean zero and both signs. The classification of the radial case follows from (1).

To check the first nonconstant angular term of an individual $`u=u_M`$, use the three infinitesimal rotations $`X_i`$ in its tangential coordinates. The functions $`X_i u`$ solve the exact linearization of (4) at $`u`$ by rotational equivariance. By §4 they are $`O_*(r^{a+1})`$, since $`X_i u_0=0`$. Infinitesimal rotations preserve each harmonic degree, and $`X_i u`$ have no degree zero, odd degree or degree two. Thus the extraction in §4 and the argument of §§5–6 apply, using the exact linearization case in (12).

It is impossible that all $`X_i u`$ vanish on a tail. Otherwise the support of $`M`$ near $`n`$ would agree with that of every tangential rotation of $`M`$. By the same analytic continuation on the sphere minus both finite pole sets, the two supports would agree everywhere. A tangential rotation moving one of the other poles outside the pole set contradicts W1 and T1. Indeed the support is smooth off the poles and fails to be $`C^2`$ at each pole by the positive $`9/7`$ term of T1. Now take the smallest exponent of the nonvanishing $`X_i u`$. The three leading angular coefficients at that exponent, counting zeros, lie in the same harmonic degree by (9). With $`\overline u`$ the spherical mean, the identity $`\Delta_{\mathbb S^2}u=\sum_i X_i^2 u`$ and inversion on the zero-mean space give (2) for $`u-\overline u`$. The remainder is preserved in all orders by sphere elliptic estimates, also after $`r\partial_r`$ derivatives. The recovered coefficient cannot be zero since applying $`X_i`$ back would contradict a nonzero leading term. This finishes D1.

Finally, for $`s>0`$ small and unit $`\theta\in n^\perp`$,
$$
 h_M(n+s\theta)-h_N(n+s\theta)
    =-\left(\frac{s}{a C}\right)^{2\lambda_j/7}Y_l(\theta)
                   +O(s^{2\lambda_j/7+\epsilon'})                        \tag{17}
$$
for some $`\epsilon'>0`$, uniformly in $`\theta`$. Indeed the supports in this chart equal one plus the Legendre transforms of the local graphs. For every interpolated graph between them the maximizing point at slope $`s\theta`$ is
$$
          x=r_0(\theta+O(r_0)),\qquad r_0=(s/(a C))^{2/7}.
$$
The §4 rate and its gradient estimate show first $`|x|\asymp r_0`$ and then this sharper bound, using $`\nabla(Cr^a)=aC r^{a-1}\theta`$. These points are unique and interior for small $`s>0`$ by strict convexity and uniform positive height on a fixed outer sphere. At the two endpoints they are the actual support points by the singleton contact and compactness. Differentiating the Legendre value in the interpolation parameter gives minus the graph difference at that point. D2 and integration give (17).

The homogeneous harmonic polynomial associated to $`Y_l`$ cannot vanish identically on the coordinate plane spanned by $`e_1,e_2`$. It is even in the orthogonal coordinate by reflection. If its restriction were zero, the harmonic equation would force every successive even coefficient in the orthogonal coordinate to vanish. Consequently its evaluation at $`e_1+v e_2`$ is a nonzero polynomial in $`v`$ of degree at most $`l`$, by homogeneity. At $`v=1/k`$ its leading nonzero power gives $`Y_l(\theta_k)\sim c_0 k^{-j_0}`$ for some $`c_0\ne0`$ and $`0\le j_0\le l`$. With $`s=e^{-k}`$ the error in (17) is smaller by an exponential factor up to this polynomial loss. This proves D3.

## 8. Input record and checks

* Note [T1](T1-Tangent.md), T1 and T2, with the prior method attribution there to the OpenAI affine Bernstein preprint §§4.1–4.3. Note [W1](W1-Separation.md), free smooth positive curvature and analyticity, symmetry and contacts within the 4D cube scope. Their hypotheses allow distinct supporting planes with possibly coincident faces in Corners C11.
* [Trudinger and Wang, The affine Plateau problem](https://arxiv.org/pdf/math/0405541#page=17), author PDF, §§1, 4 and especially Theorem 4.2, applied on buffered balls with the uniform modulus checked above. The only other local estimates used are ordinary interior elliptic estimates for smooth uniformly elliptic equations on fixed patches.
* Reproduction of the characteristic calculation can be done by direct polynomial expansion of (8)–(9). At $`l=0`$ the four roots are $`0,9/2,(9\pm\sqrt{249})/4`$. For $`l=2`$ there is again a neutral exponent $`9/2`$, so the coefficient argument using only the scalar pole flux would fail in a class allowing quadratic harmonics. At $`l=4`$, $`\sum_i\theta_i^4-3/5`$ is an allowed nonconstant angular harmonic and $`8`$ is an indicial root. This verifies an available mode of the limiting linear equation only.
