# Note F21. Pressure and physical derivative certificates for one four-cube trial

## 1. Statement

Consider the generalized affine area in the single fixed cube $`[-1,1]^4`$ with zero volume coefficient. Take **exactly** the homogeneous function in Note [F20](F20-AxisEnd.md) §2, with its §8 integers. Use Note [F16](F16-TrialContinuation.md) (1)–(5) and §3 and the five rows of Note [F19](F19-TrialTolerances.md) §1. The checks here apply on the whole indicated domains, including across the boundaries of physical sectors.

**F1.** This function $`q`$ is a signed-permutation invariant gauge as in [F16](F16-TrialContinuation.md) §1. It is smooth with positive gauge Hessian off the eight coordinate poles, with
$$
 q(n_{\rm pole}+X)=1+C R^A+O_*(R^{A+1}),\qquad A=9/2,\quad R=|X|,
 \quad .360634<a:=AC<.360635 .
$$
In the weak estimate of [F16](F16-TrialContinuation.md) (5) and the pressure comparison of [F16](F16-TrialContinuation.md) (9) it satisfies
$$
 \left|\int\mathscr R(q)\psi\right|\le 7.72\cdot10^{-13}N(\psi),
 \qquad |8M(C)-kJ(q)|\le 4.85\cdot10^{-10}.                         \tag{1}
$$
As in F16, $`\mathscr R`$ is the free Euler density and $`M(C)`$ the size of the point mass at each pole. The test in the first estimate can be any invariant free test in F16, with extension by energy density.

**F2.** All of [F19](F19-TrialTolerances.md) (2) holds. In its last line the bound can be taken to be $`1.5\cdot10^{-11}`$ on the full sphere at one pole.

**F3.** All of [F19](F19-TrialTolerances.md) (3) and (4) holds, including the full balls prescribed in that paper.

These are simultaneous trial checks. They leave two separate tasks in the proposed route to uniqueness. One needs energy coercivity, for example [F17](F17-RayCoercivity.md) (4) at solutions in the specified enclosure, to get a stationary root by F16 and F19. One then needs the comparison with rival data, for example [F14](F14-PressureError.md) (2) at the root, to force every global maximizer to equal it. Neither assertion is assumed in the calculations here or proved by them. We give a finite reproducible calculation with error bounds below.

## 2. Coordinates, domains and pointwise calculation

Use [F20](F20-AxisEnd.md) §§2–3. In a physical chart abbreviate $`q=q(n_{\rm pole}+X)`$, $`X\perp n_{\rm pole}`$. Put $`H=D^2_Xq,\ \widehat H=R^{2-A}H,\ \theta=X/R,\ \lambda=9/4,\ S=2^{-24}`$. We use $`n`$ for the variable direction in [F20](F20-AxisEnd.md) (5), distinct from the fixed pole. Thus $`v_i=\rho n_i`$ is a signed square root of $`y_i,\ s=\rho^2=1-y_0,\ z_i=n_i^2,\ P=s^\lambda,\ D_0=\sqrt{1-P}`$. Write
$$
 L_i=L(y_i)=\{1-(1-y_i)^\lambda\}/y_i,\quad
 F_i=v_i\sqrt{L_i},\quad X_i=F_i/D_0,\quad
 \mathcal L=\sum z_i L_i,\quad U=R/\rho=\sqrt{\mathcal L}/D_0,\qquad
 q=g/D_0,\quad g=1+P V .
$$
Use continuous extension at zero for $`L`$. Take the three transverse coordinates in increasing order of absolute values, so $`z_1\le z_2\le z_3`$. Our rectangular coordinates are
$$
  z=(u,(1-u)v,(1-u)(1-v)),\qquad 0\le u\le1/3,\quad 0\le v\le1/2.
$$
Only unsubscripted $`v`$ denotes the scalar here. In particular with $`y_0=1-s`$ the operators in [F20](F20-AxisEnd.md) (9) become
$$
 \delta_i=s\partial_{y_i}=s\partial_s+(\mathbf1_{i=1}-u)\partial_u
  +\frac{\mathbf1_{i=2}-(1-\mathbf1_{i=1})v}{1-u}\partial_v.            \tag{2}
$$

The domain $`0<s\le S`$ has already been checked in F20. Each physical sector has $`|X_i|\le1`$ and $`y_i\le1-s`$. We include an enlargement $`|X_i|\le1.007`$. This implies $`y_i\le 1-s+1/64`$. Indeed for $`s\le1/2`$ use $`y_i\le s`$. Otherwise $`(1-y_i)^\lambda\ge s^\lambda-.014049(1-s^\lambda)`$ and
$`\lambda(1/2-1/64)^{5/4}/64>.014049`$. Consequently $`s\le 3(1+1/64)/4<49/64`$. Also $`u\le(1-u)v`$ gives $`z_3\ge (1-v)/(1+v)`$, hence $`v\ge 2s/(1+1/64)-1`$.

Take the following sixteen closed rectangular panels with the indicated $`s`$-ranges, all using the above full $`u,v`$ ranges except for the lower $`v`$ limits in the last four.

* For $`j=0,\ldots,9`$ take $`[4^j S,4^{j+1}S]`$.
* For $`j=10,11`$ take $`[1/16,1/4]`$ and $`[1/4,1/2]`$.
* For $`i=8,\dots,11`$ take $`j=i+4`$ and $`[i/16,(i+1)/16]`$, with the very last upper endpoint increased to $`49/64`$. Use $`v\ge\max(0,(4(i-8)-1)/32)`$.

These lower limits are no larger than the bounds just proved on their panels. The panels cover all the required sorted data for $`s\ge S`$.

Here are details of evaluating the geometry with no square roots of $`z_i`$ in the arithmetic. In [F20](F20-AxisEnd.md) (7)–(9) write
$$
 \bar a=D_0 a_0=1-P+\lambda P\sum z_i\eta_i,\quad
 \eta_i=L_i/(\lambda(1-y_i)^{5/4}),\quad
 b_i=\eta_i^{-1}+\frac{5y_i}{2(1-y_i)},\quad
 G_0=\frac{g-2P\sum z_i\eta_i g_i}{\bar a} .
$$
Here $`g_i=\delta_i V+\lambda V,\ g_{ij}=\delta_i g_j+(\lambda-1)g_j`$.
Let $`\bar M`$ denote F20's matrix $`M`$ after row multiplication by $`L_i`$ and replacement of $`n_i n_j`$ by $`z_j`$. The latter is a diagonal similarity when all $`n_i\ne0`$, with determinant and trace identities extending by continuity. Set $`\mathfrak D=\det\bar M,\ c_2=45/32+81P/(64(1-P))`$. In the calculation
$$
 \bar M_{ij}=2\delta_{ij} b_i L_i(g_i+9G_0/8)
                   +4L_i z_j(g_{ij}+c_2 G_0).                            \tag{3}
$$
Here $`\delta_{ij}`$ is the Kronecker symbol. The interval checks prove $`g>0,\ \mathfrak D>0`$ on the panels, see §§5–6 and the computation below. For instance these two quantities have certified reciprocals and positive constant Chebyshev coefficients including errors. Positivity follows by continuity and positive Chebyshev mean. By [F20](F20-AxisEnd.md) (7) this proves nonvanishing of $`\det H`$ on the covered region. The inertia is fixed by continuation from the small end along physical rays, where $`H>0`$ by [F20](F20-AxisEnd.md) F1. Thus $`H>0`$ throughout the required chart regions. As these sectors cover the punctured space by homogeneity, [F20](F20-AxisEnd.md) F1 gives a positive homogeneous function with positive gauge Hessian off the poles and zero transverse Hessian at the poles. It is convex on every line, also through the origin after setting $`q(0)=0`$, hence a gauge. Its body has unit intercepts and lies in the cube by reflection symmetry. On sectors $`1\le q\le 4`$ by the intercepts, convexity and reflections.

For the free Euler calculation use $`w_i=\delta_i\log W`$, where F20's $`W`$ has logarithm, up to a constant,
$$
 -3\log s-3\log g-\tfrac45\log\mathfrak D+
   \tfrac85\log\bar a-\tfrac45\log(1-P)+2\sum_i\log(1-y_i).
$$
In (3) replace $`g_i,g_{ij},G_0`$ by
$`w_i,\ \delta_i w_j-w_j+w_iw_j,\ P(1-2\sum z_i\eta_i w_i)/\bar a`$, respectively, obtaining $`\bar N`$. By [F20](F20-AxisEnd.md) (8)–(9)
$$
      Z=P r_q=3P-\frac{g}{5}\operatorname{tr}(\bar M^{-1}\bar N),
                 \qquad R^A r_q=U^A Z.                                   \tag{4}
$$
We use the absolute coefficient bound for $`Z`$ on each panel, with $`U\le 1.5/\sqrt{1-s_+^\lambda}`$, $`s_+`$ its upper endpoint. This gives $`R^A |r_q|<2\cdot10^{-11}`$ there. On $`0<s\le S`$ we use the $`10^{-9}`$ bound in [F20](F20-AxisEnd.md) (2).

## 3. Weak pressure and mass discrepancy

Let $`f=(\det\widehat H)^{1/5}`$, $`d\omega=d\theta\,dR/R`$ with ordinary area measure on the sphere. Use the eight sectors once, ignoring boundary overlap. On these sectors put
$$
 K_*=\sup\frac{\theta^t\widehat H\theta\,q^{3/2}}{\sqrt f},\qquad
 W_*=\int_{s\ge S}(q^{-4} f R^A r_q)^2 R^A\,d\omega .                    \tag{5}
$$
The weak constant can be taken to be
$$
           10^{-15}+\tfrac{16}{45}K_*\sqrt{W_*}.                         \tag{6}
$$
Indeed $`R^3\mathscr R(q)=-q^{-4} f R^A r_q`$. The first term is [F20](F20-AxisEnd.md) (3). For the second apply Cauchy–Schwarz and bound $`\|R^{-A/2}\psi\|_{L^2(d\omega)}`$ on whole sector rays, including $`s<S`$. Apply [F16](F16-TrialContinuation.md) §2 twice to the radial derivatives, with $`h=A/2,A/2-1`$ and vanishing data toward zero. This costs $`1/[(A/2)(A/2-1)]=16/45`$ and leaves the norm of $`R^{2-A/2}\partial_{RR}\psi`$. Use
$$
   |\partial_{RR}\psi|\le R^{A-2}\theta^t\widehat H\theta\,|D_q\psi|,
     \qquad d\mu=q^{-3}f R^A d\omega.
$$
This proves (6), without needing to bound transverse derivatives with the radial entry. On $`s\le S`$, $`K_* `$ restricted there is at most 2 by [F20](F20-AxisEnd.md) §5, using $`\det\widehat H>.15`$ and $`\|\widehat H\|_{\rm op}\le1.27`$.

Let $`W_j`$ be upper bounds for the portions of $`W_*`$ in the panels. The second test of (1) follows by [F16](F16-TrialContinuation.md) (9) from
$$
 \int|\mathscr R(q)|q\,dX
 \le 2\cdot10^{-11}+
       4\sum_j \sqrt{\frac{32\pi W_j}{A(1.5 s_{j,-})^{A/2}}} .            \tag{7}
$$
Here $`s_{j,-}`$ denotes a lower endpoint. Use [F20](F20-AxisEnd.md) (3), $`q\le4`$ and Cauchy–Schwarz with the same weights, integrating $`R^{-A}d\omega`$ above the lower radius. In the actual sectors $`y_i\le1/2`$, so $`L_i\ge L(1/2)>1.5`$, $`R^2\ge1.5s`$.

Here are explicit formulas for these bounds. Put $`\mathcal B=\sum_{ij}z_i(\eta_i/L_i)\bar M_{ij}\eta_j`$, where $`\eta_i/L_i=(1-y_i)/\lambda+y_i\eta_i`$. From [F20](F20-AxisEnd.md) (7)–(8)
$$
 \begin{split}
 f&=U^{-3/2}D_0^{7/5}\mathfrak D^{1/5}
       (\bar a\lambda^3)^{-2/5}\prod_i(1-y_i)^{-1/2},\\
 \theta^t\widehat H\theta
    &=U^{-5/2}D_0^5\mathcal B/(\bar a^2\mathcal L).
 \end{split}
$$
Indeed the $`i`$-th component of $`G\theta`$ for the matrix $`G`$ in [F20](F20-AxisEnd.md) (7) is
$`D_0^2 n_i\eta_i/(\bar a\sqrt{\mathcal L})`$. Thus the square of the quantity under the supremum in (5) equals
$$
 \frac{(1-P)^{91/20}\lambda^{6/5}(\prod_i(1-y_i))^{1/2}
                        g^3\mathcal B^2}
      {\mathcal L^{15/4}\bar a^{18/5}\mathfrak D^{1/5}}.                  \tag{8}
$$
Using $`d\omega=(\det J)\,ds\,dn/(2sU^3)`$ with $`J=dX/d(v_i)_{i=1}^3`$ and $`dn`$ sphere area, the integral $`W_*`$ becomes
$$
 4\int s^{5/4}w_* Z^2\,ds\,dn,\quad
 w_*=\frac{\mathcal L^{15/4}\mathfrak D^{2/5}(\bar a\lambda^3)^{1/5}}
             {(1-P)^{17/20}g^8}
        \prod_i \frac{(1-y_i)^{1/4}}{\sqrt{L_i}} .                       \tag{9}
$$
The integral is over one sector with $`s\ge S`$, since the prefactor includes all eight. Bound $`\prod(1-y_i)\le(1-s/3)^3`$ in (8). Each product factor at the end of (9) is at most $`.68`$. Use $`L_i\ge\lambda(1-y_i/2)^{5/4}`$ by convexity in F20's integral for $`L`$, then maximize the resulting upper bound at $`y_i=1/3`$. On each panel use interval bounds on $`\mathcal L,P,g,\bar a,\mathcal B,\mathfrak D`$ in (8)–(9), after bisecting $`s`$ four times and each of $`u,v`$ twice. Take maxima over the resulting subpanels. Denote the bound on $`w_*`$ by $`w_+`$.

For sorted absolute coordinates the measure $`dn`$, summed over the signs and orders, is $`12\,du\,dv/\sqrt{uv(1-v)}`$. This follows by the square map from each octant and the substitution for $`z`$. Enlarge to the full rectangular panel for an upper bound. Let each coordinate run affinely from its lower to upper limit with parameters $`t_s,t_u,t_v\in[0,1]`$, writing $`\Delta`$ for the corresponding interval lengths. We take
$$
 W_j=48w_+ s_+^{1/4}\Delta s\,
       4\sqrt{\frac{\Delta u\Delta v}{1-v_+}}\,
       I_j,\qquad
 I_j\ \ge\int_{[0,1]^3} s Z^2\,dt_s\,
                   \frac{dt_u\,dt_v}{4\sqrt{t_u t_v}} .                 \tag{10}
$$
The square root may be rounded upward. For $`I_j`$, use the order-zero Chebyshev enclosure of $`Z^2`$ in §6, including a scalar error times the midpoint of $`s`$. The moments of $`T_l(2t-1)`$ with weights $`dt`$ and $`dt/(2\sqrt t)`$ are respectively $`1/(1-l^2)`$ for even $`l`$ and zero for odd $`l`$ in the first case, and $`1/(1-4l^2)`$ for every $`l`$ in the second. These follow from $`T_l(\cos x)=\cos(lx)`$, and $`T_l(2x^2-1)=T_{2l}(x)`$. Multiply by $`s`$ using $`2T_1T_l=T_{l+1}+T_{|l-1|}`$.

The calculation gives $`K_*\le3.021,\ \sqrt{\sum W_j}<7.17\cdot10^{-13}`$. Substitution with the actual outward rounded bounds into (6) and (7) gives (1).

## 4. End matrix and weighted pressure

On $`s\le1/256`$, $`1.49<U<1.51`$ by the integral for $`L_i`$, and $`\det J\le3.6`$ by [F20](F20-AxisEnd.md) (7), since $`\eta_i\le1.01,\ F_i'\le1.5`$ and $`1-P> .99999`$. For the derivative bound on $`F_i`$ use $`L_i\ge\lambda(1-y_i)^{5/4}`$. This domain contains $`R\le.08`$, by the radial increase of $`s`$ in [F20](F20-AxisEnd.md) §2. Use F20 when $`s\le S`$. On the first eight panels test
$$
  (1-\delta)\widehat H_0\ \le\ \widehat H\ \le\
    (1+\delta)\widehat H_0,\qquad
  \widehat H_0=a(I+(A-2)\theta\theta^t),\qquad
  \delta=\tfrac34\lfloor(1.49^2s_c)^{3/4}\rfloor_{\rm low}
                                      (s/s_c)^{3/4},                   \tag{11}
$$
where $`s_c`$ is the panel midpoint and the lower bound is computed in steps of $`10^{-18}`$. In particular $`\delta\le.75R^{3/2}`$. These inequalities imply the F19 bound on $`B_{\rm end}-I`$ by congruence, and $`0\le q-1\le.1R^A`$ by radial integration from zero.

For clarity we give the precise finite matrix test. Pull back $`H_0=R^{A-2}\widehat H_0`$ by $`D_0 J^t H_0 J/s^{5/4}`$, use the same row and similarity factors as in (3), and call the result $`\bar M_0`$. Write $`m_0=A(V_0+1/2)=a\lambda^{9/4}`$ as in [F20](F20-AxisEnd.md) (6). At the pole only the polynomial rows contribute to $`V_0`$, giving
$$
 V_0=3^\lambda\frac3D\sum_{(i,j,n,v)\ {\rm in\ jac}}
                v(\mathbf1_{j=0}+(-1)^n\mathbf1_{i=0}).
$$
Put $`Y_i=L_i/\lambda,\ Y=\mathcal L/\lambda,\ h_i=(1-y_i)^{5/4},\
 \tau=\lambda P/(1-P),\ t=Y^{1/4}(1-P)^{-7/4}`$. Then
$$
 \frac{(\bar M_0)_{ij}}{\lambda m_0}
 =\delta_{ij}tYh_i^2+
 z_j Y_i\left[\tfrac52 t h_i h_j+
              \tfrac72 tY\tau(h_i+h_j+\tau Y)\right].                   \tag{12}
$$
This follows by multiplication with
$`D_0J=\operatorname{diag}(F_i')+\tau(\sqrt{L_i}n_i)_i n^t`$.
Check all three leading principal minors for each sign in
$$
       \frac1{\lambda m_0}
       \big(\bar M_0\pm\delta^{-1}(\bar M-\bar M_0)\big)
$$
by the Bernstein bounds of §6, bisecting each variable twice. Each minor is $`>.06`$. Multiplication by a positive diagonal on the left preserves signs of these minors, and the similarity preserves each minor, including by continuity on faces. Thus the original symmetric matrices pass Sylvester's criterion, proving (11).

Now $`b(q,B_{\rm end})\le1.03`$, by (11), the bound in F20 and $`q\ge1`$. Use $`R^A r_q=U^A Z`$ and the measure change of §3. The squared contribution from one of the first eight panels to the weighted end norm in [F19](F19-TrialTolerances.md) (2) at one pole is at most
$$
 .08\,(3.6)(1.51)^5(1.03)^2\,4\pi
        \left(s_-^{-1/2}-s_+^{-1/2}\right)\sup |Z|^2 .                   \tag{13}
$$
One integrates over the whole sphere, using the common upper bound by symmetry. Summing and taking the square root, then adding $`8\cdot10^{-12}`$ from F20, gives the bound in F2.

## 5. Physical balls and higher derivatives

Use the F19 table verbatim. To evaluate the center and ball tests in its physical coordinates, let $`I`$ be a list of $`j`$ indices from $`1,2,3`$ and define
$$
  T_I=\rho^{j-A}D_0^{1-j}\left(\prod_{\ell\in I}F_\ell'\right)
                  \partial_{X_I}^j q=n^\epsilon f_I,\qquad
           \epsilon_i=\#_I(i)\pmod 2\ \in\{0,1\}.
$$
Denote the order $`j`$ tensor by $`T^{(j)}`$. Parities allow all computations in $`s,u,v`$. In particular multiplying two entries introduces a factor $`z_i`$ for each index with both parities one. With $`E=\operatorname{diag}(1/F_i')`$ put
$$
  \Lambda=\mathcal L^{5/4}(1-P)^{-7/4},\quad
  \gamma=\lambda P/\bar a,\quad
  \widehat G=I_3-\gamma(\eta_i n_i)_i n^t .
$$
Then $`G=\widehat G E`$ for F20's matrix, and
$$
 \begin{split}
 f_{(i)}&=2(g_i+9G_0/8),\\
 T^{(2)}&=\widehat G^t M\widehat G,\qquad
 \widehat H=E T^{(2)}E/\Lambda,\qquad
 E_{ii}^2=\eta_i\big((1-y_i)/\lambda+y_i\eta_i\big).
 \end{split}                                                             \tag{14}
$$
The first formula follows by differentiating $`q=g/D_0`$ using $`J^{-1}`$, and the rest by [F20](F20-AxisEnd.md) (7)–(8). For example put $`d_i=b_i f_{(i)},\ Q_{ij}=4(g_{ij}+c_2G_0),\
 m_i=d_i\eta_i+\sum_j Q_{ij}z_j\eta_j`$. Then
$$
   T^{(2)}_{ij}=\delta_{ij}d_i+n_i n_j
        \left[Q_{ij}-\gamma(m_i+m_j)+\gamma^2\sum_l m_l z_l\eta_l\right].
$$

Starting at $`j=2`$, obtain order $`j+1`$ from
$$
 \begin{split}
 B_l&=2\delta_l f_I+
    \left[A-j-|\epsilon|-(j-1)\tau+
    \#_I(l)\,s\left(\frac{L'(y_l)}{L_l}+\frac{5}{2(1-y_l)}\right)\right]f_I,\\
 f_{Ii}&=\epsilon_i f_I+
    z_i^{\epsilon_i}\left[B_i-\gamma\sum_l\eta_l(\epsilon_l f_I+z_l B_l)\right].
 \end{split}                                                             \tag{15}
$$
In fact use $`\rho\partial_{v_l}=2n_l\delta_l`$ on functions of the squares and
$`\rho\partial_{v_l}n^\epsilon=n^\epsilon(\epsilon_l/n_l-|\epsilon|n_l)`$
away from coordinate zeros. The terms involving $`\tau`$ and $`L'`$ come from the logarithmic derivatives of $`D_0`$ and $`1/F_l'`$ in the formula for $`\partial^j q`$. Apply $`\widehat G`$ for the change of derivative, then remove the new parity factor. The resulting formula extends to coordinate zeros.

Let $`D_2=\det(T^{(2)}/\lambda)`$, $`C_2=\operatorname{adj}(T^{(2)}/\lambda)`$, and for $`j=3,4`$ set
$$
  A_j=\lambda^{2-j}
      \left\langle T^{(j)}/\lambda,\ C_2^{\otimes j} T^{(j)}/\lambda\right\rangle .
$$
Compute by contracting one index at a time, retaining symmetry among already contracted and uncontracted indices separately. The square of the normalized derivative in [F19](F19-TrialTolerances.md) (4) is
$$
                   (\mathcal L\Lambda)^{j-2}A_j/D_2^j.                   \tag{16}
$$
Indeed all $`F_i'`$ cancel, as do the powers of $`\rho`$, leaving $`(U^A D_0)^{j-2}`$ and the metric $`(T^{(2)})^{-1}`$ in each slot. For the other tests use
$$
 R^2=s\mathcal L/(1-P),\quad q^2=g^2/(1-P),\qquad
 |\nabla q|^2/q^2=
 \frac{s^{7/2}(1-P)}{g^2}\sum_i z_i E_{ii}^2 f_{(i)}^2 .                  \tag{17}
$$
At a center let $`e_1,e_2,e_3`$ be the elementary symmetric functions of $`E T^{(2)} E`$ on its eigenvalues. Test strict positivity of
$$
 e_1-3h\Lambda,\quad e_2-2h\Lambda e_1+3(h\Lambda)^2,\quad
 e_3-h\Lambda e_2+(h\Lambda)^2 e_1-(h\Lambda)^3 .
$$
These imply $`\widehat H>hI_3`$, since the determinant polynomial of the shifted matrix plus $`tI_3`$ is then positive for all $`t\ge0`$. Test the determinant and area inequalities of [F19](F19-TrialTolerances.md) (3) by $`\det\widehat H=e_3/\Lambda^3`$ and $`(q^{10}e_3)^3\le V_*^{20}\Lambda^9`$.

Test each center row on all possibly intersecting cells, including row endpoints. After the center bounds, points of the prescribed balls have $`|X_i|\le1+\ell r_+/\sqrt h\le1.007`$ and
$$
      (1-\ell/\sqrt h)r_-\le R\le (1+\ell/\sqrt h)r_+,
$$
by F19's formula for the ball map. Use the inequalities of [F19](F19-TrialTolerances.md) (4) for each row on this enlarged range with the enlarged $`y_i`$ bounds of §2. For $`s\le S`$, only row one is possible. Its pointwise bounds follow throughout that region by [F20](F20-AxisEnd.md) §§5–6, which also give the center tests there. For $`s\ge S`$ the computation uses the polynomial bounds in §6 and bisects when needed. A subpanel can be discarded if $`u>(1-u)v`$ or $`s(1+(1-u)(1-v))>1+1/64`$ throughout. The center tests use cutoff 1 in place of $`1+1/64`$. All discarded cells have a strict separating inequality, and all other leaves pass the required tests. This proves F3.

## 6. Finite enclosures and arithmetic details

Here we give the justification of the computation in §8. All operations for the inequalities use integers and rationals. A panel variable is written as midpoint plus half-length times a variable in $`[-1,1]`$. Use products of the ordinary first-kind Chebyshev polynomials in the three such variables.

### Coefficient bounds

At order $`d=0,\ldots,4`$, take the sum of absolute coefficients times
$$
             \omega_d(k)=2^{\lceil d |k|_1/24\rceil}.
$$
In particular at every order this bounds the uniform norm. Products cost at most the product of the norms, by the sum and difference formula in each variable and submultiplicativity of the weights. A derivative in a normalized variable costs at most 2600 from order $`d`$ to $`d-1`$. Indeed the sum of absolute coefficients of $`T_n'`$ is $`n^2`$, by the sine quotient, with all output indices smaller. For total degree $`m=24j,\ldots,24j+23`$, the cost is at most $`m^2 2^{1-m/24}\le 24^2(j+1)^2 2^{1-j}\le2592`$. The derivative in the original variable also divides by the half-length. Use (2) to pass to $`\delta_i`$.

A coefficient and a single error are integers in units of $`1/K,\ K=2^{256}`$. The error encloses all unrepresented contributions in the current norm. Addition, scalar multiplication and deletion of coefficients use the triangle inequality, charging rounding in that norm. For a product of stored parts, skip pairs when the two bit lengths of the absolute coefficient integers, increased by the two log weights, sum to at most the cutoff in the program. Charge the sum of products of the two absolute weighted integers for skipped pairs, in units of $`1/K^2`$, using the histograms by bit length. For retained pairs truncate the signed product toward zero after division by $`8K`$ and add it at the eight sum and absolute difference indices including repetitions. Charge eight units of $`1/K`$ times the product of the two weights. The computation also charges any later pruning and both incoming errors by the product bound. Dropping to lower order never increases error. The cutoffs change speed and error size only.

For a reciprocal, Newton iteration supplies a candidate polynomial $`Y`$ with stored coefficients only. For the actual input $`X`$ bound $`t=\|1-XY\|`$ using the calculated product error and the incoming uncertainty of $`X`$. Return the candidate only when $`t<1`$, adding $`\|Y\|t/(1-t)`$ for the inverse by geometric series. The constant coefficient of $`X`$ is tested positive including its incoming error. For powers of $`1+x`$ by binomial series, use $`\|x\|\le3/4`$ and stop with four times the norm of the first omitted term once its ratio bound from the preceding term is also $`\le3/4`$. Subsequent ratio bounds are no larger than the maximum of this bound and $`\|x\|`$. Positive scalar root bounds are by integer powers and directed rounding.

### Construction from the trial

The polynomial part of [F20](F20-AxisEnd.md) §2 is converted by binomial expansion in $`y_1,y_2,y_3`$ with $`y_0=1-s`$. The two orders in a partition use the identity for $`J_{ijn}(1-t)`$ proved there. The coefficients of $`L_i^*`$ are integers, since with $`m=2i>0`$ the binomial factor times $`m/(m+j)`$ equals $`\{\binom{m+j}{2j}+\binom{m+j-1}{2j}\}/2`$ and is multiplied by $`(-4)^j`$. For fixed total degree $`m`$ and monomial $`y_1^i y_2^j y_3^{m-i-j}`$, convert the factors
$$
    s^m,\qquad u^i(1-u)^{m-i},\qquad v^j(1-v)^{m-i-j}
$$
by exact Chebyshev products with affine functions before rounding. For the polar rows, first work with univariate series up to degree $`N=1024`$, in units $`1/Q,\ Q=2^{3190}`$. The distinguished pole at $`y_0`$ uses the variable $`x=1-s/s_c`$, $`s_c`$ the panel midpoint. Extract the constant $`s_c^{m/D}(w/(w+D s_c))^r`$ and handle $`y_0^p`$ separately. For the other three poles take $`x=y_i`$ and extract $`(w/(w+D))^r`$. Here $`D=2^{114}`$ as in F20. The remaining factors to expand are
$$
 x^b (1-x)^{m/D}(1-cx)^{-r},\qquad
 (b,c)=(0,D s_c/(w+D s_c))\ \text{or}\ (p,D/(w+D)).
$$
Combine the angular coefficients and, for $`i\ne0`$, divide by $`(1-x)^{2k+3l}`$ by repeated prefix sums for the monomial $`E^k T^l`$ of [F20](F20-AxisEnd.md) §2. Then evaluate those angular polynomials on the three other unnormalized coordinates in this latter case. At the distinguished pole use $`z`$ directly. These are precisely the four terms in the polar sum.

For the coefficients $`a_n`$ before shifting by $`b`$, use $`a_{-1}=0`$ and
$$
 (n+1)a_{n+1}=[n(1+c)+cr-m/D]a_n+c[m/D+1-r-n]a_{n-1}.
$$
This follows by logarithmic differentiation. Use the same rule for plain powers and the shifted binomial recurrence for $`[1-(1-x)^p]/x`$. In particular $`\eta_i`$ is $`1/\lambda`$ times one minus the latter function with $`p=-5/4`$, and $`b_i L_i=\lambda(1-y_i)^{5/4}+(5/2)y_i L_i/(1-y_i)`$. The coefficient algorithm includes the series for $`P`$ and for the factors $`(1-y_i)^\lambda`$ of $`V`$. Finally $`3^\lambda=9\sqrt[4]3`$.

Here are generous error details for these univariate steps. The $`s_c^{m/D}`$ are enclosed by iterated integer square roots and products with lower and upper endpoints at scale $`Q`$, with final width checked at most $`2^{64}`$ units. Each of the two sets of signed coefficients in the polar and angular lists has individual magnitude at most $`2^{60}`$ after division by $`D`$. The initial errors of each recurrence are therefore at most $`2^{126}`$ units. The sum of the two absolute recurrence multipliers is at most 40 through $`n=15`$. For $`n\ge16`$ the first multiplier is at most 3 and the second at most 2, using $`0\le c\le1,\ 0\le r\le11,\ 0\le m/D\le17`$. Thus errors are at most $`2^{230}4^n`$ units including the unit per downward rounding. The shifted binomial recurrence obeys the same bound. After sums over at most 1024 rows, angular combination, at most ten prefix sums (each costing at most $`1025`$) and rounding, the absolute coefficient errors for each input to the tensor conversion below are less than $`2^{-400}`$. This also covers the simpler series for $`L_i,\eta_i,b_i L_i,(1-y_i)^\lambda,(1-y_i)^{-1}`$ and $`P`$.

The exact coefficients of these univariate inputs, at every index $`n`$, are bounded by
$$
                        2^{86}\binom{n+37}{37}.                         \tag{18}
$$
Indeed majorize the three power factors coefficientwise by powers of $`(1-x)^{-1}`$ with exponents $`17,11,10`$, respectively. The product of the sum of absolute polar coefficients and the maximum absolute angular coefficient after normalization is checked at most $`2^{86}`$. The shift $`x^b`$ only decreases the majorant. The auxiliary functions satisfy (18) directly by their binomial expressions.

### Tensor conversion, truncation and integer ranges

In every use the univariate variable is a product $`x=\prod_{j=1}^3(c_j+d_j t_j)`$ of affine functions of the three normalized variables $`t_j`$, allowing factors one. Write $`r_0=9/8`$ here and
$$
           H_j=c_j+r_0|d_j|,\qquad \sigma=H_1H_2H_3 .
$$
All $`c_j\ge0,\ H_j>0,\ 0<\sigma\le27/40`$, as checked. Because $`r_0^{24}\ge16`$, the order-four weight is at most $`2r_0^{|k|_1}`$. Work temporarily with weights $`r_0^{|k|_1}`$, which multiply across variables. Bound the exact series tail beyond $`N`$ by (18) times $`\sigma^n`$, summed by the first omitted term and ratio upper bound $`\sigma(N+39)/(N+2)`$. The computation verifies that even twice this bound is below $`2^{-220}`$.

For $`n\le N`$ generate the weighted coefficients of $`((c_j+d_j t_j)/H_j)^n`$ by integer recurrence for multiplication by an affine function, using exact denominators until conversion to units $`1/K`$. The weighted absolute sums before rounding are at most one by the Chebyshev product bound. Combine the three lists with the univariate coefficient times $`\sigma^n`$ as the fourth factor. The latter is computed by rounding down $`\sigma^n`$ iteratively in units $`1/Q`$, at cost $`\le4/Q`$, using the univariate error bound above and rounding down the combined value to units $`1/K`$. Its error is $`<2/K`$, since (18) through $`N`$ is $`<2^{500}`$. Its stored absolute value is checked $`\le1024`$.

In the four-factor product, magnitudes below $`2^{-248}`$ can be dropped, including intermediate products after multiplication and truncation in units $`1/K`$. When testing this cutoff on the product with the largest fourth factor the lists are sorted by decreasing absolute value. Each resulting product, including an omitted product, has absolute error below $`2^{-230}`$. Indeed each of the first three factors has magnitude at most one before and after rounding, each rounding costs at most $`1/K`$, and even omitting an intermediate magnitude costs at most $`1024\cdot 2^{-248}`$ plus those rounding costs multiplied by at most 1024. For a fixed univariate input, the number of products including omitted ones is at most $`1025^4<2^{41}`$, by the power and three degree bounds. At the potential last power $`n=1024`$ the fourth list has already been dropped, as checked by the length bound. The final weighted integer sum at an index may also be dropped at magnitude $`\le 2^{-225}`$, on at most $`2^{30}`$ output indices. Thus, converting back with the factor two on weights, $`2^{-180}`$ covers the total of these errors and the series tail. We charge the final division by $`r_0^{|k|_1}`$ separately at one unit times the order-four weight per output coefficient.

The integer routines for the two large product operations use five unsigned 64-bit limbs with explicit carries and ten limbs for the initial products. A single multiply plus an old digit and carry fits unsigned 128 bits. The tensor conversion just described has at most $`1024`$ accumulated terms of magnitude at most $`1024`$ per retained index, well inside the signed range after scaling by $`K`$. For general Chebyshev multiplication the product of the two integer norms is checked $`<K^2 2^{62}`$. After division by $`8K`$ and eight branches the absolute sum is $`<K2^{62}`$. Thus the signed reading of the final 320-bit sum is unambiguous. Indices use three ten-bit fields with separate sign bit. The size and degree assertions bound the array indices.

### Intervals on subpanels

After dropping to order zero and charging all pruning, convert the finite polynomial to the Bernstein basis on the panel. In one variable of degree bound $`n`$ the coefficient at index $`j`$ for the term $`T_i(2t-1)`$ is
$$
       \binom n j^{-1}
          \sum_l (-1)^{i-l}\binom{2i}{2l}\binom{n-i}{j-l}.              \tag{19}
$$
Indeed take the real part of $`(\sqrt t+\mathrm i\sqrt{1-t})^{2i}`$, then multiply by $`(t+(1-t))^{n-i}`$. Use exact integer matrices with common denominators in each of the three variables. Convert the final coefficients downward to units of $`2^{-26}`$, charging one unit. Their minimum and maximum, expanded by the accumulated error, enclose the values by positivity and partition of unity. Some inputs are scaled by a power of two first, with the scale restored in the bounds.

For bisections use the Bernstein subdivision formula. The left coefficient at index $`i`$ is $`2^{-i}\sum_{j=0}^i\binom i j v_j`$, by the binomial theorem applied to the old polynomial at $`t/2`$, and the right uses the reflected rule. Keep the error and add one unit for rounding. The bisection numerators with common denominator $`2^n`$ have absolute sums below $`2^{62}`$ by the checked maximum integer times $`2^n`$. Only this step and storage of the final bounded Bernstein coefficients use signed 64-bit integer arrays. All other array transformations in the Bernstein conversion use arbitrary precision integers. The adaptive subdivision of §5 always visits both children unless the parent already passes or is excluded. It fails if any test is undecided at depth fourteen.

## 7. Inputs and limits

The following three inputs concern this same fixed four-cube and the same zero volume coefficient. The estimates here use no numerical fit as evidence.

* Note [F16](F16-TrialContinuation.md), TrialContinuation, §§1–3, gauge, pressure, energy, scaling and point mass conventions.
* Note [F19](F19-TrialTolerances.md), TrialTolerances, §1 (2)–(4) and all five rows.
* Note [F20](F20-AxisEnd.md), AxisEnd, §§1–3,5–6,8, the exact trial, coordinate and pressure formulas, and bounds on the remaining end $`0<s\le S`$.

The trial checks do not certify energy coercivity or the comparison against all rivals. In particular no uniqueness, multiplicity or exact stationarity follows here.

## 8. Running the computation

Use the single line of JSON in [F20](F20-AxisEnd.md) §8 without its terminating line feed (82008 bytes). Save as **axis48-v1.json** beside the two files below. The computation uses the little-endian Linux convention for the limb arrays, C++17 with unsigned 128-bit integers, Python 3.12 and NumPy. Keep assertions enabled. Use a fresh directory, compile **cert.cc** to **cert.so** with g++ -std=c++17 -O3 -march=native -fPIC -shared cert.cc -o cert.so and run Python on the absolute path of **cert.py**. No previously computed series, panels or intervals are inputs.

Each output row contains the zero-based panel number and number of accepted leaves (including exclusions) in §5, then the upper bounds for the local quantity in (5) defining $`K_*`$, $`U^A |Z|`$, $`W_j`$, and the panel term in (7), rounded up after multiplication by $`10^4,10^{15},10^{28},10^{14}`$, respectively. The last row gives the bounds on the weighted one-pole pressure, $`\sqrt{\sum W_j}`$, weak error and scalar error, rounded up after multiplication by $`10^{16}`$. All comparisons in the code precede any display rounding.

**cert.cc**

```cpp
// Sparse 3-var Chebyshev products. 256 fractional bits, signed 320-bit ring.
#include <cstdint>
#include <vector>
#include <cstring>
#include <cassert>
#include <algorithm>
using std::size_t;
using U=uint64_t;
using U2=__uint128_t;
struct Val {U v[5];};
struct Row {uint32_t key, order; Val m;};
static_assert(sizeof(Row)==48);
static constexpr uint32_t MASK=1023;
static_assert(sizeof(U2)==16);
static inline Val prod(const Val &a,const Val &b,int negative){
    // magnitude divided by 2^259 rounded down
    U t[10]={};
    for (int i=0;i<5;i++){
        U c=0;
        for(int j=0;j<5;j++){
            U2 z=U2(a.v[i])*b.v[j]+t[i+j]+c;
            t[i+j]=U(z);
            c=z>>64;
        }
        t[i+5]=c;
    }
    assert(!(t[9]>>2));
    Val z;
    for(int i=0;i<5;i++)z.v[i]=(t[i+4]>>3)|(t[i+5]<<61);
    if(negative){
        U c=1;
        for(int i=0;i<5;i++){U2 w=U2(~z.v[i])+c; z.v[i]=U(w); c=w>>64;}
    }
    return z;
}
static inline void add(Val &a,const Val& b){
    U c=0;
    for(int i=0;i<5;i++){U2 u=U2(a.v[i])+b.v[i]+c; a.v[i]=U(u); c=u>>64;}
}
static inline int coord(uint32_t key,int i){return (key>>(10*i))&MASK;}
static std::vector<Val> grid;
static std::vector<unsigned char> used;
static std::vector<Row> points;
static std::vector<uint32_t> indices;
extern "C" const Row* calc(int na,const void*u1,int nb,const void*u2,int limit,int l,int m,int n,size_t*out){
    std::vector<Row> va(na),vb(nb);
    std::memcpy(va.data(),u1,48*size_t(na));
    std::memcpy(vb.data(),u2,48*size_t(nb));
    auto a=va.data(),b=vb.data();
    assert(l<=1024&&m<=1024&&n<=1024);
    size_t sz=size_t(l)*m*n;
    assert(sz<=25000000);
    if(sz>grid.size()){grid.resize(sz);used.resize(sz);}
    points.clear();indices.clear();
    for(int i=0;i<na;i++){
        auto &u=a[i];
        int x=coord(u.key,2),y=coord(u.key,1),z=coord(u.key,0);
        for(int j=0;j<nb;j++){
            auto &v=b[j];
            if(int(u.order+v.order)<=limit)break;
            int x1=coord(v.key,2),y1=coord(v.key,1),z1=coord(v.key,0);
            int xa[2]={x+x1,std::abs(x-x1)},ya[2]={y+y1,std::abs(y-y1)},za[2]={z+z1,std::abs(z-z1)};
            assert(xa[0]<l && ya[0]<m && za[0]<n);
            Val h=prod(u.m,v.m,(u.key^v.key)>>31);
            for(auto xx:xa)for(auto yy:ya)for(auto zz:za){
                uint32_t index=(xx*m+yy)*n+zz;
                if(!used[index]){
                    used[index]=1;indices.push_back(index);
                    points.push_back({uint32_t((xx<<20)+(yy<<10)+zz),0,{}});
                }
                add(grid[index],h);
            }
        }
    }
    *out=points.size();
    for(size_t i=0;i<points.size();i++){
        auto k=indices[i]; points[i].m=grid[k];
        grid[k]={}; used[k]=0;
    }
    return points.data();
}

// absolute product truncated to units of 2^-256
inline Val multp(const Val&a,const Val&b){
    U t[10]={};
    for(int i=0;i<5;i++){
        U c=0;
        for(int j=0;j<5;j++){
            U2 z=U2(a.v[i])*b.v[j]+t[i+j]+c;
            t[i+j]=U(z);
            c=z>>64;
        }
        t[i+5]=c;
    }
    assert(t[9]==0);
    Val w;
    for(int i=0;i<5;i++)w.v[i]=t[i+4];
    return w;
}
inline void update(Val&a,const Val&b,bool minus){
    if(minus){
        U c=1;
        for(int i=0;i<5;i++){U2 w=U2(~b.v[i])+a.v[i]+c; a.v[i]=U(w); c=w>>64;}
    } else add(a,b);
}
inline bool ntiny(const Val&a){return a.v[0]>=256||(a.v[1]|a.v[2]|a.v[3]|a.v[4]);}
using std::vector;
static vector<Val> data;
static vector<int> positions;
static vector<uint32_t> keys;
static vector<Row> export_rows;
extern "C" const Row* lift(const void*bytes,size_t size,int nx,int ny,int nz,int nf,int n,size_t*out,U*counts){
    assert(size%48==0 && size);
    vector<Row> source(size/48);
    std::memcpy(source.data(),bytes,size);
    const Row*in=source.data();
    assert(nx<=1024&&ny<=1024&&nz<=1024&&nf<=24);
    size_t sz=size_t(nx)*ny*nz;
    assert(sz<=53000000);
    positions.assign(sz,-1); keys.clear(); data.clear();
    export_rows.clear();
    auto cur=in;
    U work=0;
    for(int m=0;m<n;m++){
        auto count=cur->key;
        auto a=++cur; cur+=count;
        if(!count)continue;
        auto b=cur; cur+=b->order;
        auto c=cur; cur+=c->order;
        auto d=cur; cur+=d->order;
        for(auto i=a;i<b;i++){
            int ix=i->key&MASK;
            for(auto j=b;j<c;j++){
                int iy=j->key&MASK;
                Val xy=multp(i->m,j->m);
                if(!ntiny(xy))continue;
                for(auto k=c;k<d;k++){
                    int iz=k->key&MASK;
                    Val xyz=multp(xy,k->m);
                    if(!ntiny(xyz))continue;
                    assert(ix<nx&&iy<ny&&iz<nz);
                    if(!ntiny(multp(xyz,d->m)))continue;
                    auto &p=positions[(ix*ny+iy)*nz+iz];
                    if(p<0){
                        p=int(keys.size()); keys.push_back((ix<<20)+(iy<<10)+iz);
                        assert(keys.size()*nf<=15000000);
                        data.resize(keys.size()*nf);
                    }
                    auto dst=&data[p*nf];
                    uint32_t sg=i->key^j->key^k->key;
                    for(auto h=d;h<cur;h++){
                        auto l=h->key&MASK;
                        assert(int(l)<nf);
                        Val v=multp(xyz,h->m);
                        update(dst[l],v,(sg^h->key)>>31);
                        work++;
                    }
                }
            }
        }
    }
    for(size_t p=0;p<keys.size();p++)for(int l=0;l<nf;l++){
        Val h=data[p*nf+l];
        if(!(h.v[1]|h.v[2]|h.v[3]|h.v[4])&&(h.v[0]>>31)==0)continue;
        if((h.v[1]&h.v[2]&h.v[3]&h.v[4])==~U(0)&&((~h.v[0])>>31)==0)continue;
        export_rows.push_back({keys[p],uint32_t(l),h});
    }
    assert(cur==in+source.size());
    *out=export_rows.size(); *counts=work;
    return export_rows.data();
}
```

**cert.py**

```python
# Note F21 · Python 3 and NumPy · byte order and assertions matter
import sys
if not __debug__ or sys.byteorder!="little":raise RuntimeError

from collections import defaultdict
from functools import lru_cache
import ctypes as ct
from pathlib import Path
import struct
from fractions import Fraction as F
from math import comb,isqrt
J=256; K=1<<J
D=2**114
LEVELS=(101,121,140,159,178)
EXTRA=-18
def keep(d):return LEVELS[d]+EXTRA
M=1023
def ceil(a,b):return -((-a)//b)
def pack(i,j,k):
    assert 0<=min(i,j,k) and max(i,j,k)<=M
    return (i<<20)+(j<<10)+k
def unpack(k):return k>>20,(k>>10)&M,k&M
def logwt(k,d):
    return (((k>>20)+((k>>10)&M)+(k&M))*d+23)//24 if d else 0
def weight(k,d):return 1<<logwt(k,d)
def external():
    lib=ct.CDLL(str(Path(__file__).with_name("cert.so")))
    f=lib.calc
    f.argtypes=[ct.c_int,ct.c_char_p,ct.c_int,ct.c_char_p,ct.c_int,
               ct.c_int,ct.c_int,ct.c_int,ct.POINTER(ct.c_size_t)]
    f.restype=ct.c_void_p
    return f
kernel=external()
def data(a,d):
    z=a.z
    hist=defaultdict(int); ws=defaultdict(int);cs=defaultdict(int)
    o=[];m=n=l=0
    for k,b in z.items():
        i,j,h=unpack(k);l=max(l,i);m=max(m,j);n=max(n,h)
        c=abs(b)
        w=logwt(k,d)
        r=c.bit_length()+w
        hist[r]+=c<<w
        ws[r]+=1<<w
        cs[r]+=1
        o.append((r, k|((b<0)<<31),c))
    back=sorted(hist,reverse=True)
    buf=b"".join(struct.pack("<II",k,r)+v.to_bytes(40,"little") for r,k,v in sorted(o,reverse=True))
    return (l,m,n),buf,hist,ws,cs,back
def table(a,d):
    if d not in a._data:a._data[d]=data(a,d)
    return a._data[d]
def mult(a,b,d,lim):
    sa,ba,ha,wa,ca,aa=table(a,d)
    sb,bb,hb,wb,cb,ab=table(b,d)
    dims=[x+y+1 for x,y in zip(sa,sb)]
    assert max(dims)<=1024
    assert a.norm*b.norm < K*K*(1<<62)
    bn=0;bw=0;cc=0;i=0;er=0;ch=0;npair=0
    gn=sum(hb.values())
    for r in reversed(aa):
        while i<len(ab) and r+ab[i]>lim:
            t=ab[i]
            bn+=hb[t];bw+=wb[t];cc+=cb[t]
            i+=1
        er+=ha[r]*(gn-bn);ch+=wa[r]*bw
        npair+=ca[r]*cc
    # er is in K^2 units. ch counts rounding for the eight branches in K units.
    outn=ct.c_size_t()
    ptr=kernel(len(a.z),ba,len(b.z),bb,lim,*dims,ct.byref(outn))
    buf=ct.string_at(ptr,48*outn.value)
    cut=1<<(max(0,lim-J))
    z={}
    for k,c in struct.iter_unpack("<I4x40s",buf):
        v=int.from_bytes(c,'little',signed=True)
        if not v:continue
        w=abs(v)<<logwt(k,d)
        if w<cut:ch+=w # one instead of eight would suffice
        else:z[k]=v
    return z,er+8*K*ch
class C:
    __slots__=("d","z","e","norm","_data")
    def __init__(self,z=None,e=0,d=4):
        assert 0<=d<=4 and e>=0
        self.d=d; self.z=z or {};self.e=e;self._data={}
        self.norm=sum(abs(v)<<logwt(k,d) for k,v in self.z.items())+e
    @classmethod
    def mon(cls,k,c=K,e=0,d=4):
        return cls({k:c} if c else {},e<<logwt(k,d),d)
    @classmethod
    def rat(cls,num,den=1,d=4):
        a,b=divmod(num*K,den)
        return cls.mon(0,a,int(bool(b)),d)
    def degree(self,d):
        assert d<=self.d
        return self if self.d==d else C(self.z,self.e,d)
    def core(self):return C(self.z,0,self.d)
    def posnorm(self):return self.norm-abs(self.z.get(0,0))
    def norm0(self):return self.e+sum(map(abs,self.z.values()))
    def __neg__(self):return C({k:-v for k,v in self.z.items()},self.e,self.d)
    def __add__(self,q):
        if type(q) is int:q=C.mon(0,K*q)
        d=min(self.d,q.d)
        if len(self.z)<len(q.z):return q+self
        z=self.z.copy()
        for k,c in q.z.items():
            n=z.get(k,0)+c
            if n:z[k]=n
            elif k in z:del z[k]
        return C(z,self.e+q.e,d)
    __radd__=__add__
    def __sub__(self,q):return self+(-q)
    def __rsub__(self,q):return q+(-self)
    def scale(self,a,b=1):
        assert type(a) is int and type(b) is int and b>0
        if not a:return C(d=self.d)
        if a==b:return self
        z={};e=self.e*abs(a)
        if b==1:return C({i:v*a for i,v in self.z.items()},e,self.d)
        for k,v in self.z.items():
            w,r=divmod(v*a,b)
            if w:z[k]=w
            if r:e+=r<<logwt(k,self.d)
        return C(z,ceil(e,b),self.d)
    def prune(self,p):
        c=1<<(J-p);e=self.e
        z={}
        for k,v in self.z.items():
            w=abs(v)<<logwt(k,self.d)
            if w<c:e+=w
            else:z[k]=v
        return C(z,e,self.d)
    def __mul__(self,q):
        if type(q) is int:return self.scale(q)
        d=min(self.d,q.d)
        return self.mul(q,keep(d))
    __rmul__=__mul__
    def mul(self,q,p):
        d=min(self.d,q.d)
        if not self.z or not q.z:
            return C({},ceil(self.norm*q.norm,K),d)
        if len(self.z)>len(q.z):return q.mul(self,p)
        if len(self.z)==1 and 0 in self.z:
            rr=q.degree(d).scale(self.z[0],K)
            return C(rr.z,rr.e+ceil(self.e*q.norm,K),d).prune(p)
        z,e=mult(self,q,d,2*J-p)
        e+=self.e*q.norm+q.e*(self.norm-self.e)
        return C(z,ceil(e,K),d)
    def __pow__(self,n):
        assert type(n) is int and n>=0
        if n==0:return C.mon(0,d=self.d)
        if n==1:return self
        h=self**(n//2)
        return (h*h)*self if n%2 else h*h
    def diff(self,i):
        assert 0<=i<=2 and self.d>=1
        z=defaultdict(int)
        delta=(1<<((2-i)*10))
        for k,v in self.z.items():
            n=(k//delta)&M
            u=k-n*delta
            if n%2:z[u]+=n*v
            for j in range(1+n%2,n,2):z[u+j*delta]+=2*n*v
        return C({k:v for k,v in z.items() if v},2600*self.e,self.d-1)

import json,hashlib
file=Path(__file__).parent/'axis48-v1.json'
src=file.read_bytes()
assert hashlib.sha256(src).hexdigest()=="48009c1dd17d339ca42117da556a4d081bec8cfde97932be58b5e1ee60917a44"
raw=json.loads(src)
N=1024
gap=3190
Q=1<<gap
L=14
rows=raw["poles"]
basis=raw["angular"]
assert max(m for m,h,p,r,w,a in rows)<=17*D and max(r for m,h,p,r,w,a in rows)<=11
rho=F(9,8)
assert rho**24>=16
assert all(0<=m<=17*D and 0<=h<L and p in (3,10) and 0<=r<=11 and w>0 for m,h,p,r,w,a in rows)
assert len(rows)<=1024 and len(basis)==L
assert max(abs(a) for m,h,p,r,w,a in rows) <= D<<60
assert max(abs(a) for row in basis for a in row[2:]) <= D<<60
assert {(i,j) for i,j,*_ in basis}=={(i,j) for i in range(6) for j in range(4) if 2*i+3*j<=10}
def boundfrac(f,d=Q):return ceil(f.numerator*d,f.denominator)
def lowfrac(f,d=Q):return (f.numerator*d)//f.denominator
def start():
    return [[0]*(N+1) for i in range(L)]
def addrec(row,i,x,m,r,c):
    # (1-z)^(m/D) (1-c*z)^(-r) x z^i
    b,e=c.numerator,c.denominator
    assert 0<=b<=e
    u0=(e+b)*D;v0=b*r*D-e*m;w0=b*(m+(1-r)*D)
    v=b*D;u=e*D
    xp=0
    for n in range(N+1-i):
        row[i+n]+=x
        xp,x=x,((n*u0+v0)*x+(w0-n*v)*xp)//((n+1)*u)
def combine(arr):
    out=start()
    for i,(_,_,*row) in enumerate(basis):
        for j,c in enumerate(row):
            a=out[j]
            out[j]=[x+y*c for x,y in zip(a,arr[i])]
    return [[v//D for v in a] for a in out]
def invden(arr):
    for i,(k,l,*_) in enumerate(basis):
        a=arr[i]
        for j in range(2*k+3*l):
            for n in range(1,N+1):a[n]+=a[n-1]
    return arr
MAX0=sum(abs(a) for m,h,p,r,w,a in rows)*max(abs(v) for row in basis for v in row[2:])
assert MAX0<=(D**2)<<86
def tailrule(rate,p=260):
    assert 0<rate<=F(27,40)
    # 2^86 C(n+37,37) rate^n, first n=N+1
    r=rate*F(N+39,N+2)
    assert r<1
    assert (1<<(p+87))*comb(N+38,37)*rate**(N+1)<1-r
def off():
    arr=start()
    for m,h,p,r,w,a in rows:
        x=Q*a*w**r//(D*(D+w)**r)
        addrec(arr[h],p,x,m,r,F(D,D+w))
    return invden(combine(arr))
def floorroot(x):return isqrt(x*Q)
def ceilroot(x):return isqrt(x*Q)+1
class Rad:
    def __init__(self,r):
        assert 0<r<1
        self.r=r;self.a=lowfrac(r);self.b=boundfrac(r)
        self.rad=[]
        l,h=self.a,self.b
        for i in range(113,-1,-1):
            l=floorroot(l);h=ceilroot(h)
            self.rad.append((i,l,h))
    @lru_cache(None)
    def pow(self,m):
        n=m//D
        u=lowfrac(self.r**n);v=boundfrac(self.r**n)
        for i,l,h in self.rad:
            if (m>>i)&1:u=u*l//Q;v=ceil(v*h,Q)
        assert v-u<=1<<64
        return u
def center(s):
    obj=Rad(s)
    arr=[start(),start()]
    for m,h,p,r,w,a in rows:
        assert p==3 or p==10
        b=w*s.denominator
        c=D*s.numerator
        x=obj.pow(m)*a*b**r//(D*(b+c)**r)
        addrec(arr[p==10][h],0,x,m,r,F(c,b+c))
    return [combine(a) for a in arr]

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

from math import lcm
def read_poly():return polynomial(raw)
@lru_cache(None)
def affine(cc,dd):
    b=lcm(cc.denominator,dd.denominator)
    return int(cc*b),int(dd*b),b
@lru_cache(None)
def cheblist(c,d,n):
    # powers of c+d*cos, integer coefficients in row m denominator den**m
    a,b,p=affine(c,d);den=p*2
    table=[[1]]
    for m in range(1,n+1):
        u=table[-1];v=[0]*(m+1)
        for k,r in enumerate(u):
            v[k]+=2*a*r;v[k+1]+=b*r;v[abs(k-1)]+=b*r
        table.append(v)
    return den,table
def low(v,den,d=4):
    z={};e=0
    for k,t in v.items():
        w,r=divmod(t*K,den)
        if w:z[k]=w
        if r:e+=1<<logwt(k,d)
    return C(z,e,d)
def bern(n,a,tt):
    # sum a[i] x^i(1-x)^(n-i) to Cheb
    z=[0]*(n+1);h,t=tt
    for i,x in enumerate(a):
        if not x:continue
        for j in range(n-i+1):
            z[j+i]+=comb(n-i,j)*(-x if j%2 else x)
    out=[0]*(n+1)
    for i,r in enumerate(z):
        if not r:continue
        y=r*h**(n-i)
        for j,x in enumerate(t[i]):out[j]+=y*x
    return out
@lru_cache(5)
def angpoly(u_c,u_d,v_c,v_d):
    poly=read_poly();n=max(map(sum,poly.keys()))
    t1=cheblist(u_c,u_d,n)
    t2=cheblist(v_c,v_d,n)
    out=[]
    for m in range(n+1):
        tmp=[]
        for i in range(m+1):
            a=[poly.get((i,j,m-i-j),0) for j in range(m-i+1)]
            y=bern(m-i,a,t2)
            tmp.append([v*t2[0]**i for v in y]+[0]*i)
        z={}
        for j in range(m+1):
            y=bern(m,[v[j] for v in tmp],t1)
            for i,r in enumerate(y):
                if r:z[pack(0,i,j)]=r
        out.append(z)
    return n,t1[0]*t2[0],out
def base(par):
    n,w,data=angpoly(*par[2:])
    y,t=cheblist(*par[:2],n)
    den=(w*y)**n*D
    z=defaultdict(int)
    for m,tab in enumerate(data):
        row=[v*((w*y)**(n-m)) for v in t[m]]
        for k,x in tab.items():
            for j,r in enumerate(row):
                z[k+(j<<20)]+=r*x
    return low(z,den).prune(keep(4))
def line(c,d,dim):
    return C.rat(c.numerator,c.denominator)+C.mon(1<<(20-10*dim)).scale(d.numerator,d.denominator)
def axes(par):
    return [line(par[2*i],par[2*i+1],i) for i in range(3)]
def coords(l,r,a=F(0),b=F(1,3),e=F(0),f=F(1,2)):
    return tuple(F(z,2) for pair in ((l+r,r-l),(a+b,b-a),(e+f,f-e)) for z in pair)

def liftlib():
    lib=ct.CDLL(str(Path(__file__).with_name("cert.so")))
    f=lib.lift;f.restype=ct.c_void_p
    f.argtypes=[ct.c_char_p,ct.c_size_t]+[ct.c_int]*5+[ct.POINTER(ct.c_size_t),ct.POINTER(ct.c_uint64)]
    return f
fn=liftlib()
def rec(k,x,n):
    assert 0<=k<1024 and abs(x)<1<<319
    return struct.pack('<II',k|((x<0)<<31),n)+abs(x).to_bytes(40,'little')
def rrows(row):
    z=[(i,x) for i,x in enumerate(row) if abs(x)>=256]
    if not z:return (0,b"",0)
    z.sort(key=lambda t:abs(t[1]),reverse=True)
    return (len(z),b"".join(rec(i,x,len(z)) for i,x in z),max(t[0] for t in z)+1)
def powerlines(c,d):
    a,b,p=affine(c,d);assert a>=0 and a+abs(b)>0
    q=2*(8*a+9*abs(b))
    h=1
    v=[1]
    pw=[K]
    while True:
        t=[(x*pk)//(h<<(3*i)) for i,(pk,x) in enumerate(zip(pw,v))]
        yield rrows(t)
        if b:
            w=[0]*(len(v)+1)
            for i,x in enumerate(v):
                w[i]+=16*a*x;w[i+1]+=8*b*x;w[abs(i-1)]+=8*b*x
            pw.append(pw[-1]*9);v=w;h*=q
        else:assert v==[1]
def rank(arr,ax,pr=True):
    # input rational generating rows approximated to 2^-400 absolute at n<=N
    hi=F(1)
    for c,d in ax:hi*=c+rho*abs(d)
    tailrule(hi,220)
    s=Q
    w=[powerlines(c,d) for c,d in ax]
    raw=[];sz=[0]*3
    for m in range(N+1):
        cs=[(v[m]*s)>>(2*gap-J) for v in arr]
        assert max(map(abs,cs))<=K*1024
        g=rrows(cs)
        s=s*hi.numerator//hi.denominator
        if not g[0]:
            raw.append(None)
            continue
        raw.append(g)
    while raw and not raw[-1]:raw.pop()
    assert len(raw)<=1024
    buf=[]
    work=0
    for m,g in enumerate(raw):
        a,b,c=(next(v) for v in w)
        if not g or min(a[0],b[0],c[0])==0:
            buf.append(rec(0,0,0));continue
        for i,v in enumerate([a,b,c]):sz[i]=max(sz[i],v[2])
        buf.append(rec(a[0],0,0)+a[1]+b[1]+c[1]+g[1])
        work+=a[0]*b[0]*c[0]*g[0]
    n=ct.c_size_t();cnt=ct.c_uint64()
    block=b''.join(buf)
    q=fn(block,len(block),*sz,len(arr),len(raw),ct.byref(n),ct.byref(cnt))
    o=ct.string_at(q,48*n.value)
    out=[{} for s in arr];er=[0 for s in arr]
    pw=[9**i for i in range(sum(sz)+1)]
    for k,i,v in struct.iter_unpack('<II40s',o):
        h=sum(unpack(k))
        p=(int.from_bytes(v,'little',signed=True)<<(3*h))//pw[h]
        er[i]+=weight(k,4)
        if p:out[i][k]=p
    # aggregate rounding and truncation in order-4 norm. K times 2^-180.
    return [C(v,(K>>180)+e).prune(keep(4)) for v,e in zip(out,er)]
def xy(c,d):return (1-c,-d)
def offax(par,i):
    a=par[:2];b=par[2:4];c=par[4:6]
    return (a,b,(F(1),F(0))) if i==0 else (a,xy(*b),c if i==1 else xy(*c))
def centerax(par):return ((F(0),-par[1]/par[0]),(F(1),F(0)),(F(1),F(0)))

C0=C.mon(0)
I=range(3)
nmax=0
def monomial(m):
    row=[0]*(N+1)
    addrec(row,0,Q,m,0,F(0))
    return row
def linpow(m):
    v=Q*m//D;row=[]
    for n in range(N+1):
        row.append(v); v=(v*((n+1)*D-m))//((n+2)*D)
    return row
def other():
    # L, eta, b*L, beta, inverse(1-y)
    l=linpow(9*D//4)
    h=linpow(-5*D//4)
    eta=[(4*((Q if i==0 else 0)-u))//9 for i,u in enumerate(h)]
    b=monomial(5*D//4)
    out=[];v=0
    for i,w in enumerate(b):
        out.append((9*w+10*v)//4);v+=l[i]
    return [l,eta,out,monomial(9*D//4),[Q]*(N+1)]
def amp(par,S):
    a=9*D//4
    u=Rad(par[0]).pow(a)
    arr=[u*v//Q for v in monomial(a)]
    return rank([arr],centerax(par),False)[0]
def angular(triple,coeff):
    a,b,c=triple
    B=3*(a*b+b*c+a*c);T=27*a*b*c
    d={(u,v):f for (u,v,*x),f in zip(basis,coeff)}
    h=None
    for l in range(3,-1,-1):
        e=None
        for k in range((10-3*l)//2,-1,-1):
            e=d[k,l] if e is None else d[k,l]+e*B
        h=e if h is None else e+T*h
    return h
@lru_cache(None)
def offall():
    return off()+other()
def geom(par,pr=True):
    s,u,v=axes(par)
    z=[u,(1-u)*v,(1-u)*(1-v)]
    y=[s*b for b in z];Y=[1-s,*y]
    p=base(par)
    P=amp(par,s)
    central=center(par[0])
    for h,row in zip([3,10],central):
        p=p+(Y[0]**h)*angular(z,rank(row,centerax(par),False))
    oth=[]
    for i in I:
        tab=rank(offall(),offax(par,i),pr)
        p=p+angular([Y[j] for j in range(4) if j!=(i+1)],tab[:L])
        oth.append(tab[L:])
        del tab
    l,eta,bL,beta,iy=zip(*oth)
    n=isqrt(isqrt(3*(K**4)))
    fac=C.mon(0,9*n,9)
    for f in beta:
        fac=fac*f
    V=fac*p
    return (s,u,v,z,y,l,eta,bL,iy,P,V)

def inv2(x,pr=False):
    # Newton squares roughly number of good bits at each step
    d=x.d;m=x.z.get(0,0);H=x.norm0()
    assert m>x.e
    y=C.rat(K,m,d) if H*3<5*m else C.rat(3*K,2*H,d)
    cap=keep(d);b=x.core()
    best=None
    for j in range(24):
        p=min(cap,30 if j==0 else max(30,good+36))
        defect=1-b.mul(y,p)
        good=J-defect.norm.bit_length()
        if p==cap:
            t=defect.norm+ceil(x.e*y.norm,K)
            if t<K//2 and (best is None or t<best[0]):best=(t,y)
            if best and (t>=best[0]*2 or good>=cap-37 or j>=12):
                t,y=best
                return C(y.z,ceil(y.norm*t,K-t),d)
        # use high enough accuracy in both products to make the new defect quadratic
        pp=min(cap,max(35,good*2+32))
        if pp>p+3:
            defect=1-b.mul(y,pp)
        y=(y+y.mul(defect.core(),pp)).core().prune(pp).core()
        assert y.norm<K<<30
    if best:
        t,y=best;return C(y.z,ceil(y.norm*t,K-t),d)
    raise AssertionError('reciprocal failure')
def divfrac(v,t):
    return v.scale(t.denominator,t.numerator)
def deltafunc(par,s,u,v):
    ss=divfrac(s,par[1]);uu=divfrac(u,par[3]); vv=divfrac(v,par[5])
    iu=inv2(1-u)
    def all3(a):
        aa,bb,cc=[a.diff(i) for i in I]
        bg=ss*aa-uu*bb
        b1=bg+divfrac(bb,par[3])
        t=iu*cc
        b3=bg-vv*t
        b2=b3+divfrac(t,par[5])
        return (b1,b2,b3)
    return all3
def minor(M,i,j):
    k=(i+1)%3;l=(i+2)%3
    r=(j+1)%3;o=(j+2)%3
    return M[k][r]*M[l][o]-M[k][o]*M[l][r]
def dyn(par,inputs,pr=True):
    s,u,v,z,y,l,eta,bL,iy,P,V=inputs
    delta=deltafunc(par,s,u,v)
    gi=[h+V.degree(3).scale(9,4) for h in delta(V)]
    gij=[[d+h.degree(2).scale(5,4) for d in delta(h)] for h in gi]
    deg=lambda x,d:x.degree(d).prune(keep(d))
    P=deg(P,2)
    g=1+P*deg(V,2)
    zeta=[z[i]*deg(eta[i],2) for i in I]
    bar=1-P+(P*sum(zeta,C())).scale(9,4)
    invbar=inv2(bar)
    invD2=inv2(1-P)
    G=(g-2*P*sum((zeta[i]*deg(gi[i],2) for i in I),C()))*invbar
    c2=(P*invD2).scale(81,64)+C.rat(45,32)
    def pull(x,h,xi):
        a=xi.scale(9,8)
        b=c2.degree(xi.d)*xi
        o=[]
        for i in I:
            e=2*bL[i]*(x[i].degree(xi.d)+a)
            row=[]
            for j in I:
                v0=4*(l[i]*z[j])*(h[i][j]+b)
                row.append(e+v0 if i==j else v0)
            o.append(row)
        return o
    M=pull(gi,gij,G)
    co=[[minor(M,i,j) for j in I] for i in I]
    det=sum((M[0][j]*co[0][j] for j in I),C())
    idet=inv2(deg(det,1),pr=pr)
    e0=C.rat(-3,1,1)+(P.degree(1)*invD2.degree(1)).scale(9,5)
    invg=inv2(deg(g,1))
    db=delta(bar);dd=delta(det)
    w=[e0-3*(P.degree(1)*deg(gi[i],1))*invg-(dd[i]*idet).scale(4,5)+(db[i]*invbar.degree(1)).scale(8,5)-2*(s*iy[i]).degree(1) for i in I]
    ww=[[v0-w[i].degree(0)+deg(w[i],0)*deg(w[j],0) for j,v0 in enumerate(delta(w[i]))] for i in I]
    mult=deg(P*invbar,0)*(1-2*sum((deg(zeta[i],0)*deg(w[i],0) for i in I),C()))
    nn=pull(w,ww,mult)
    tr=sum((deg(co[i][j],0)*nn[i][j] for i in I for j in I),C())
    Z=3*P.degree(0)-(g.degree(0)*tr*idet.degree(0)).scale(1,5)
    return Z,g,gi,gij,M,det,invbar

PAR=[coords(F(1,1<<(24-2*i)),F(1,1<<(22-2*i))) for i in range(10)]
PAR +=[coords(F(1,16),F(1,4)),coords(F(1,4),F(1,2))]
PAR +=[coords(F(i,16),F(i+1,16) if i<11 else F(49,64),F(0),F(1,3),max(F(0),F((i-8)*4-1,32)),F(1,2)) for i in range(8,12)]

import numpy as np
from itertools import product
from math import gcd
from functools import reduce
# Integer tensor Bernstein arrays with common scalar error
unit=1<<26
@lru_cache(None)
def convert(n):
    v=np.zeros((n+1,n+1),dtype=object)
    d=lcm(*(comb(n,j) for j in range(n+1)))
    for i in range(n+1):
        for j in range(n+1):
            v[j,i]=(d//comb(n,j))*sum((-1)**(i-l)*comb(2*i,2*l)*comb(n-i,j-l) for l in range(max(j-n+i,0),min(j,i)+1))
    return v,d
def toBern(v,p=22):
    a=v.degree(0).prune(p)
    shape=[1+max((unpack(k)[j] for k in a.z),default=0) for j in range(3)]
    y=np.zeros(shape,dtype=object)
    den=K
    for k,u in a.z.items():y[unpack(k)]=u
    for i,n in enumerate(shape):
        mat,mden=convert(n-1)
        den*=mden
        y=np.swapaxes(y,i,-1)
        y=np.swapaxes(y@mat.T,i,-1)
    peak=max(abs(y.min()),abs(y.max()))*unit//den
    assert peak<1<<45
    z=((y*unit)//den).astype(np.int64)
    e=ceil(a.e*unit,K)+1
    return z,e
@lru_cache(None)
def midpoint(n):
    assert 0<=n<=62
    T=np.zeros((n+1,n+1),dtype=np.int64)
    for i in range(n+1):
        for j in range(i+1):
            T[i,j]=comb(i,j)<<(n-i)
    return T
def halve(be,axis):
    a,e=be
    u=np.swapaxes(a,axis,-1)
    n=u.shape[-1]-1
    if n==0:return be,be
    assert max(abs(int(a.min())),abs(int(a.max())))<<n < 1<<62
    L=midpoint(n)
    return (np.swapaxes((u@L.T)>>n,axis,-1),e+1),(np.swapaxes((u@L[::-1,::-1].T)>>n,axis,-1),e+1)
def rng(be):
    a,e=be
    return F(int(a.min())-e,unit),F(int(a.max())+e,unit)
def child(cx,axis,side):
    a=list(cx)
    a[2*axis+1]/=2
    a[2*axis]+=side*a[2*axis+1]
    return tuple(a)
def halves(fields,j):return list(zip(*(halve(v,j) for v in fields)))
def split(fields,cx,parts):
    if not parts:yield cx,list(map(rng,fields));return
    for side,u in zip((-1,1),halves(fields,parts[0])):
        yield from split(u,child(cx,parts[0],side),parts[1:])
def ceilroot_frac(a,k=2,b=10**9):
    # monotone nonnegative algebraic power enclosed using integers
    assert a>=0
    z=ceil(a.numerator*(b**k),a.denominator)
    if not z:return F(0)
    if k==2:t=isqrt(z)
    else:
        t=1<<ceil(z.bit_length(),k)
        while True:
            g=((k-1)*t+z//(t**(k-1)))//k
            if g>=t:break
            t=g
    assert t**k<=z<(t+1)**k
    return F(t+int(t**k!=z),b)
def floorroot_frac(a,k=2,b=10**9):
    return max(F(0),ceilroot_frac(a,k,b)-F(1,b))
def high(a,u=unit):return F(ceil(a.numerator*u,a.denominator),u)
def lowb(a,u=unit):return F((a.numerator*u)//a.denominator,u)
LAMBDA=F(9,4)
def keep0(q,p=40):return q.degree(0).prune(p)
def data_for_area(inp,out):
    s,u,v,z,y,l,eta,bL,iy,P,V=inp
    Z,g,gi,gij,M,det,invbar=out
    eta=[keep0(t) for t in eta]
    sf=keep0(P)
    LL=sum((z[i]*keep0(l[i]) for i in I),C())
    A=1-sf+(sf*sum((z[i]*eta[i] for i in I),C())).scale(9,4)
    B=sum((z[i]*(C.rat(4,9)*(1-y[i])+eta[i]*y[i])*sum((keep0(M[i][j])*eta[j] for j in I),C()) for i in I),C())
    return LL,sf,keep0(g),A,B,keep0(det)
def limits(cx,q):
    (lm,lp),(pm,pp),(gm,gp),(am,ap),(bm,bp),(dm,dp)=q
    assert 1>pp and min(lm,gm,am,bm,dm)>0
    # r=max product (1-y_i)
    r=high((1-(cx[0]-cx[1])/3)**3)
    k40=(1-pm)**91*LAMBDA**24*r**10*gp**60*bp**40/(lm**75*am**72*dm**4)
    w20=lp**75*dp**8*ap**4*LAMBDA**12/((1-pp)**17*gm**160)
    return k40,w20
def area_bounds(inp,out,par,parts=(0,0,0,0,1,1,2,2),pr=False):
    a=data_for_area(inp,out)
    fields=[toBern(v,23) for v in a]
    M=F(0);W=F(0);dmin=F(10**6);vmax=F(0)
    for cx,q in split(fields,par,parts):
        t,w=limits(cx,q)
        dmin=min(dmin,q[-1][0])
        M=max(M,t);W=max(W,w)
        vmax=max(vmax,q[2][1])
    return ceilroot_frac(M,40,10000),high(ceilroot_frac(W,20,10**5)*F(68,100)**3,1000),dmin,vmax
def integrated(Z,a,b):
    # uniform U,V masses, s over full slab
    z=Z.degree(0).prune(79)
    sq=z.mul(z,149)
    def moment(j):
        if j%2:return F(0)
        return F(1,1-j*j)
    def s(j):
        return a*moment(j)+b*(moment(j+1)+moment(abs(j-1)))/2
    m=max((max(unpack(i)) for i in sq.z),default=0)
    dy=lcm(*(4*i*i-1 for i in range(m+1)))
    ds=lcm(*(s(i).denominator for i in range(m+1)))
    Ls=[int(ds*s(i)) for i in range(m+1)]
    Ly=[dy//(1-4*i*i) for i in range(m+1)]
    t=sum(c*Ls[j]*Ly[k]*Ly[l] for idx,c in sq.z.items() for j,k,l in [unpack(idx)])
    val=F(t,ds*dy**2*K)+a*F(sq.e,K)
    assert val>=0
    return val,F(sq.e,K),len(sq.z)
def per(n,inp,out,pr=False):
    par=PAR[n]
    m,w,d,v=area_bounds(inp,out,par,pr=pr)
    Z=out[0]
    val,er,l=integrated(Z,*par[:2])
    s0,s1=par[0]-par[1],par[0]+par[1]
    # W <= 48 w * smax^.25 * delta_s *4sqrt(du dv/(1-vmax)) * val
    ang=ceilroot_frac(4*par[3]*par[5]/(1-par[4]-par[5]))
    W=48*w*ceilroot_frac(s1,4)*(s1-s0)*4*ang*val
    z=F(Z.norm0(),K)
    rmax=F(3,2)/floorroot_frac(1-ceilroot_frac(s1**9,4))
    zmax=ceilroot_frac(rmax**9)*z
    assert zmax<F(2,10**11)
    return m,W,zmax

def restrict(x,b=60):return x.degree(0).prune(b)
def powone(x,a,b):
    # q<=3/4 and r<=3/4 after preamble. return 4 times first term.
    assert 4*x.norm<=3*K
    h=t=C.rat(1,1,0)
    for j in range(250):
        u=(t*x).scale(a-j*b,b*(j+1))
        if u.norm<(K>>49) and 4*abs(a-j*b)*x.norm <= 3*b*(j+1)*K:
            return C(h.z,h.e+4*u.norm,0)
        t=u;h=h+t
    raise AssertionError
def normpole():
    N0=3*sum(v*((j==0)+(i==0)*(-1)**n) for i,j,n,v in raw['jac'])
    fac=C.mon(0,9*isqrt(isqrt(3*(K**4))),9,0)
    ab=(C.rat(1,2,0)+fac.scale(N0,D)).scale(9,2)
    assert 2*K<ab.z[0]<3*K
    return inv2(ab).scale(4,9)
def metric(inp,out,ret=False):
    s,u,v,z,y,l,eta,bL,iy,P,V=inp
    Z,g,gi,gij,M,det,invbar=out
    # scale all J derivatives to order zero low precision
    g,invbar,P=map(restrict,[g,invbar,P])
    gi=list(map(restrict,gi))
    gij=[list(map(restrict,r)) for r in gij]
    l,eta,bL,iy=[list(map(restrict,x)) for x in (l,eta,bL,iy)]
    Y=[f.scale(4,9) for f in l]
    ybar=sum((z[i]*Y[i] for i in I),C())
    h=[(1-y[i]*l[i])*iy[i] for i in I]
    G=(g-2*P*sum((z[i]*eta[i]*gi[i] for i in I),C()))*invbar
    id2=powone(-P,-1,1)
    tau=(P*id2).scale(9,4)
    d2=(P*id2).scale(81,64)+C.rat(45,32)
    c=normpole()
    shift=G*d2
    t=powone(-P,-7,4)*powone(ybar-1,1,4)
    top=t*ybar
    base=(top*tau).scale(7,2)
    d=[];Q=[]
    for i in I:
        d.append(2*bL[i]*(gi[i]+G.scale(9,8))*c-top*(h[i]**2))
        Q.append([])
        for j in I:
            v0=(t*h[i]*h[j]).scale(5,2)+base*(h[i]+h[j]+tau*ybar)
            Q[-1].append(4*l[i]*(gij[i][j]+shift)*c-Y[i]*v0)
    if ret:
        return (d,Q),([top*(h[i]**2) for i in I],
                [[Y[i]*((t*h[i]*h[j]).scale(5,2)+base*(h[i]+h[j]+tau*ybar)) for j in I] for i in I])
    return d,Q
def sqbound(p):
    # p positive rational. p^{3/4} lower bound
    return floorroot_frac(p**3,4,10**18)

def minors(n,inp,out,q=24,parts=(0,0,1,1,2,2)):
    par=PAR[n]
    s,u,v,z,*_=inp
    (d,m),(d0,m0)=metric(inp,out,True)
    y=sqbound(par[0]*F(149,100)**2)*F(3,4)
    h=par[1]/par[0]
    t=powone(C.mon(1<<20,d=0).scale(h.numerator,h.denominator),-3,4)
    scale=t.scale(y.denominator,y.numerator)
    def cut(f):return f.degree(0).prune(44)
    def both(side):
        a=[]
        for i in I:
            row=[]
            for j in I:
                v=cut(m0[i][j])+side*cut(scale*m[i][j])
                diag=(cut(d0[i])+side*cut(scale*d[i])) if i==j else 0
                row.append(cut(diag+v*z[j]))
            a.append(row)
        f=[a[0][0],minor(a,2,2),sum((a[0][j]*minor(a,0,j) for j in I),C())]
        lows=[]
        for y in f:
            b=toBern(y,q)
            lows.append(min(r[0][0] for _,r in split([b],par,parts)))
        return min(lows)
    return min(both(1),both(-1))

def endterm(out,par):
    z=F(out[0].norm0(),K)
    s0,s1=par[0]-par[1],par[0]+par[1]
    # full angular dg weighted by Z. R_0=2/25.
    coef=F(2,25)*F(18,5)*F(151,100)**5*F(103,100)**2*4*F(22,7)
    t=coef*z*z*(1/floorroot_frac(s0,2,10**18)-1/ceilroot_frac(s1,2,10**18))
    return t

from itertools import combinations_with_replacement as cwr
from math import factorial

def parity(o):
    return tuple(o.count(i)%2 for i in I)
def lowmode():
    global EXTRA, LEVELS
    EXTRA=0
    LEVELS=(55,75,94,105,114)
def recjet(par,inp,out,pr=True):
    lowmode()
    s,u,v,z,y,l,eta,bL,iy,P,V=inp
    Z,g,gi,gij,M,det,invbar=out
    def r(a,k=2):return a.degree(k).prune(keep(k))
    g,P,ib=map(r,[g,P,invbar])
    gg=list(map(r,gi))
    l=list(map(r,l))
    eta=list(map(r,eta))
    bL=list(map(r,bL))
    iy=list(map(r,iy))
    iL=[inv2(a) for a in l]
    ze=[z[i]*eta[i] for i in I]
    G=(g-2*P*sum((ze[i]*gg[i] for i in I),C()))*ib
    T1=[2*(x+G.scale(9,8)) for x in gg]
    id2=inv2(1-P)
    tau=(P*id2).scale(9,4)
    shp=G*((P*id2).scale(81,64)+C.rat(45,32))
    alpha=(P*ib).scale(9,4)
    Q=[[4*(r(gij[i][j])+shp) for j in I] for i in I]
    d=[bL[i]*iL[i]*T1[i] for i in I]
    m=[d[i]*eta[i]+sum((Q[i][j]*ze[j] for j in I),C()) for i in I]
    value=(alpha**2)*sum((m[i]*ze[i] for i in I),C())
    h=[alpha*mi for mi in m]
    B={}
    for i,j in cwr(I,2):
        sc=Q[i][j]-h[i]-h[j]+value
        B[i,j]=(d[i]+z[i]*sc if i==j else sc)
    delta=deltafunc(par,s,u,v)
    sc=[delta(l[i])[i]*iL[i]+(s*iy[i]).scale(5,2) for i in I]
    def up(T,order):
        n=3-order
        ans={}
        for idx,f in T.items():
            eps=parity(idx)
            g=delta(f)
            u=r(f,n)
            adj=C.rat(9-2*order-2*sum(eps),2,n)-(order-1)*r(tau,n)
            h=[2*g[i]+(adj+idx.count(i)*r(sc[i],n))*u for i in I]
            t=r(alpha,n)*sum((r(eta[l],n)*(eps[l]*u+z[l]*h[l]) for l in I),C())
            for i in range(idx[-1],3):
                ans[(*idx,i)]=eps[i]*u+(z[i] if eps[i] else 1)*(h[i]-t)
        return ans
    T=up(B,2)
    R=up(T,3)
    return T1,B,T,R
def briefgeo(inp,jets):
    s,u,v,z,y,l,eta,bL,iy,P,V=inp
    T1,B,T,R=jets
    f=lambda h:h.degree(0).prune(49)
    # D_i^{-2}, radial U^2 D0^2; g pressure factor.
    Ltot=sum((z[i]*f(l[i]) for i in I),C())
    H=[f(eta[i])*(C.rat(4,9)*(1-y[i])+f(eta[i])*y[i]) for i in I]
    d=sum((z[i]*H[i]*f(T1[i])**2 for i in I),C())
    a=sum((H[i]*f(B[i,i]) for i in I),C())
    b=sum((H[i]*H[j]*(f(B[i,i])*f(B[j,j])-z[i]*z[j]*f(B[i,j])**2) for i,j in ((0,1),(0,2),(1,2))),C())
    return Ltot,d,a,b
def contract(inp,jets,pr=True):
    lowmode()
    s,u,v,z,y,l,eta,bL,iy,P,V=inp
    T1,B,T,R=jets
    r=lambda h:h.degree(0).prune(keep(0))
    def add(a,b):return tuple(sorted(a+b))
    def pair(a,A,b,B):
        v=A*B
        for i in I:
            if a.count(i)%2 and b.count(i)%2:v=v*z[i]
        return v
    def times(a,b):
        x=tuple(sorted(a))
        y=tuple(sorted(b))
        return pair(x,mat[x],y,mat[y])
    mat={k:r(f).scale(4,9) for k,f in B.items()}
    co={}
    for i,j in cwr(I,2):
        a,b=(i+1)%3,(i+2)%3
        c,d=(j+1)%3,(j+2)%3
        co[i,j]=times((a,c),(b,d))-times((a,d),(b,c))
    det=sum((pair((0,j),mat[0,j],(0,j),co[0,j]) for j in I),C())
    ans=[det]
    for j,Tj in zip([3,4],[T,R]):
        v={((),k):r(h).scale(4,9) for k,h in Tj.items()}
        for p in range(j):
            w={}
            for a in cwr(I,p+1):
                for b in cwr(I,j-p-1):
                    t=a[-1]
                    w[a,b]=sum((pair((i,t),co[tuple(sorted((i,t)))],a[:-1]+b+(i,),v[a[:-1],add((i,),b)]) for i in I),C())
            v=w
        temp=C()
        for k,f in Tj.items():
            k_mult=factorial(j)
            for i in I:k_mult//=factorial(k.count(i))
            temp=temp+k_mult*pair(k,r(f).scale(4,9),k,v[k,()])
        h=temp.scale(4**(j-2),9**(j-2))
        ans.append(h)
    return ans

from collections import Counter
TBL=[
 ('0','.15','.008','.3','7','50','.8','.00003','.9'),
 ('.15','.55','.006','.3','7.5','60','1','.02','1.1'),
 ('.55','1','.003','.21','9','83','1.5','.15','1.3'),
 ('1','1.34','.001','.08','15','222','2.4','.32','1.3'),
 ('1.34','1.75','.0005','.029','32','1040','2.1','.45','1.3')]
TBL=[tuple(map(F,row)) for row in TBL]
def fourth(y,p):
    c=y.z[0]
    h=y.scale(K,c)-1
    assert 4*h.norm<=3*K
    q=F(c,K)**p
    a=ceilroot_frac(q,4,K)
    b=a*K;assert b.denominator==1
    return C.mon(0,b.numerator,2,0)*powone(h,p,4)
def props(inp,out,jets,planes,pr=True):
    s,u,v,z,y,l,eta,bL,iy,P,V=inp
    T1,B,T,R=jets
    det,A3,A4=planes
    LL,g2,A,B0=briefgeo(inp,jets)
    r=lambda h:h.degree(0).prune(49)
    H=[r(eta[i])*(C.rat(4,9)*(1-y[i])+r(eta[i])*y[i]) for i in I]
    e3=det*H[0]*H[1]*H[2]
    e3=e3.scale(729,64)
    g=r(out[1]);p=r(P)
    u=1-p
    lam=fourth(LL,5)*fourth(u,-7)
    ords=lam**2
    cube=ords*lam
    scales=[B0*lam,A*ords,lam*A]
    def power(h,j,F):
        c=h**j
        return F.scale(c.numerator,c.denominator)
    out0={'L':LL,'g²':g2,'p':p,'g':g,'lam':lam,'e3':e3,'det':det,'A3':A3,'A4':A4}
    for lo,hi,ell,h,c,d,gg,w,V in TBL:
        out0[(h,0)]=A-3*power(h,1,lam)
        out0[(h,1)]=B0-2*power(h,1,scales[2])+3*power(h,2,ords)
        out0[(h,2)]=e3-power(h,1,scales[0])+power(h,2,scales[1])-power(h,3,cube)
    return out0
def scalebern(v,p=22):
    d=max(0,v.norm.bit_length()-J)
    h=v.scale(1,1<<d)
    a=toBern(h,p)
    return [a,d]
def getbounds(fields):
    z={}
    for k,(b,d) in fields.items():
        a,e=b
        z[k]=(F((int(a.min())-e)<<d,unit),F((int(a.max())+e)<<d,unit))
    return z
def local(cx,z):
    slo,shi=cx[0]-cx[1],cx[0]+cx[1]
    u0,u1=cx[2]-cx[3],cx[2]+cx[3]
    v0,v1=cx[4]-cx[5],cx[4]+cx[5]
    if v1*(1-u0)<u0:return None
    if slo*(1+(1-u1)*(1-v1))>1+F(1,64):return None
    lm,lp=z['L'];gm,gp=z['g'];pm,pp=z['p'];am,ap=z['lam']
    assert min(lm,gm,1-pp,am)>0
    r2lo=slo*lm/(1-pm)
    r2hi=shi*lp/(1-pp)
    emin,emax=z['e3']
    dmin=z['det'][0]
    q2=gp**2/(1-pp)
    for row,(lo,hi,ell,h,c,d,G,w,V) in enumerate(TBL):
        delta=ell/floorroot_frac(h)
        if r2lo>(hi*(1+delta))**2 or r2hi<(lo*(1-delta))**2:continue
        if r2lo<=hi**2 and r2hi>=lo**2 and slo*(1+(1-u1)*(1-v1))<=1:
            for i in range(3):
                if z[h,i][0]<=0:return (row,'h%d'%i,z[h,i][0])
            if row==0 and emax>F(28,100)*am**3:return row,'det',emax/am**3
            if (q2**5*emax)**3>V**20*am**9:return row,'V',(q2**5*emax/am**3)**3/V**20
        if q2*(1-w)**2>1:return row,'w',q2*(1-w)**2
        grad=ceilroot_frac(shi**7)*(1-pm)*z['g²'][1]/gm**2/(G**2*h*hi**7)
        if grad>1:return row,'G',grad
        if dmin<=0:return row,'detB',dmin
        n3=lp*ap*z['A3'][1]/(dmin**3*c**2)
        n4=(lp*ap)**2*z['A4'][1]/(dmin**4*d**2)
        if n3>1:return row,'C3',n3
        if n4>1:return row,'C4',n4
    return None
def checkpanel(n,inp,out,k=14,pr=False):
    par=PAR[n]
    jets=recjet(par,inp,out,pr)
    ans=contract(inp,jets,pr)
    f=props(inp,out,jets,ans,pr)
    b={t:scalebern(f[t],23) for t in f}
    c=Counter(); bad=[]
    def visit(cx,b0,depth):
        z=getbounds(b0)
        t=local(cx,z)
        if t==None:
            c['pass']+=1
            return
        c[t[:2]]+=1
        assert depth<k,(cx,t)
        j=[0,0,1,2,0,2,1,0,2,1][depth%10]
        childb=[{},{}]
        for name,(u,d) in b0.items():
            l0,r0=halve(u,j)
            childb[0][name]=(l0,d)
            childb[1][name]=(r0,d)
        for i in range(2):
            visit(child(cx,j,2*i-1),childb[i],depth+1)
    visit(par,b,0)
    return c['pass']

def upnum(x,scale):
    return ceil(x.numerator*scale,x.denominator)
def main():
    global LEVELS, EXTRA
    original=(LEVELS,EXTRA)
    KM=F(2)
    WS=F(0)
    error=F(2,10**11)
    ends=F(0)
    for n,p in enumerate(PAR):
        LEVELS,EXTRA=original
        inp=geom(p)
        out=dyn(p,inp)
        mk,W,zmax=per(n,inp,out)
        s0=p[0]-p[1]
        q0=32*F(22,7)/F(9,2)
        term=4*ceilroot_frac(q0*W/floorroot_frac((F(3,2)*s0)**9,4,10**35),2,10**30)
        KM=max(KM,mk)
        WS+=W
        error+=term
        if n<8:
            lower=minors(n,inp,out)
            assert lower>F(6,100)
            ends+=endterm(out,p)
        cells=checkpanel(n,inp,out)
        print(n,cells,upnum(mk,10**4),upnum(zmax,10**15),
              upnum(W,10**28),upnum(term,10**14),flush=True)
    wt=ceilroot_frac(ends,2,10**26)+F(8,10**12)
    root=ceilroot_frac(WS,2,10**27)
    weak=F(1,10**15)+KM*root*F(16,45)
    assert KM<=F(3021,1000) and root<F(717,10**15)
    assert weak<F(772,10**15) and error<F(485,10**12) and wt<F(15,10**12)
    print("verified",*(upnum(x,10**16) for x in (wt,root,weak,error)))
if __name__=="__main__":main()
```

**first.log**

```text
0 1 15123 8 1 124
1 1 15123 27 1 314
2 1 15123 57 1 568
3 1 15125 76 1 552
4 1 15129 132 1 624
5 1 15145 545 1 2529
6 1 15196 808 1 2953
7 1 15369 698 1 1557
8 34 15961 881 1 2205
9 2 18068 6471 239 19911
10 56 26222 11809 1670 11080
11 45 30209 12982 1778 2404
12 36 27080 7803 285 441
13 68 16026 9572 399 458
14 45 7887 12055 435 424
15 15 3915 17032 337 336
verified 144909 7170 7711 4847226
```
