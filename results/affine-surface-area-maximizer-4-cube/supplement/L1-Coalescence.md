# Note L1. Coalescing stationary bodies for arbitrary walls near cubes and simplices

## 1. Statements

Put $`m=d-1\ge3,\ \beta=1/(m+2),\ a=m^2/2,\ h=a/2`$. Use a cube or regular simplex $`K`$ of inradius one centered at zero with facet normals $`E`$. All walls are compact convex bodies with interior. A stationary body in $`H`$ is a compact convex body $`M\subseteq H`$ with interior such that for generalized affine area
$$
  \limsup_{L\to M,\ L\ne M,\ L\subseteq H}
             \frac{\Omega(L)-\Omega(M)}{d_H(L,M)}\le0
$$
over compact convex competitors. This includes every global maximizer. Write $`\mathcal S(H)`$ for this family. Let $`p_M`$ denote the homogeneous gauge at zero when defined, also used for its spherical restriction, and put
$$
  A_p=\nabla^2_Sp+pI,\qquad F(B)=(\det B)^\beta,\qquad
       f_p=F((A_p)_{\rm ac}),\qquad \Omega(M)=J(p_M)=\int p_M^{-m} f_{p_M}\,d\omega .
$$
The Hessian density is taken before the determinant. All norms on the sphere use ordinary area.

**L1.** Suppose
$$
 \begin{gathered}
 H_i,\widetilde H_i\longrightarrow K,\quad
 M_i\in\mathcal S(H_i),\quad N_i\in\mathcal S(\widetilde H_i),\qquad
 M_i,N_i\longrightarrow M,\\
 t_i=|M_i\triangle N_i|>0,\qquad
             \epsilon_i=d_H(H_i,\widetilde H_i)=O(t_i^2).                 \tag{1}
 \end{gathered}
$$
Use ordinary volume and Hausdorff convergence. The walls may have any shape and need not be polytopes. Then $`M\in\mathcal S(K)`$, and along a subsequence
$$
          \frac{p_{N_i}-p_{M_i}}{t_i}\ \longrightarrow\ v
         \quad\text{in } L^2(\mathbb S^m)
          \text{ and smoothly on compact subsets of }\mathbb S^m\setminus E.
                                                                           \tag{2}
$$
With $`p=p_M`$ one has $`\int p^{-d-1}|v|\,d\omega=1`$. The limit belongs to the **full energy kernel** of $`Q_M=J''(p)`$ of Note [J2](J2-Critical.md). In particular it is invariant under the entire original symmetry group. This holds for every subsequential limit.

The energy space $`\mathcal E`$ means $`H^2`$ on the core and, at each $`n\in E`$, in the chart $`n+x`$ with $`x\perp n,\ r=|x|`$, the condition
$$
                 r^{-h}v(n+x)\in H^2(d\log r\,d\theta),\qquad \theta=x/r.  \tag{3}
$$
The conclusion includes exclusion of both constant and linear traces. Just bounding a weighted integral of the squared Hessian on punctured charts would allow both. The comparison giving the linear trace uses opposite translations of a pair of graphs inside their possibly different walls.

**L2.** Fix $`M\in\mathcal S(K)`$. Let $`\ell`$ be any finite list of bounded linear functionals on $`L^2(\mathbb S^m)`$ injective jointly on $`\ker Q_M`$. Such lists of length precisely $`\dim\ker Q_M`$ exist with smooth invariant free densities. There is $`C<\infty`$ such that for every $`\eta>0`$, for all stationary $`M',N'`$ sufficiently close to $`M`$ in walls $`H,\widetilde H`$ sufficiently close to $`K`$, respectively,
$$
    |M'\triangle N'|\le C|\ell(p_{N'}-p_{M'})|
                              +\eta\sqrt{d_H(H,\widetilde H)}.            \tag{4}
$$
For a zero kernel the list can be empty, so there is at most one stationary body near $`M`$ in each of these arbitrary nearby walls. If every global maximizer in $`K`$ has zero kernel, there are finitely many of them and this number bounds the number of global maximizers in every sufficiently close wall. In particular **a unique global maximizer with zero kernel gives uniqueness in a full Hausdorff neighborhood**.

**L3.** Let $`M',N'\to M`$ in $`H,\widetilde H\to K`$ as in L2, with no restriction on the relative sizes $`t=|M'\triangle N'|`$, $`\epsilon=d_H(H,\widetilde H)`$. For any lift $`\gamma_{M'}`$ satisfying Note [AF3](AF3-FlowStationarity.md) F8 (4) at zero, define
$$
 P_{M'}(N')=\int h_{M'}(N)(p_{N'}(X)-1)\,d\gamma_{M'}(N,X).
$$
Here $`N`$ is a unit outer normal and $`X`$ a support point. Then
$$
       \Omega(N')-\Omega(M')+P_{M'}(N')\le o(t^2+\epsilon).               \tag{5}
$$
The same estimate holds in reverse order. Thus in a common wall the two pressure terms are nonnegative and both are $`o(t^2)`$, as is the area difference. For distinct walls, putting $`\delta h=h_{\widetilde H}-h_H`$ and writing $`\lambda`$ for the support pressure,
$$
 \lambda_{N'}(\delta h)-o(t^2+\epsilon)
    \le \Omega(N')-\Omega(M')
    \le \lambda_{M'}(\delta h)+o(t^2+\epsilon).                           \tag{6}
$$
When $`\ker Q_M=0`$, one may replace the errors by $`o(\epsilon)`$. In particular if $`\epsilon>0`$ and $`\delta h/\epsilon\to f`$ uniformly the area difference divided by $`\epsilon`$ then tends to $`\lambda_M(f)`$.

These are local or conditional conclusions. No kernel is asserted to vanish. Existence of stationary continuations of a given nonglobal member in arbitrary walls is not assumed or concluded.

## 2. Compactness and free equations

We detail the compactness inputs. For walls approaching $`K`$, all stationary bodies approach $`\mathcal S(K)`$ and contain a common centered ball for large indices. Indeed the proof in Note [J2](J2-Critical.md) §6 needs only convergence of the walls for this step. By Note [MP1](MP1-MountainPass.md) §4 the stationary bodies have uniform inradius. At each full-dimensional cluster limit use the continuity on the self-stationary class, including weak convergence of pressures, from Note [AF3](AF3-FlowStationarity.md) F7–8. The contact identity $`\lambda_L(h_H-h_L)=0`$ passes to the limit by uniform convergence and implies stationarity. Every limit contains a common centered ball by Note [J1](J1-Stationary.md). All gauge and graph comparisons below are on fixed ball bounds. In particular the total pressure is uniformly bounded since $`\int h_L\,d\lambda_L=dm\beta\,\Omega(L)`$.

Write $`p_i=p_{M_i}, q_i=p_{N_i}`$, and for this paragraph allow arbitrary rates of convergence to $`M`$. For any fixed $`0<s<\beta`$, $`\rho=m+2-2s`$, Note [MP5](MP5-VolumeMoments.md) M13 yields
$$
 \begin{split}
 |\Omega(N_i)-\Omega(M_i)|+d_H(M_i,N_i)^\rho
                &\le C(t_i^2+\epsilon_i),\\
            \|q_i-p_i\|_{H^s}^2&\le C(t_i^2+\epsilon_i).                 \tag{7}
 \end{split}
$$
Indeed shrink $`N_i`$ about zero by $`1-C_0\epsilon_i`$ to fit $`H_i`$, using the common inner ball of the walls and support comparison. This changes Hausdorff distance, volume and area by $`O(\epsilon_i)`$, and changes the gauge in $`H^s`$ by $`O(\epsilon_i)`$ by the scaling and the common Lipschitz bound. Use MP5 (2) in both orders with these changes, then (3). Under (1), compactness in $`L^2`$ gives the first convergence in (2). Polar integration of $`d^{-1}|q_i^{-d}-p_i^{-d}|`$ gives the asserted normalization.

On fixed compact free patches of $`M`$ the nearby boundaries converge smoothly and have positive curvature for large indices. Here are details valid for the stationary bodies even if there is no regularity near their own contact sets. Use physical graph balls on buffered patches in the interior of $`K`$. The opposing endpoint is separated. All these conditions persist for large indices. The convex inward graph functions are affine maximal there in the sense of the definition on p. 8 of Trudinger–Wang. Indeed any convex graph replacement fixed on an outer collar can be mixed in with a small positive coefficient. This stays convex by gluing, stays in the wall by slack, and the Hausdorff change is bounded by a constant times the coefficient. Since graph area is the integral of the concave function $`F(D^2u)`$ of the a.e. Hessian, an improvement contradicts stationarity.

The limit graph is strictly convex, smooth and positively curved by Note [J1](J1-Stationary.md). For any center in a smaller ball, the heights on the boundary of a fixed small ball about it have a uniform positive gap above all supporting planes at the center for the approximating graphs. This follows by convex convergence to the smooth strictly convex limit and compactness. In particular the cone over the boundary values is strictly above the graph on every punctured radial segment. Equality at an interior parameter of a chord of a convex function would force equality throughout that chord and some subgradient at the center attaining its directional derivative would give zero boundary gap. Apply Sheng–Trudinger–Wang, Lemma 2.3 and Proposition 2.1, to get smooth positive curvature. The supports have a common modulus of strict convexity on buffered compact subsets. For each fixed separation, positive gaps for the limit and the finitely many earlier smooth graphs give a positive infimum. Trudinger–Wang, Theorem 4.2 with zero right side, followed by interior bootstrapping gives smooth convergence. In particular one may use the common determinant bounds in their (4.8) on smaller sets.

In any such graph chart write $`u_i,\widetilde u_i`$ for the two functions. Their differences divided by $`t_i`$ have bounded local $`L^1`$ norm by slicing the symmetric difference on buffered graph patches. They solve the difference of the two equations $`\operatorname{div}\operatorname{div}DF(D^2u)=0`$, so a linear fourth-order equation in double divergence form with coefficients the averaged $`D^2F`$ between the two Hessians. These are uniformly smooth and uniformly negative definite on symmetric matrices on compact subpatches. Interior estimates give smooth local compactness of the divided differences. For example obtain the interior bounds from $`L^2`$ by the coercive Hessian estimate with cutoff, differentiating and bootstrapping. One may use the $`L^2`$ bound directly here since graph differences are bounded pointwise by a constant times $`|q_i-p_i|`$ at the radial points of the first graph, by the vertical transversality for the second gauge. The radial changes of variables have uniformly bounded Jacobians in both directions. Smooth inversion of these same graph coordinates gives the smooth convergence of gauge differences in (2), and free stationarity gives
$$
        Q_M(v,\phi)=0\qquad(\phi\in C_c^\infty(\mathbb S^m\setminus E)).   \tag{8}
$$
For (8) subtract the first variations tested on the same compact free gauge patch and use smooth convergence there. It remains to justify the energy domain.

## 3. Two collar identities for possibly rough graphs

Use the inward graph near a fixed $`n\in E`$, in the physical coordinates
$$
             X=x+(1-u(x))n,\qquad x\perp n .
$$
For the moment $`u`$ is the graph of any one stationary body $`L`$ in these coordinates. Use a ball $`B`$ whose boundary lies in a smooth strictly positively curved free collar. It need not be centered at zero. The top graph over a slightly larger ball has a separated opposite endpoint and all its supporting normals have $`N\cdot n`$ bounded below by a positive constant. Use the zero-origin lift $`\gamma_L`$ of Note [AF3](AF3-FlowStationarity.md) F8. On this graph set
$$
        d\mu_u=(N\cdot n)d\gamma_L,\qquad
        b_N=\frac{N-(N\cdot n)n}{N\cdot n}\in\partial u(x).
$$
Integrals retain the normal coordinate, and a restriction to $`B`$ means just pairs on this graph with $`x\in B`$. The lifted planes support the enclosing wall by F7. The collar has zero lift mass. Write $`F_u=F((D^2u)_{\rm ac})`$, and on the collar set
$$
 A_u=DF(D^2u),\qquad
 \mathcal B_{u,B}(f)=
     \int_{\partial B} \nu\cdot(A_u\nabla f-f\,\operatorname{div} A_u)\,dS ,
$$
where $`\nu`$ is the outer unit normal to the ball. We use row divergence and the Frobenius pairing. The subscript $`B`$ is sometimes omitted.

For any finite convex graph $`w`$ on a neighborhood of $`\overline B`$ smooth on the collar, one has
$$
 \int_B(F_w-F_u)
        \le \mathcal B_{u,B}(w-u)-\int_B(w-u)\,d\mu_u.                   \tag{9}
$$
To see this use a smooth cutoff equal to one on $`B`$ and a little beyond, tapering to zero in the collar, and perturb $`u`$ by $`\theta\psi`$ where $`\psi`$ is this cutoff times $`w-u`$. For small positive $`\theta`$ the resulting graph remains convex, by interpolation on $`B`$ and positive curvature on the collar. Its extension by the unchanged top graph is convex as an inward function, by local convexity on the full interior projection. The gap to the opposite endpoint is preserved. Thus it gives a convex body $`V_\theta`$ at Hausdorff distance $`O(\theta)`$. The lift comparison Note [AF3](AF3-FlowStationarity.md) (5) allows $`V_\theta`$ to leave the wall. Its error $`O(d_H(L,V_\theta)|L\triangle V_\theta|)`$ is $`O(\theta^2)`$.

In detail, write $`p_{V_\theta}(X)=1+\delta`$, $`\delta=O(\theta)`$ uniformly. At affected lifted pairs put $`y=x/(1+\delta)`$. The radial point $`X/(1+\delta)`$ is on the changed graph. Using $`u(y)\ge u(x)+b_N\cdot(y-x)`$ in the radial identity gives
$$
       h_L(N)\delta
          \ge (N\cdot n)(1+\delta)\theta\psi(y)
          =(N\cdot n)\theta\psi(x)+O(\theta^2).                           \tag{10}
$$
This needs no unique normal. Pairs away from the support of the graph change are unchanged, with the collar providing a buffer. The area difference on $`B`$ is at least $`\theta\int_B(F_w-F_u)`$ by concavity. The outer collar contributes $`-\theta\mathcal B_{u,B}(w-u)+o(\theta)`$ by two integrations by parts and the free equation. Divide the lift inequality by $`\theta`$ and pass to the limit to obtain (9).

For a unit tangent direction $`e\perp n`$ write $`u_e=\partial_e u`$ on the collar, and set
$$
 \mathcal T_{u,B}(e)=\mathcal B_{u,B}(u_e)
                         -\int_{\partial B} F_u\,\nu_e\,dS
                  =\int_B b_N\cdot e\,d\mu_u,\qquad \nu_e=\nu\cdot e .    \tag{11}
$$
Indeed use the graph $`u(x+s e)`$ on $`B`$ for signed small $`s`$, blending it back to $`u`$ by the same cutoff on the smooth collar. Convexity holds as before. In (10) directly use $`u(y+s e)\ge u(x)+b_N\cdot(y-x+s e)`$, giving the bound $`h_L(N)\delta\ge (N\cdot n)s b_N\cdot e+O(s^2)`$. The area difference on $`B`$ is exactly $`\int_{B+s e}F_u-\int_B F_u`$, so its derivative at zero uses only the smooth collar and is $`\int_{\partial B}F_u\nu_e`$. The collar contributes derivative $`-\mathcal B_{u,B}(u_e)`$. Both signs of $`s`$ in the upper bound give equality in (11). The same proof with a constant vertical shift gives
$$
                       \mathcal B_{u,B}(1)=\mu_u(B).                      \tag{12}
$$
In particular at the limiting graph of $`M`$, on small centered balls the last mass is $`P=dm\beta\,\Omega(M)/|E|>0`$ by Note [J1](J1-Stationary.md) (2), since the normal at the single contact there is $`n`$.

## 4. Opposite translations

Return to (1). Near this contact let $`u_i,\widetilde u_i`$ be the graphs for $`M_i,N_i`$, and use $`u`$ for the limit. Write $`g_i=(\widetilde u_i-u_i)/t_i`$. Then $`g_i\to g`$ smoothly on compact punctured annuli by §2 and
$$
      g(x)=v(X(x))/\partial_n p(X(x)),\qquad X(x)=x+(1-u(x))n .          \tag{13}
$$
Here $`v`$ is extended with degree one. The formula follows by differentiating the radial level condition. All small fixed centered balls $`B=B_r`$ have the required collars for large $`i`$, also for translations of the balls tending to zero. The physical graph and normal bounds follow from convergence to the limiting $`C^1`$ graph on a larger ball, including at the contact.

For small real $`s`$ let $`w_i(x)=\widetilde u_i(x+s e)`$. At a lifted contact of $`u_i`$ its supporting plane supports $`H_i`$. The point of the translated graph in the other wall at horizontal coordinate $`x+s e`$ gives
$$
      w_i(x)-u_i(x)\ge s b_N\cdot e-\epsilon_i/(N\cdot n).
$$
The reverse statement uses the displacement $`-s e`$. Apply (9) first on $`B`$ to $`u_i,w_i`$, then on $`B+s e`$ to $`\widetilde u_i,u_i(\cdot-s e)`$. The interior area integrals cancel. Use (11) in the two pressure terms and translate the second collar back to $`\partial B`$. With the same $`B`$ on the right, one obtains
$$
  0\le(\mathcal B_{u_i}-\mathcal B_{w_i})(w_i-u_i)
            +s(\mathcal T_{w_i}(e)-\mathcal T_{u_i}(e))+C\epsilon_i.      \tag{14}
$$
The constant uses only the uniform lift masses, independent of $`r,s`$.

Write $`\mathcal B'_u[f](k)`$ for differentiation of the coefficients of the boundary form in the graph direction $`f`$, keeping the argument $`k`$ fixed. For smooth collar data we have
$$
 \begin{split}
 \mathcal B'_u[u_e](f)+\mathcal B_u(f_e)
                  &=\int_{\partial B}(A_u:D^2 f)\nu_e\,dS,\\
 \mathcal T'_u[f](e)&=\mathcal B'_u[f](u_e)-\mathcal B'_u[u_e](f).         \tag{15}
 \end{split}
$$
For the first identity translate graph and argument simultaneously. This translates the domain in the flux of $`A_u\nabla f-f\operatorname{div} A_u`$, whose divergence is $`A_u:D^2 f`$ in the collar. Extend the flux smoothly to the interior for this calculation, which differentiates only through the boundary. The second identity follows by differentiating (11) on its boundary-expression side and using the first.

In (14) take $`s=\lambda t_i`$ for any fixed real $`\lambda`$. On the collar $`(w_i-u_i)/t_i\to G=g+\lambda u_e`$ smoothly. Divide by $`t_i^2`$, use (15), and put $`C_*=C\sup_i\epsilon_i/t_i^2<\infty`$, dropping finitely many indices if needed. This yields
$$
 \begin{split}
 -C_*&\le -\mathcal B'_u[G](G)+\lambda\mathcal T'_u[G](e)\\
     &=\mathcal D(r)-2\lambda\mathcal B'_u[u_e](g)
                        -\lambda^2\mathcal B'_u[u_e](u_e),\qquad
             \mathcal D(r)=-\mathcal B'_u[g](g).                          \tag{16}
 \end{split}
$$
This is valid for each small fixed $`r`$ and all real $`\lambda`$ with the same $`C_*`$. The mixed term here contains the derivative in the **translation** direction in both copies.

## 5. Removal of the affine traces

The free graph equation gives
$$
  \operatorname{div}\operatorname{div}
       \big(D^2 F(D^2u)[D^2g,\cdot]\big)=0
$$
on the punctured ball. Hence, for fixed small $`R`$ and $`0<r<R`$, integration by parts on the annulus gives
$$
 \mathcal D(R)-\mathcal D(r)
       =-\int_{B_R\setminus B_r}D^2F(D^2u)[D^2g,D^2g]
       \ \ge c_0\int_{B_R\setminus B_r}|x|^{4-m-a}|D^2g|^2.              \tag{17}
$$
Indeed $`D^2u\asymp |x|^{a-2} I`$ and $`F_u\asymp |x|^{a-m}`$ by Note [J1](J1-Stationary.md), and $`F`$ has strictly negative definite second derivative at positive definite matrices. Thus $`-C_*\le\mathcal D(r)\le\mathcal D(R)`$ by (16) with $`\lambda=0`$. The weighted integral is finite down to the contact.

It follows that for some constant $`c`$ and vector $`l`$,
$$
 g(x)=c+l\cdot x+\widetilde g(x),\qquad
 |x|^{-h}\widetilde g\in H^2(d\log |x|\,d\theta),\qquad
                     D^j\widetilde g=o(|x|^{h-j})                         \tag{18}
$$
for each fixed derivative order $`j`$. To see this take dyadic radii $`r_j\downarrow0`$ and $`b_j`$ the square roots of the weighted integrals on $`r_j/2<|x|<2r_j`$, so $`(b_j)\in\ell^2`$. On the unit annulus subtract an affine $`c_j+r_j l_j\cdot y`$ from $`g(r_j y)`$. Second-order Poincaré gives $`H^2`$ error at most $`C r_j^h b_j`$. Comparing on overlaps gives
$$
           |c_j-c_{j+1}|+r_j|l_j-l_{j+1}|\le C r_j^h (b_j+b_{j+1}).
$$
Since $`h>1`$, both sequences converge and the scaled tails $`r_j^{-h}|c_j-c|`$, $`r_j^{1-h}|l_j-l|`$ belong to $`\ell^2`$ by geometric summation. This proves the cylinder estimate. The residual solves the same linearized equation since affine functions have zero Hessian. On rescaled annuli the coefficients after removing the power $`r_j^{4-m-a}`$ are uniformly smooth and coercive up to sign by Note [J1](J1-Stationary.md) (4). Interior estimates give the differentiated assertion on smaller overlapping annuli.

For the constant trace use (9) in both directions with $`s=0`$ on $`B_r`$. The pressure contributions to the upper bounds are at most $`C\epsilon_i`$, and the two boundary forms on $`g_i`$ converge to the same value. Thus
$$
      \lim_i t_i^{-1}\int_{B_r}(F_{\widetilde u_i}-F_{u_i})
                              =\mathcal B_{u,B_r}(g).                     \tag{19}
$$
On $`B_R`$ use the midpoint graph $`(u_i+\widetilde u_i)/2`$ as competitor in (9) at each endpoint and add. One gets
$$
 c_1\int_{B_R}\big(\sqrt{F_{\widetilde u_i}}-\sqrt{F_{u_i}}\big)^2
 \le \tfrac12(\mathcal B_{u_i,B_R}-\mathcal B_{\widetilde u_i,B_R})
                (\widetilde u_i-u_i)+C\epsilon_i\ \le C_R t_i^2 .
$$
The lower bound is the determinant midpoint gap of Note [AF3](AF3-FlowStationarity.md) §2, by determinant-root concavity and $`m\beta<1`$. The upper bound uses smooth convergence of the normalized differences on the fixed collar. The left side of (19) is consequently bounded in absolute value by
$$
       C_R\limsup_i\left(\int_{B_r}(F_{\widetilde u_i}+F_{u_i})\right)^{1/2}
                      \longrightarrow 0\quad(r\downarrow0).
$$
For the last limit use the bounded slopes on a larger ball, hence a uniform bound for the integrals of the a.e. Hessian determinants by subgradient volume, and Hölder with $`\beta<1`$. On the limiting collar at $`r`$, $`A_u=O(r^{2-m})`$ with one derivative $`O(r^{1-m})`$. Thus (12) and (18) show $`\mathcal B_{u,B_r}(g)=P c+O(r)`$. This proves $`c=0`$.

It remains to exclude $`l`$. The first identity of (15), (12) and (18) give
$$
 \mathcal B'_{u,B_r}[u_e](g)=-P\,l\cdot e+o(1),\qquad
 \mathcal B'_{u,B_r}[u_e](u_e)=O(r^{a-2}).
$$
Indeed the boundary integral involving $`A_u:D^2g`$ is $`o(r^{h-1})`$, and $`\mathcal B_u(g_e)=P\,l\cdot e+o(r^{h-1})`$. For the second estimate use $`D^j u_e=O(r^{a-1-j})`$. Taking $`r\downarrow0`$ in (16), and bounding $`\mathcal D(r)`$ by $`\mathcal D(R)`$, gives for every fixed $`\lambda\in\mathbb R`$
$$
                     -C_*\le\mathcal D(R)+2\lambda P\, l\cdot e .
$$
Since $`P>0`$, $`l\cdot e=0`$. This holds in every tangential direction.

To transfer (18) to the gauge use $`x=y/p(n+y)`$, so $`X(x)=(n+y)/p(n+y)`$. By (13),
$$
              v(n+y)=p(n+y)\,\partial_n p(n+y)\, g(y/p(n+y)).
$$
Note [J1](J1-Stationary.md) (4) makes the change of cylinder variables and its inverse bounded in derivatives through order two with Jacobians bounded away from zero. Explicitly it preserves angles and changes log radius by $`-\log p(n+y)`$ with scaled derivatives $`O(|y|^a)`$. The scalar factors and the ratio of the two weights have bounded scaled derivatives as well. Since $`c=l=0`$, this proves (3). Smooth compact free tests are dense in $`\mathcal E`$ by cutting off the cylinder tails, so (8) gives the full kernel assertion, including invariance by Note [J2](J2-Critical.md). This proves L1.

## 6. Local consequences

A separating list of the length in L2 exists by the finite dimension and invariance of the kernel. Smooth functions supported off the poles separate all nonzero kernel elements by integration. Average their densities over the symmetry group and take a basis of the resulting restricted functionals.

If (4) fails with a given $`C`$ for some $`\eta>0`$ in arbitrarily small neighborhoods, take violating sequences. Then $`t_i>0,\ \epsilon_i/t_i^2\le\eta^{-2}`$, so L1 gives a limit $`v`$ with $`C|\ell(v)|\le1`$. In the nonzero kernel case choose $`C`$ in advance greater than the reciprocal of the minimum of $`|\ell(v)|`$ on the compact kernel sphere $`\int p^{-d-1}|v|=1`$. The contradiction proves (4), and in the zero kernel case L1 already gives a contradiction without measurements.

In particular a zero-kernel member is isolated among the original stationary bodies. The old maximizing family is compact by upper semicontinuity of affine area, and global maximizers in arbitrary approaching walls approach it. Indeed the maximum values converge by sandwiching the walls by small dilations of the original wall and using homogeneity. Every cluster limit then maximizes by upper semicontinuity. If all original global maximizers have zero kernel they are thus finitely many, each with a neighborhood admitting at most one stationary member at any given sufficiently close wall. This proves L2.

## 7. The pressure comparison to second order

Work along any sequence in L3. Write $`t_i,\epsilon_i,p_i,q_i`$ as in §2, $`s_i=(t_i^2+\epsilon_i)^{1/2}`$, $`v_i=(q_i-p_i)/s_i`$. Ignore the trivial cases $`s_i=0`$. After extraction, $`v_i\to v_0`$ strongly in $`L^2`$ by (7). We claim
$$
  v_0\in\ker Q_M,\qquad v_i\to v_0
                       \text{ smoothly on compact free patches}.           \tag{20}
$$
If $`t_i/s_i`$ has positive limit, apply L1 and multiply by that limit. If it tends to zero, $`\|v_i\|_1\to0`$ by radial volume comparison, so $`v_0=0`$, and the free graph estimates in §2 work verbatim with $`s_i`$.

Write $`R(z)=z^{-m}`$ for the scalar weight, and $`I_i=\mathcal I_{M_i}(q_i)`$ from Note [AF3](AF3-FlowStationarity.md) (3), namely
$$
 I_i=\int \big[R(p_i)(f_{q_i}-f_{p_i})+R'(p_i)f_{p_i}(q_i-p_i)\big]\,d\omega .
$$
Use any allowed lift and abbreviate $`P_i=P_{M_i}(N_i)`$. The lift comparison (4) of Note [AF3](AF3-FlowStationarity.md) gives $`I_i\le-P_i`$, and application to the gauge midpoint gives
$$
     I_i+c_2\int(\sqrt{f_{q_i}}-\sqrt{f_{p_i}})^2\,d\omega\le-P_i.          \tag{21}
$$
Here $`P_i\ge-C\epsilon_i`$, since $`q_i(X)\ge h_{M_i}(N)/h_{N_i}(N)`$ on the lift, $`h_{M_i}=h_{H_i}`$ there, and $`h_{N_i}\le h_{\widetilde H_i}`$. The functions $`f_{p_i}, f_{q_i}`$ are uniformly bounded by Note [AF3](AF3-FlowStationarity.md), proof of F8 on fixed ball bounds. Taylor's formula gives
$$
 J(q_i)-J(p_i)-I_i=\int [R(q_i)-R(p_i)-R'(p_i)(q_i-p_i)]f_{p_i}\,d\omega
             +\int [R(q_i)-R(p_i)](f_{q_i}-f_{p_i})\,d\omega .            \tag{22}
$$
The right side is bounded in absolute value by $`C(s_i^2+s_i\|f_{q_i}-f_{p_i}\|_2)`$. Combining (7), (21) and (22) and using the uniform density bounds yields $`\|f_{q_i}-f_{p_i}\|_2=O(s_i)`$. By (20) the normalized difference has weak $`L^2`$ limit $`DF(A_p)[A_{v_0}]`$, since this holds on every compact free patch and the excluded poles have measure zero. Thus after division by $`s_i^2`$ the right side of (22) tends to
$$
                \int \left\{\tfrac12 R''(p) v_0^2 f_p
                        +R'(p)v_0 DF(A_p)[A_{v_0}]\right\}d\omega .        \tag{23}
$$
The first term uses strong $`L^2`$ convergence of $`v_i`$ and a.e. convergence with uniform bounds of the densities. The second uses the strong convergence of the normalized scalar weight difference against the weak convergence just obtained.

To retain the exact quadratic coefficient, fix a compact free patch $`U`$. Apply the lift inequality to $`p_i+\theta(q_i-p_i)`$ and divide by $`\theta>0`$. Outside $`U`$ use the chord lower bound for $`F`$, and inside $`U`$ differentiate at zero for fixed sufficiently large $`i`$. This gives
$$
 I_i+\int_U R(p_i)\{f_{p_i}+DF(A_{p_i})[A_{q_i}-A_{p_i}]-f_{q_i}\}\,d\omega
                         \le -P_i .
$$
After division by $`s_i^2`$ the integral converges to
$`-\frac12\int_U R(p)D^2F(A_p)[A_{v_0},A_{v_0}]\,d\omega`$. Exhaust the free domain, using nonnegativity and (3). With (23) one obtains
$$
   \limsup_i s_i^{-2}\big(J(q_i)-J(p_i)+P_i\big)
           \le\tfrac12 Q_M(v_0,v_0)=0.
$$
Subsequential extraction was arbitrary and independent of the lifts. This proves (5).

Finally $`q_i(X)\ge h_{M_i}(N)/h_{N_i}(N)`$ yields
$$
       -P_i\le\lambda_{M_i}(h_{N_i}-h_{M_i})
                       \le\lambda_{M_i}(h_{\widetilde H_i}-h_{H_i})
$$
by dropping the nonnegative square of the support difference divided by $`h_{N_i}`$ and using contact. This and the other order prove (6). In a common wall both $`P_i`$'s are nonnegative, so adding (5) in the two orders proves the assertions there. With zero kernel (4) gives $`t^2=o(\epsilon)`$ whenever $`\epsilon>0`$, and the final conclusion follows by weak pressure continuity.

## 8. Sources and scope checks

* Note [J1](J1-Stationary.md), J1–2 for the limiting body, including the contact expansions with differentiated errors. Note [J2](J2-Critical.md), §§2 and 6 for the weak kernel, invariance, compactness argument and its inputs. The approximating walls may change arbitrarily in Hausdorff distance.
* Note [AF3](AF3-FlowStationarity.md), F7–8, (3)–(5) and the uniform radial density bound in the proof. Note [MP1](MP1-MountainPass.md), §§2 and 4 for upper semicontinuity and the uniform inradius. Note [MP5](MP5-VolumeMoments.md), M13 with zero volume density. Note [MP4](MP4-LimitDirection.md), M10–12 motivate testing arbitrary approaching walls. The proof here compares a coalescing pair directly and does not assume its limit test gives (3).
* [Sheng, Trudinger and Wang, Lemma 2.3 and Proposition 2.1](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=5). As in Note [J1](J1-Stationary.md) the dual exponent in the discussion of (2.12) is $`-1/(m+2)`$ from (2.11), covered by Lemma 2.2. [Trudinger and Wang, The affine Plateau problem, definition on p. 8, Theorem 4.2 and (4.8)](https://arxiv.org/pdf/math/0405541#page=17).
* For a translated copy of a body with its wall, $`t`$ has order $`\epsilon`$, so a nonzero translation does not meet the small-error hypothesis (1) along convergence. For a common wall, $`C_*=0`$ in (16). The pressure at the limiting pole must be positive for the last trace argument. No smoothness of the approximating walls at lifted points was used.
