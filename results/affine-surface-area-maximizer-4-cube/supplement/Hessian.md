# Note Hessian. No singular Hessian for enclosed maximizers in any fixed dimension

Let K be an arbitrary compact convex body with interior in $`\mathbb R^{m+1}`$, $`m\ge2`$, and L maximize $`\Omega=\int\kappa^{1/(m+2)}\,dS`$ among its convex subsets. Then the gauge of L at any interior origin belongs locally to $`W^{2,1}`$ away from zero. Every locally Lipschitz convex graph patch of its boundary has graph function in $`W^{2,1}_{\rm loc}`$. In gauge charts the Hessian also satisfies the local $`L^1`$ translation bound (N8) of order $`2/(d+1)`$, $`d=m+1`$. This eliminates a singular **linear Hessian measure**, including a diffuse singular part. The theorem makes no claim of absolute continuity for the full Monge–Ampère measure or pointwise differentiability everywhere.

We use [Rigidity (H1)–(H4)](Rigidity.md). Write $`P`$ for the gauge, $`\phi(y)=P(y,\pm1)`$ on either hemisphere, $`D^2_{\rm dist}\phi=A\,dy+S`$ with $`S\ge0`$ singular, $`\beta=1/(m+2),\ b=m\beta,\ F(A)=(\det A)^\beta,\ f=F(A),\ U=\sqrt f,\ w=\phi^{-m}`$. Then $`A>0`$ a.e., $`U\in W^{1,2}_{\rm loc}`$, and $`\sum_\pm\int wf=\Omega(L)`$. We show $`S_{ii}=0`$ for each direction i. All constants in the proof may depend on the fixed body and dimension.

## 1. Shears and directional curvature

Use the mean gauge $`\bar P_h`$ under $`T_s(x,z)=(x+s z e_i,z)`$, with s uniform on $`[-h,h]`$, $`h>0`$ small. Denote shift averaging by a bar with subscript h. Let
$$
 M_h=D^2\bar\phi_h\quad\text{a.e.},\qquad
 J_h=F(M_h)-\bar f_h,\qquad
 D_h=\bar\phi_h-\phi\ge0 .
$$
Both signs of the chart give the same symmetric averaging operation. From (H4), and also its two-shift version centered halfway between 0 and s,
$$
    \int w J_h\le C h^2,\qquad
    \int w\,|U(y+s e_i)-U(y)|^2\,dy\le C s^2.                             \tag{N1}
$$
Indeed (H3) bounds the two-point variance, and translating the center changes the weight by a bounded factor. Here and below nonnegative estimates hold on each full chart. We use $`\phi\asymp 1+|y|`$, its bounded Lipschitz constant, and $`w(y+s e_i)/w(y)=1+O(h)`$ for $`|s|\le 2h`$.

Write $`y=(x,z')`$ with x coordinate i. On almost every line with fixed $`z'`$ the nonnegative measure $`\mu=(\phi(\cdot,z'))''`$ is the sum $`A_{ii}\,dx+S_{z'}`$, with total mass at most twice the Lipschitz constant. The disintegration $`S_{ii}=S_{z'}(dx)\,dz'`$ and the formulas
$$
     (M_h)_{ii}=\frac{\mu([x-h,x+h])}{2h},\qquad
     (M_h-\bar A_h)_{ii}=\frac{S_{z'}([x-h,x+h])}{2h}
$$
hold a.e. by testing directional derivatives and Fubini, as in Rigidity §3. Also $`M_h\ge\bar A_h`$ as matrices. At all centers on these lines,
$$
          D_h(y)=\int\frac{(h-|r-x|)_+^2}{4h}\,d\mu(r).                    \tag{N2}
$$
This follows by superposing the hinge functions $`(x-r)_+`$ on the interval. The integral of the kernel against $`dr`$ is $`h^2/6`$.

## 2. A relative estimate on the shear increment

Put $`Q=J_{2h}/F(M_{2h})\in[0,1]`$ at a.e. y and $`a=(M_{2h})_{ii}>0`$. Then
$$
 \left\|\mu-a\,dr\right\|_{\rm TV,[x-2h,x+2h]}\le C h a\sqrt Q,\qquad
 \left|D_h(y+s e_i)-a h^2/6\right|\le C h^2 a\sqrt Q
                       \quad (|s|\le h).                                    \tag{N3}
$$
For the proof put $`M=M_{2h}`$, take expectation over the double interval, and form $`T=M^{-1/2} A_r M^{-1/2}`$ with $`A_r=A(r,z')`$. In the orthonormal basis starting with $`M^{1/2}e_i/\sqrt a`$, the first diagonal entry is $`v=A_{r,ii}/a`$. Every diagonal expectation is at most 1. Hadamard and Hölder, with exponents $`1/(3\beta)`$ for the first factor and $`1/\beta`$ for each other, give
$$
      1-Q=\mathbb E(\det T)^\beta\le(\mathbb E v^{1/3})^{3\beta}.
$$
Thus $`Q\ge 3\beta(1-\mathbb E v^{1/3})`$. For $`v\ge0`$,
$$
             (2+v)/3-v^{1/3}\ge (\sqrt v-1)^2/3 .
$$
One can set $`u=v^{1/6}`$ and use $`(u+1)^2(u^2+2)-(u^2+u+1)^2=2u+1`$. This bounds both $`1-\mathbb E v`$, the singular fraction, and $`\mathbb E(\sqrt v-1)^2`$ by $`C Q`$. Cauchy–Schwarz bounds $`\mathbb E|v-1|`$ by $`C\sqrt Q`$. This proves the total variation estimate, with the convention of full variation. Apply (N2) on every shifted small interval to finish (N3).

## 3. Random thresholds

Let $`\psi(y)=|(y,\pm1)|,\ B=D^2\psi`$. Choose $`\gamma>0`$ fixed so that $`\gamma|\cdot|\le P/2`$. For $`0<t<1/8`$ and $`1\le u\le2`$ use the competing gauge
$$
            P'=\max\{P,\ (1-ut)\bar P_h+ut\gamma|\cdot|\}.
$$
It is convex, homogeneous, comparable to P and at least P. On each chart set
$$
       R_h=\frac{D_h}{\bar\phi_h-\gamma\psi},\qquad
       W(y)=\Pr_{u\ {\rm uniform}\ [1,2]}(ut<R_h(y)).
$$
In particular $`W=1`$ if $`R_h\ge 2t`$. The ramp as a function of its positive argument has a uniformly bounded Lipschitz constant on a logarithmic scale. Uniformly in t,
$$
           |W(y+s e_i)-W(y)|\le C(\sqrt Q+h)\quad (|s|\le h).               \tag{N4}
$$
Indeed for small enough Q the numerators in (N3) are relatively within $`C\sqrt Q`$ of each other and the denominators are relatively within $`C h`$, being bounded below by $`\phi/2`$ and uniformly Lipschitz. For larger Q the right side already bounds 1 after adjusting C.

The following estimate is the purpose of the randomization. Uniformly in the threshold t,
$$
           \int w W\,[F(M_h+t\gamma B)-\bar f_h]\le C h^2.                  \tag{N5}
$$
We give details to account for the varying weight and all changing regions, including those in the other hemisphere. On the active set $`ut<R_h`$, the competitor gauge is between $`\phi`$ and $`\bar\phi_h`$, with $`ut\le C D_h/\phi\le C h`$. The determinant contribution times its weight is at least
$$
            w(1-C D_h/\phi)\,F(M_h+t\gamma B)
$$
by factoring out $`1-ut`$ from the Hessian. Elsewhere the old contribution is unchanged a.e. Ties cause no problem, either by averaging over u first or by equality of the a.e. Hessians at density points of the equality set. Integrate both charts and average u. By maximality, nonnegativity of the gap on the left of (N5), and absorption of its $`O(h)`$ multiple, it suffices to bound on each chart
$$
          \int w(D_h/\phi)\bar f_h,\qquad
          \left|\int w W(\bar f_h-f)\right|
                    \quad\text{by }C h^2.                                  \tag{N6}
$$
First replace $`\bar f_h`$ by f in the first integral at cost $`O(h^2)`$, since (N1) and Cauchy–Schwarz give $`\int w|f_s-f|\le C h`$ for $`|s|\le h`$. For $`g=wf/\phi`$, symmetry and a change of variables give
$$
       \int g D_h=\tfrac12\mathbb E_s\int (g-g_s)(\phi_s-\phi).
$$
Here $`\int |g-g_s|\le C h`$, and $`|\phi_s-\phi|\le C h`$. The cancellation therefore costs $`O(h^2)`$.

For the second integral use the same symmetrization with $`w W`$ and f. Its absolute value is at most
$$
       C\mathbb E_s\int w\,(\sqrt Q+h)|U_s-U|(U_s+U)
$$
by (N4). The factor $`|U_s-U|`$ costs $`O(h)`$ in weighted $`L^2`$. The other factor also costs $`O(h)`$ since $`\bar f_h\le2 F(M_{2h})`$ and
$$
           \int w Q\bar f_h\le2\int w J_{2h}\le C h^2,\qquad
           \int w Q f\le 2\int w Q\bar f_h+2\mathbb E_s\int w|U-U_s|^2.
$$
This proves (N6) and (N5). These are estimates on the whole hemispheres, so no artificial cutoff on a chart edge has entered the cancellation.

## 4. Paying for the entire singular part

Work now on a fixed compact rectangle with a slightly larger buffer, where $`w\ge c>0,\ B\ge c I`$. Put $`N=(M_{h/2})_{ii}`$ and $`q=J_h/F(M_h)`$. We claim
$$
                        \int N q \le C h^{4\beta}.                           \tag{N7}
$$
On a level $`a_0\le N<2a_0`$, (N2) gives $`D_h\ge c h^2 N`$. Use (N5) with $`t=c_0 h^2 a_0`$ for a sufficiently small fixed $`c_0>0`$. Then $`W=1`$ there. This is an allowed threshold since $`N\le C/h`$ by bounded slopes. By monotonicity and the determinant bound from one large eigenvalue and $`m-1`$ eigenvalues at least $`ct`$,
$$
 \begin{split}
 F(M_h+t\gamma B)-\bar f_h
     &\ge q F(M_h+t\gamma B)
      \ge c q t^{(m-1)\beta} (M_h)_{ii}^{\beta} \\
     &\ge c q h^{2(m-1)\beta} N^b .
 \end{split}
$$
The last step uses $`(M_h)_{ii}\ge N/2`$. Hence the integral of $`N q`$ on this level is at most $`C h^{6\beta} a_0^{2\beta}`$. Sum the geometric series over dyadic levels $`a_0\le C/h`$ to prove (N7). The power $`1-b=2\beta>0`$ avoids a logarithmic loss.

Write $`S^*_{h/2}`$ for the normalized interval average of $`S_{z'}`$ of radius $`h/2`$. At centers where q is bounded below by a fixed small constant we have $`S^*_{h/2}\le N\le C Nq`$. At all other centers apply the first estimate in (N3) at scale $`h/2`$, so the larger interval there has radius h. Its middle half has average $`N\asymp(M_h)_{ii}`$. The singular fraction on the larger interval is at most $`C q`$, as proved before (N3). Hence again $`S^*_{h/2}\le C N q`$. Integrating and using (N7) shows that the mass of $`S_{ii}`$ in any smaller rectangle vanishes, by capturing each of its points for the full averaging length. Exhaust by rectangles and repeat for each i. Positivity of S gives $`S=0`$.

Homogeneity now transfers the assertion on both charts to the gauge away from zero, using rotations to cover equators. To pass to a physical graph, use the normal formula $`N_0=(\nabla\phi,\phi-y\cdot\nabla\phi)`$ of Rigidity §1 in a rotated positive chart. Its components are locally $`W^{1,1}`$. The graph coordinates and the gauge chart are locally bi-Lipschitz to one another on Lipschitz subpatches, since both parametrize the same surface with Lipschitz inverses. The graph gradient is an a.e. quotient of components of $`N_0`$ with denominator bounded away from zero on such a subpatch, by the Lipschitz bound and $`N_0\cdot X=1`$. Composition with a bi-Lipschitz change of variables preserves $`W^{1,1}_{\rm loc}`$, by approximating the components smoothly and using the Lipschitz bound and change of variables. The quotient rule on the regular range gives the claimed graph regularity. No $`C^1`$ change of variables is required here.

## 5. Quantitative local translation estimate

There is a stronger estimate in each fixed gauge chart. With $`\alpha=2\beta`$, any compact subbox D and sufficiently small vector v satisfy
$$
              \int_D |A(y+v)-A(y)|\,dy\le C_D |v|^\alpha .                  \tag{N8}
$$
Indeed (N3) at scale $`h/2`$ bounds the mean absolute deviation of $`A_{ii}`$ from N over the middle interval of radius $`h/2`$ by $`C N\sqrt q`$. For small q use comparability as above, and for larger q use nonnegativity and the mean N. The integral of N on a compact box is uniformly bounded by line disintegration. By Cauchy–Schwarz and (N7),
$$
       \int_D \frac1h\int_{-h/2}^{h/2}
                  |A_{ii}(y+s e_i)-N(y)|\,ds\,dy\le C_D h^\alpha .
$$
For $`|r|\le h/4`$, compare both $`A_{ii}(y)`$ and $`A_{ii}(y+r e_i)`$ to $`N(y+u e_i)`$, averaging over $`|u|\le h/4`$. A change of variables and the buffered bound just proved give the $`L^1(D)`$ shift estimate for $`A_{ii}`$ along i. The proof works in any chosen base direction.

Here are details on mixed derivatives. Fix a smooth kernel k supported in the unit ball, $`k_\epsilon(y)=\epsilon^{-m}k(y/\epsilon)`$. For any fixed unit e,
$$
           \|D_e^3(\phi*k_\epsilon)\|_{L^1(D)}
                     \le C_{D,k,e}\epsilon^{\alpha-1}.
$$
In $`(D_e^2\phi)*(D_e k_\epsilon)`$, subtract on every line of the kernel parallel to e the value of $`D_e^2\phi`$ at the same transverse displacement and zero parallel displacement. The integral of the derivative on each line is zero. Use the directional shift estimate with the transverse displacement absorbed into the buffered box, and $`\|D_e k_\epsilon\|_1\le C/\epsilon`$. Polarization with finitely many directions bounds all mixed third derivatives in the same norm, for this or any other fixed such kernel. Now take k to have integral one and write $`\phi_\epsilon=\phi*k_\epsilon`$. Differentiating the convolution $`\int k(z)\phi(y-\epsilon z)\,dz`$ distributionally,
$$
   \partial_\epsilon D_{ij}\phi_\epsilon
           =-\sum_l D_{ijl}\big(\phi*(k_l)_\epsilon\big),\qquad
                   k_l(z)=z_l k(z).
$$
Integrate the mixed bound from zero to $`\epsilon`$, using $`A\in L^1_{\rm loc}`$ and convergence of the mollifications. This costs $`C\epsilon^\alpha`$. For $`\epsilon=|v|`$ the translation of the smoothed Hessian costs $`C|v|\epsilon^{\alpha-1}`$, proving (N8).

**Checks and boundaries.** The middle half in (N7) avoids a lower bound for a hinge kernel at the interval endpoints. The singular fraction itself is $`O(q)`$, whereas the full deviation estimate is $`O(\sqrt q)`$. The latter power suffices in (N4) because it is paired with an $`L^2`$ shift in (N6). An unconditional addition of $`h^2|\cdot|`$ only buys a dimension-dependent balance and loses the advantage of choosing the addition of size $`h^2 N`$ where N is large. The proof uses no inverse-moment hypothesis beyond the positivity from (H2). The bound (N8) concerns the gauge Hessian. Neither (N8) nor $`W^{2,1}`$ alone licenses equality of bodies from equality of Hessians on unrelated domains.

**Reproduction.** Apply (H4) to the uniform and two-atom shifts. Check (N2) on one hinge, then (N3) on the normalized first diagonal entry including the singular fraction. Symmetrize before estimating either term of (N6), sum (N7) before taking a limit, and use a mass-one kernel only in the last approximation step. These are analytic arguments without a machine-verification claim.

Inputs: Note [Rigidity](Rigidity.md).
