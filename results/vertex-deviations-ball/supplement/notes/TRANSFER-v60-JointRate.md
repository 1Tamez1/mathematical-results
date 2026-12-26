# TRANSFER T60 · The joint rate of hull volume and prescribed vertices

26 December 2026. A single function of one positive variable determines the full joint rate and the typical volume at every fixed positive ratio of the vertex count to its mean scale. An exact radial comparison supplies the lower bounds even in a possible linear part of the rate. It also gives local estimates at the level of densities.

## 1. Statements

Use the solid unit ball in fixed dimension \(d\ge2\) with volume-uniform positions. Take N iid positions or a Poisson sample of mean N. Let V be the vertex count, U the volume fraction, setting both zero for an empty sample. Define
\[
           p=(d+1)/(d-1),\quad T=N^{1/p},\quad S=N/T,\qquad
           D=N(1-U),\qquad Y=D/T=S(1-U).
\]
Use the limiting vertex pressure \(\Lambda\) and rate \(I=\Lambda^*\) of T51. On \(x>0\) put \(t_x=I'(x)\), which exists by T59. Define
\[
 \begin{split}
 R(x)&=I(x)/x-p\log x,\\
 a(x)&=x^{p-1}\left(x-\Lambda(t_x)/p\right),\\
 H(z)&=\sup_{v>0}\{R(v)-z/v^p\}.
 \end{split}
\]
Then R is strictly decreasing with finite limit \(R_\infty\) at infinity, and a is strictly increasing, locally Lipschitz with locally Lipschitz inverse on its image. Its endpoint limits satisfy
\[
     0<a_-=\lim_{x\downarrow0}a(x)=\lim_{x\downarrow0}x^{p-1}I(x)
           <a_+=\lim_{x\to\infty}a(x)\le+\infty .                       \tag{1}
\]
With the value \(+\infty\) for \(x\le0\), define
\[
   \boxed{\quad J(x,y)=y+p x\log x+x H(y x^{p-1})\qquad(x>0).\quad}     \tag{2}
\]
This is a good convex rate function on \(\mathbb R^2\). It is infinite below \(y=a_- x^{1-p}\) and finite continuous above that boundary for \(x>0\). There is no assertion of finiteness at equality. For \(a_-<z<a_+\) the maximizing v for H is the unique solution \(a(v)=z\). If \(a_+<\infty\), then \(H(z)=R_\infty\) for \(z\ge a_+\).

Both input models satisfy the following statements at speed T.

* \((V/T,Y)\) has a large deviation principle with rate J.
* For every sequence \(k/T\to x>0\) of actual integer counts, the measures \(\Pr(V=k,Y\in dy)\) have the open-set lower and closed-set upper bounds with rate \(J(x,\cdot)\). Thus under \(V=k\) the conditional rate for Y is \(J(x,y)-I(x)\), with unique zero
\[
                y_*(x)=x^{1-p}a(x)=x-\Lambda(t_x)/p .                  \tag{3}
\]
In particular Y converges to that value with exponentially small probabilities outside every fixed neighborhood, and with all fixed positive moments.
* There is a specified version \(f_{N,k}(y)\) of the density of \(\Pr(V=k,Y\in dy)\) on \(0<y<S\) for \(k\ge d+1\). Uniformly for \((k/T,y)\) in compact subsets of \(x>0,\ y>a_- x^{1-p}\),
\[
         \boxed{\quad \log f_{N,k}(y)=-T J(k/T,y)+o(T).\quad}           \tag{4}
\]

Here the large deviation bounds have the convention of (3) in T51, with no normalization of the subprobability measures. Use T51 (1)–(4), (10), T59 (1), (4)–(6) and its last paragraph, CELL G167 (7) for iid labels, and the common radial disintegration of T1 §2 in dimension d. No tilt assumption at or above \(b=1\) and no smoothness assumption on the full limiting pressure are needed.

## 2. A prescribed-count transform and its derivative

For \(b<1,\ u=1-b,\ v=xu^{-1/p}\) define
\[
    G_x(b)=-x\log u-u^{1/p} I(v)
                            =-p x\log x-x R(v).
\]
For \(k/T\to x>0\) we claim
\[
      \lim_N T^{-1}\log E[{\bf1}_{V=k}\exp(bD)]=G_x(b).                \tag{5}
\]
In the Poisson law T59 (4) gives the left expectation exactly as \(u^{-k}\Pr_{{\rm P},Nu}(V=k)\), so (5) follows from T51 (4). In the iid model the vertex measure under that event has the same density ratio to the original Poisson vertex measure as in T59 (5), even after multiplication by \(\exp(bD)\). A lower bound follows by restricting to \(D\le A T\) and using that estimate. Indeed the Poisson contribution at larger D has exponent at most \(G_x(b')-A(b'-b)+o(1)\) for any \(b<b'<1\), negligible for fixed sufficiently large A by the Poisson result. The upper bound follows by conditioning the original Poisson model on the input count N, at a cost \(O(\sqrt N)\). This proves (5) and also works for \(b_N\to b<1\) by the compact uniformity of T51 (4), or by local convexity.

By T59, \(I'\) exists, is locally Lipschitz on the positive half-line and is the unique maximizer in the definition of I. Direct differentiation gives
\[
   G_x'(b)=x/u-\frac1p u^{1/p-1}\Lambda(t_v)
                                =x^{1-p}a(v),\qquad
   R'(v)=-p\,a(v)/v^{p+1}.                                             \tag{6}
\]
Moreover
\[
                 G_x(b)=\inf_t\{\Psi(t,b)-tx\}
\]
by T59 (1), with unique minimizer \(t=t_v+\log u\). On every compact b interval in \(b<1\) this minimizer stays in a compact interval and is locally Lipschitz. Strong convexity of \(\Psi\) on the containing compact rectangle implies strong convexity of \(G_x\) there. Indeed evaluate at the convex combination of the two minimizers for the interpolated b and bound the loss below by the strong convexity constant times the squared b difference with the standard interpolation factor. By (6), \(G_x'\) is also locally Lipschitz, since finite convex \(\Lambda\) is locally Lipschitz. This proves strict increase and both local Lipschitz assertions for a.

The limits \(a_\pm\) exist by monotonicity. For fixed x, \(G_x(b)/b\) as \(b\to-\infty\) tends to the limit of \(G_x'\) there by averaging. From \(I(v)\asymp v^{1-p}\) at zero in T51 this limit is positive and finite. Substitution of \(u=(x/v)^p\) gives exactly \(x^{1-p}\lim_{v\downarrow0} v^{p-1} I(v)\). This proves (1), including positivity of a. Now R is strictly decreasing by (6) and bounded near infinity by T51 (2). In particular
\[
          I(x)=p x\log x+R_\infty x+o(x)\qquad(x\to\infty).
\]
This argument yields existence of the linear coefficient without identifying it through the all-vertex probability.

## 3. Joint duality

The convex conjugate of \(\Psi\) over real t and \(b<1\) is
\[
             \sup_{b<1}\{b y-G_x(b)\}
                     = y+p x\log x+x H(y x^{p-1})
\]
for \(x>0\), by the preceding infimum and the substitution for u. For \(x\le0\) the conjugate is infinite already at \(b=0\) by T51. This proves lower semicontinuity and convexity of J. Finiteness of \(\Psi\) around zero gives compact level sets by choosing a small positive and negative parameter on each coordinate axis. The endpoint in (1) shows \(R(v)-z/v^p\to+\infty\) as \(v\downarrow0\) for \(z<a_-\), and the reverse infinite limit for \(z>a_-\). The derivative in v of that expression has the sign of \(z-a(v)\). This proves the maximizer claims and finiteness above the boundary. Since H is a finite convex function on \(z>a_-\), the corresponding J is continuous there. At \(b=0\), \(-G_x(0)=I(x)\), so the conditional rate is nonnegative, with equality precisely at \(y=G_x'(0)\) by differentiability. This proves (3).
## 4. A radial inequality and the possibly linear upper part

For \(k\ge d+1\) let \(P_k\) be the all-vertex probability of k iid positions and \(Q_k\) their law conditioned on this event. Set \(s=\max_i |X_i|^d\), and let W denote the volume fraction of the hull after dividing all the positions by \(s^{1/d}\). As in T1 §2, the radial dth powers are independent uniforms before conditioning, so given the maximum and its index the others divided by the maximum are independent uniforms. The all-vertex event is invariant under common scaling. Thus s with density \(k s^{k-1}\) and W are independent under \(Q_k\), and the original volume fraction is \(s W\). Write
\[
        L_k(u)=E_{Q_k}[W^{-k}{\bf1}_{W\ge u}],\qquad 0<u<1 .
\]
This notation is local to this proof. With \(u_y=1-y/S\) choose the following density versions by label separation and T59 (4),
\[
 \begin{split}
 f^{\rm i}_{N,k}(y)&=\frac{k}{S}\binom Nk P_k\,u_y^{N-1} L_k(u_y),\\
 f^{\rm P}_{N,k}(y)&=\frac{k}{S}\frac{N^k}{k!}P_k
                     e^{-Ty} u_y^{k-1} L_k(u_y).
 \end{split}                                                           \tag{7}
\]
Use the iid expression only when \(k\le N\), with density zero otherwise. For \(k\ge d+1\) the selected hull has positive volume almost surely and these densities exhaust the joint mass at k. The same \(L_k(u_y)\) is nondecreasing in y. For \(k/T\) bounded above and \(0<y\le y'\le B\) with B fixed, this gives in both models
\[
          f_{N,k}(y')\ge
             f_{N,k}(y)\exp(-(1+O_B(1/S))T(y'-y)),                    \tag{8}
\]
where the constant can also depend on the bound for \(k/T\). Indeed the absolute negative log derivative of the iid prefactor is \((N-1)/(S u_y)\) and that of the Poisson one is \(T+(k-1)/(S u_y)\). This inequality also holds when the earlier density vanishes.

Now fix \(k/T\to x>0\). For any \(y=G_x'(b)\), finite \(b<1\), tilt the joint measure at k by \(\exp(b T Y)\) and normalize. By (5) at b and at \(b\pm h\), differentiability of \(G_x\) implies exponentially small probabilities for \(|Y-y|\ge\delta\) under this law at each fixed \(\delta>0\). Indeed use the two Markov bounds with h sufficiently small. Undo the tilt in this interval for the original joint measure. The lower exponent is at least \(G_x(b)-b y-|b|\delta=-J(x,y)-|b|\delta\). Thus every open set containing such a y has lower exponent at least \(-J(x,y)\).

The derivative range is \(x^{1-p}(a_-,a_+)\). If \(a_+<\infty\), take any \(y\ge y_+=x^{1-p}a_+\) and compare to \(y_0<y_+\) in that range. Translate a small open interval about \(y_0\) by \(y-y_0\) to lie inside the target open set about y. Integrating (8) gives a lower exponent at least
\[
                         -J(x,y_0)-(y-y_0).
\]
Let \(y_0\uparrow y_+\) and use continuity there and \(J(x,y)=J(x,y_+)+y-y_+\) from §3. This proves the claimed lower bound without any steepness assumption at \(b=1\). If \(J(x,x^{1-p}a_-)\) is finite, approach that endpoint from above using continuity from within the finite interval, which follows from convexity and lower semicontinuity. Otherwise no lower estimate is needed there. This proves the full open-set lower bound for the joint measure at prescribed k.

## 5. Upper bounds and densities

For closed sets in the volume variable, (5) and the representation in §3 give the upper bound by exponential Markov estimates, a finite cover on compact intervals and exponential tightness. Explicitly at any point with rate greater than a finite c use a parameter b for which \(b y-G_x(b)>c\), retaining a strict gap on a small neighborhood. Use a fixed \(0<b<1\) at infinity and nonnegativity of Y at the other end. This proves the upper bound for a prescribed sequence. Dividing by the mass of k from T51 (4) gives the conditional statements. Uniqueness of the minimizing value and compact level sets imply exponential concentration there. All positive moments converge because (5) at fixed positive b gives an exponentially decaying upper bound \(\exp(T(C-b y))\) for the conditional upper tail.

The same upper-bound argument in two dimensions uses T59 (1) at \((t,b)\) in place of (5). For the joint open-set lower bound simply choose \(k=\lfloor xT\rfloor\) and a small volume interval inside an open rectangle about \((x,y)\), using §4. This proves the asserted joint large deviation principle.

Finally suppose \(k/T\to x>0,\ y_N\to y>x^{1-p}a_-\). Take \(\delta>0\) small. By (8) the joint mass of \([y_N,y_N+\delta]\) is at least \(\delta f_{N,k}(y_N)e^{-(1+o(1))T\delta}\), whereas the mass of \([y_N-\delta,y_N]\) is at most \(\delta f_{N,k}(y_N)e^{(1+o(1))T\delta}\). Enclose the former interval in \([y-2\delta,y+2\delta]\) and take a fixed open interval inside the latter, for instance \((y-3\delta/4,y-\delta/2)\), for all large N. Apply the closed and open bounds just proved and let \(\delta\downarrow0\). This gives (4) along every such sequence by continuity of J in the interior, hence uniformly on each indicated compact set. The result is a logarithmic density estimate and does not specify a prefactor at the boundary.
