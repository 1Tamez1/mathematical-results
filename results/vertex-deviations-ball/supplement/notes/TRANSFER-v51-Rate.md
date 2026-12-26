# TRANSFER T51 · Local and global large deviations for the number of vertices in a solid ball

26 December 2026. A finite Poisson integral in one flat patch defines a common rate function for iid and Poisson samples in every fixed dimension. The pressure and its convex dual can be obtained before proving any differentiability of the limiting pressure. A deletion bound permits exact lattice counts. The concentration exponent agrees with the one conjectured by [Calka and Schreiber after Theorem 2](https://lmrs.univ-rouen.fr/sites/lmrs.univ-rouen.fr/files/styles/vertcontr.pdf#page=2). We make no priority claim.

## 1. Statements

Fix \(d\ge2\), let \(v_d\) be the volume of the unit d-ball and \(a_d=d v_d\) the area of its boundary sphere. Use uniform volume probability inside the ball. V counts vertices in a sample of N independent points, or in a Poisson sample of mean N with this position law. The empty sample has count zero. Write
\[
  m=d-1,\qquad p=(d+1)/(d-1),\qquad S=N^{2/(d+1)},\qquad
  T=S^{m/2}=N^{1/p}.
\]
For \(H\) large let \(L=H^3,\ h=10\sqrt H\). In the box \([0,L]^m\times(0,H)\) take a Poisson process with intensity \(dx\,dz/v_d\). For its sites \((x_i,z_i)\) let \(\Xi_H\) count those with \(x_i\in[h,L-h]^m\) satisfying for some \(u\in\mathbb R^m\)
\[
       z_i+\tfrac12|x_i-u|^2
             < \min\left(H,\min_{j\ne i}\{z_j+\tfrac12|x_j-u|^2\}\right).
\]
Use the empty minimum \(+\infty\). Define
\[
   \Lambda_H(\theta)=\frac{a_d}{L^m}\log E e^{\theta\Xi_H},
   \quad \Lambda(\theta)=\lim_{H\to\infty}\Lambda_H(\theta),\qquad
   I(x)=\sup_{\theta\in\mathbb R}\{\theta x-\Lambda(\theta)\}.
\]
Then \(\Lambda\) exists and is finite convex, and for either sample law
\[
   \lim_{N\to\infty}T^{-1}\log E e^{\theta V}=\Lambda(\theta),\qquad
   \sup_{|\theta|\le K}|\Lambda_H(\theta)-\Lambda(\theta)|
                      =O_{d,K}(1/\log H)                              \tag{1}
\]
for each finite K. The good convex rate function I is infinite on \(x\le0\), finite continuous on \(x>0\), with unique zero \(\mu_d>0\). Moreover
\[
 \begin{split}
   I(x)&\asymp_d x^{1-p}\qquad (x\downarrow0),\\
   I(x)&=p x\log x+O_d(x)\qquad (x\to\infty),\\
   \mu_d&=\lim_{N\to\infty} EV/T=\lim_{H\to\infty}\Lambda'_H(0).
 \end{split}                                                           \tag{2}
\]
On every compact subinterval of \(x>0\), \(\Lambda_H^*(x)=I(x)+O(1/\log H)\) with the same duality convention. For open G and closed F in \(\mathbb R\),
\[
 \begin{split}
   \liminf_N T^{-1}\log\Pr(V/T\in G)&\ge-\inf_{x\in G}I(x),\\
   \limsup_N T^{-1}\log\Pr(V/T\in F)&\le-\inf_{x\in F}I(x).
 \end{split}                                                           \tag{3}
\]
More precisely, uniformly when \(k/T\) belongs to a compact subinterval of \((0,\infty)\) and k is integral,
\[
           \boxed{\quad\log\Pr(V=k)=-T I(k/T)+o(T).\quad}                \tag{4}
\]
In particular for each fixed \(\epsilon>0\),
\[
 \lim_{N\to\infty}\frac1T\log\Pr\left(\left|\frac{V}{EV}-1\right|
                                                      >\epsilon\right)
  =-\min\{I(\mu_d(1-\epsilon)), I(\mu_d(1+\epsilon))\}\in(-\infty,0).
                                                                         \tag{5}
\]
Taking the logarithm of the negative log probability and dividing by \(\log N\) gives the limit \((d-1)/(d+1)\). A constant factor in the parametrization of Poisson intensity does not affect that exponent.

We use T50 (1), (4) and its locality statement, T12 (1) and (3), and T1 §2 label separation. All constants in geometric estimates below may depend on d. Statements (3) and (4) have logarithmic precision.

## 2. Turning a layer into independent patches

Retain from T50 the sites counted by \(V_H\), strictly exposed with plane height above \(1-H/S\). Use fixed H first and take \(N\to\infty\), in particular \(S>2H\). Partition all but a vanishing area of the sphere into Borel tiles of side L in coordinates scaled by \(\sqrt S\), up to a relative metric error \(o_N(1)\). Here and below interfaces may be assigned on either side since all site laws are diffuse.

For precision, radially project the faces of the cube \([-1,1]^d\) to obtain the charts, subdividing the parameter faces into boxes of comparable sides \(S^{-1/4}\). In each box take the differential of the projection at its center, express its image in an orthonormal tangent frame, translate and multiply by \(\sqrt S\). The image under this affine map is a parallelepiped of bounded aspect with sides comparable to \(S^{1/4}\). Keep whole axis-parallel cubes of side L inside it from a fixed grid. The fraction discarded in the boundary strips is \(O_d(L S^{-1/4})\). The projection has bounded second derivatives and uniformly bounded inverse differential in the face coordinates. Hence the chord distance times \(\sqrt S\) divided by coordinate distance is \(1+O_d(S^{-1/4})\) uniformly for distinct points of each box, by comparing the map to its center differential along the segment. The scaled area Jacobian is also \(1+O_d(S^{-1/4})\). This gives \((a_d+o(1))T/L^m\) tiles.

In each tile take the central cube \([h,L-h]^m\) in its translated coordinates. Let \(Y=Y_{N,H}\) count the retained sites in all such cores. Every core point has scaled chord distance at least \(h/2\) from outside its tile for sufficiently large N. Indeed a shortest spherical arc to the exterior first crosses a tile boundary and its chord length to that boundary is at least \((1-o(1))h/\sqrt S\). The chord is nondecreasing along a shortest arc. T50 gives locality within \(2\sqrt{2H}\), so for a core point one needs only its tile and only sites with depth \(z=S(1-|y|)<H\). In the Poisson law the resulting tile counts are independent.

Write \(w(x)\) for spherical direction with scaled chart coordinate x in this tile. The Poisson intensity in \((x,z)\) is
\[
       (1+o_N(1))(1-z/S)^m\,dx\,dz/v_d
\]
uniformly, since \(N=ST\). For a possible exposing normal \(w(u)\) the scaled gap to a site is
\[
   S\big(1-w(u)\cdot(1-z_i/S)w(x_i)\big)
      =z_i+(1-z_i/S)\tfrac S2|w(u)-w(x_i)|^2 .
\]
This tends uniformly to the flat expression in §1. Every candidate normal giving gap below H for a core site has coordinate in the tile by the same margin argument. Thus one may optimize over the fixed closed cube both here and in the flat formula. The probability of a tie at the strict feasibility threshold vanishes in the limit. In the flat law, holding all positions and all other depths fixed, this threshold for \(z_i\) is the maximum over the cube of the right side in the test of §1 minus \(|x_i-u|^2/2\), independent of \(z_i\). Conditional on the count the depths have continuous densities. The core boundaries also have zero probability. Uniform convergence of the gap functions, followed by bounded integration at each count and Poisson domination of the count tails with every exponential weight, now gives uniform convergence of the single-tile exponential moments. For the Poisson law this proves
\[
                \lim_{N\to\infty}T^{-1}\log E e^{\theta Y}
                       =\Lambda_H(\theta) .                            \tag{6}
\]
For iid points there is no such independence. Use the entire radial layer with depth below H. Its probability content is \(b=1-(1-H/S)^d=O_H(1/S)\). Conditional on its count n the two laws of the layer coincide. For \(n\le C T\), the ratio of the iid count probability to the Poisson one is
\[
        \frac{(N)_n}{N^n}(1-b)^{N-n}e^{Nb}
                     =\exp(O_{H,C}(T^2/N))=\exp(o(T)),
\]
using the falling factorial. Under both laws \(E e^{t n}\le \exp(Nb(e^t-1))\) for \(t\ge0\). The expectation of \(e^{|\theta|n}\) on \(n>C T\) is at most \(\exp((O_{H,\theta}(1)-C)T)\), by adding one to the exponent. Jensen gives \(E e^{\theta Y}\ge e^{-|\theta|Nb}\). Choosing C large proves (6) also for the iid sample.

## 3. Exponential approximation and the pressure

Write \(\Lambda_N^V,\Lambda_N^Y\) for the respective log moment generating functions divided by T, suppressing H in the latter. The discarded part of the layer outside the cores has count R with mean at most
\[
       T\big(C_d H^{3/2}/L+o_N(1)\big)
\]
by the area bound and the fraction \(O_d(h/L)\) removed from whole tiles. The count is binomial or Poisson. Since \(0\le V-Y\le D_H+R\), T50 (1) and Cauchy–Schwarz give for \(\lambda\ge0,\ H\ge C_d e^{2\lambda/p}\)
\[
 \begin{split}
 r_{N,H}(\lambda)&=T^{-1}\log E e^{\lambda(V-Y)}\\
 &\le C_d H^{-m/2} e^{-c_d H^{(d+1)/2}}
       +(e^{2\lambda}-1)(C_d H^{3/2}/L+o_N(1)).
 \end{split}                                                           \tag{7}
\]
In particular for each \(\delta>0\),
\[
 \lim_{H\to\infty}\limsup_{N\to\infty}
                T^{-1}\log\Pr(V-Y>\delta T)=-\infty                     \tag{8}
\]
by taking a fixed arbitrarily large \(\lambda\).

Both scaled log moments are uniformly bounded on compact real intervals by \(0\le Y\le V\), T50 (4) with one whole ball and Jensen, using \(EV\le\log E e^V\). Convexity on larger intervals gives uniform Lipschitz bounds on each compact interval. With \(0<\eta<1/2\), Hölder's inequality gives
\[
 \Lambda_N^V(\theta)\le
    (1-\eta)\Lambda_N^Y(\theta/(1-\eta))+\eta r_{N,H}(|\theta|/\eta)
\]
and the same inequality with V and Y interchanged. For \(|\theta|\le K\) choose \(\eta=8(1+K)/\log H\), H sufficiently large. The right side of (7) for \(\lambda=K/\eta\) is bounded as \(N\to\infty\), uniformly for such H since \(2\lambda\le\frac14\log H\). Hence
\[
 \limsup_{N\to\infty}\sup_{|\theta|\le K}
                |\Lambda_N^V(\theta)-\Lambda_H(\theta)|
                      \le C_{d,K}/\log H .
\]
Here (6) holds locally uniformly by the Lipschitz bounds. The triangle inequality gives the Cauchy criterion for the H limit and proves (1).

## 4. Geometric bounds at both ends

For all large integers j with \(j\le N\) one has
\[
   \left(\frac{cN}{j^p}\right)^j\exp\left(-\frac{CN}{j^{p-1}}\right)
     \le\Pr(V=j)\le
   \left(\frac{CN}{j^p}\right)^j\exp\left(-\frac{c(N-j)}{j^{p-1}}\right).
                                                                         \tag{9}
\]
The Poisson bounds hold also for \(j>N\) with \(N-j\) in the upper bound replaced by N for all j. The upper bounds apply from \(j=1\).

For the lower bound choose j directions by successively adding one farthest from the existing directions in chord distance. The minimum separation is at least \(c j^{-1/m}\) and the covering radius at most \(C j^{-1/m}\). The first follows by comparing area against a cover at the previous step, the second by packing at the last separation. Take disjoint boxes around these directions of chord radius \(c_1 j^{-1/m}\) and radial thickness \(c_2 j^{-2/m}\), reaching out to the sphere. With \(c_1\) small and then \(c_2\) sufficiently small, one site per box gives j strictly exposed sites by their own radial directions. Indeed distinct directions have dot product at most \(1-c_3j^{-2/m}\), and a negative dot product cannot obstruct exposure. By covering, the support function of the selected hull is everywhere at least \(1-C_1 j^{-2/m}\). It contains a concentric ball of this radius disjoint from the boxes, enlarging \(C_1\) if necessary. Each box has probability content at least \(c j^{-p}\). Require exactly one point in each and all others in the inner ball. In the iid model the gain from label assignments is \((N)_j\ge (N/e)^j\), by the geometric mean of the largest j factors of \(N!\). The remaining probability cost is at worst a factor \(\exp(-CN j^{-2/m})\). In the Poisson model the product of the mean box counts is multiplied by the probability of avoiding the complement of the inner ball for the remaining process, i.e. the exponential of minus N times the content of that complement. This proves the claimed lower bounds.

For any j-site hull the volume fraction U is at most \(1-c j^{-2/m}\). Indeed adjoin the origin and ignore at most half the sphere covered by caps of chord radius \(c_4 j^{-1/m}\) around all nonzero directions, with \(c_4\) small. Elsewhere the radial function is bounded by the support function, at most \(1-c j^{-2/m}\). Integrate in polar coordinates. The probability of convex position of a j-list is at most \((C/j^{p-1})^j\) by T12 (3) at N equal to j. T1 §2 label separation, identical in this dimension, multiplies that probability by \(\binom Nj E[U^{N-j}\mid\text{convex position}]\), taking \(0^0=1\). In the Poisson case summing over the other sites gives \(N^j E[e^{-N(1-U)}\mid\text{convex position}]/j!\) instead. These estimates prove (9).

In particular for sufficiently small fixed \(\delta>0\),
\[
    \limsup_N T^{-1}\log\Pr(V\le\delta T)\le-c\delta^{1-p}.
\]
Indeed at \(y=j/T\) the positive part of \(y\log(C/y^p)\) is bounded, whereas \(y^{1-p}\ge\delta^{1-p}\) in this range, and the empty Poisson sample costs \(e^{-N}\). Splitting the Laplace transform at \(\delta T\) and sending first \(\theta\to-\infty\) and then \(\delta\downarrow0\) gives \(\lim_{\theta\to-\infty}\Lambda(\theta)=-\infty\). At every fixed \(y>0\), taking \(j=\lfloor yT\rfloor\) in the lower bound yields a finite \(C_y\) with
\[
                        \Lambda(\theta)\ge \theta y-C_y
                                      \qquad(\theta\in\mathbb R).       \tag{10}
\]
## 5. From flat exponential tilts to a large deviation principle

The function I is convex lower semicontinuous and nonnegative. It is infinite on \(x\le0\) by the negative limit of \(\Lambda\) at \(-\infty\), and has compact level sets by the bounds obtained at \(\theta=\pm1\). On any compact subinterval \([a,b]\subset(0,\infty)\), (10) at \(y=a/2,2b\) gives a finite M such that at \(\theta=\pm M\)
\[
                     \theta x-\Lambda(\theta)<-1
                           \qquad(a\le x\le b).
\]
The same strict negativity holds for \(\Lambda_H\) for H large by (1). By concavity of the objectives, equal to zero at \(\theta=0\), both maxima are attained inside this interval of parameters and (1) gives the asserted error in the dual. In particular I is finite continuous on the positive half-line.

The upper bound in (3) follows by exponential Markov bounds. For any finite \(c<\inf_F I\), each \(x\in F\) admits a \(\theta\) with \(\theta y-\Lambda(\theta)>c\) in a neighborhood of x. Use finitely many such neighborhoods on a compact part of F with slightly smaller closed neighborhoods if needed. The remainder at large positive values has an arbitrarily large decay exponent by (1) at \(\theta=1\), and negative values are impossible. Taking c up to the infimum proves the bound, including infinite infima.

For the lower bound fix \(x>0\) and a small \(\delta>0\) with \((x-2\delta,x+2\delta)\subset G\). Fix large H. The finite Poisson integral has finite exponential moments of all real orders and \(\Lambda_H\) is differentiable. At a maximizer \(\theta_H\) of \(\theta x-\Lambda_H(\theta)\) one has \(|\theta_H|<M,\ \Lambda_H'(\theta_H)=x\), with M independent of H. Under the probability tilt by \(e^{\theta_H Y}\), (6) at \(\theta_H\) and at \(\theta_H\pm t\) gives exponential concentration of \(Y/T\) in the \(\delta\)-neighborhood of x, by choosing \(t>0\) sufficiently small for this H and using the derivative. Undoing the tilt gives
\[
  \liminf_N T^{-1}\log\Pr(|Y/T-x|<\delta)
                        \ge-\Lambda_H^*(x)-M\delta .
\]
By (8) the probability of \(V-Y>\delta T\) can be subtracted from this estimate without changing the lower exponent for all sufficiently large H. Let H grow, then let \(\delta\) decrease to zero and vary x. This proves (3) without assuming differentiability of \(\Lambda\).

There is at least one zero of I by (3) for the full line and compact level sets. For any \(\delta>0\), choose H sufficiently large so (8) has strictly negative upper exponent at \(\delta\). Equation (6) at and near zero gives a strictly negative upper exponent for \(|Y/T-\Lambda_H'(0)|>\delta\). All zeros of I must therefore lie within \(2\delta\) of \(\Lambda_H'(0)\) by the open-set lower bound for V. This proves uniqueness and convergence of \(\Lambda_H'(0)\). The unique zero \(\mu_d\) is positive. We obtain convergence of \(V/T\) to \(\mu_d\) in probability by (3) and in mean by the exponential bound at \(\theta=1\). Convexity, uniqueness and finiteness imply strict decrease on \((0,\mu_d)\) and strict increase on \((\mu_d,\infty)\). Thus (3) gives (5) by enclosing the moving thresholds between fixed neighboring ones and using continuity. When \(\epsilon\ge1\) the lower event is empty.

## 6. The individual lattice mass

Consider any \(k/T\to x>0\). The upper bound for the mass follows from (3) on arbitrarily small closed intervals about x. For the lower bound fix \(0<\delta<x/4\) and consider \(j/T\in(x+\delta,x+2\delta)\). Under iid sampling T12 (1) bounds each successive probability ratio from k to j by a constant \(C_x\ge1\) independent of \(\delta,N\) for N sufficiently large. Indeed throughout the comparison the count is at least \(x T/2\) and \(N/T^p=1\). The same ratio upper bound works for any fixed sample size at most \(2N\) when the larger count is feasible, increasing \(C_x\). If infeasible, the upper bound on the larger mass by \(C_x\) times the previous mass holds trivially. For Poisson sampling restrict the original sample size to at most \(2N\), then sum the inequalities over that size. The discarded probability is \(e^{-\Omega(N)}\). Consequently in either model
\[
 \Pr(V/T\in(x+\delta,x+2\delta))
              \le (2+\delta T) C_x^{3\delta T}\Pr(V=k)+e^{-\Omega(N)}
\]
for large N. The interval has finite rate by (3). Taking logs and a lower limit gives at least \(-I(x+3\delta/2)-3\delta\log C_x\) for the lower exponent of \(\Pr(V=k)\). Send \(\delta\downarrow0\). Compact uniformity in (4) follows by extracting a convergent subsequence of the count ratios from any proposed counterexample. Finally (9) at each fixed \(x=j/T+o(1)>0\) now bounds I between
\[
           p x\log x-Cx+c x^{1-p}
        \quad\text{and}\quad
           p x\log x+Cx+C x^{1-p}.
\]
This completes (2). The deletion argument uses an interval above the count even on the lower side of the mean. It needs no reverse estimate for consecutive masses and no local central limit theorem.
