# TRANSFER T54 · Prescribing the input count and protecting the vertex lattice

26 December 2026. A uniform complex extraction of a prescribed sample size is combined with real geometric switches. The switches change the number of vertices by one while the input count is unchanged.

## 1. Statement

In the solid unit ball in fixed dimension \(d\ge2\) take uniform volume probability and let V be the vertex count. Use either a Poisson sample of mean N or N iid points, N integral in the latter case. Write \(p=(d+1)/(d-1),\ T=N^{1/p},\ S=N/T\). Let \(F_N(z,w)\) be the Poisson logarithm with intensity multiplied by \(e^w\) as in T52. Let \(K(z)=\log E e^{zV}\) for the model being used. Let \(\Lambda\) be the limiting pressure in T51.

For all sufficiently large N there is a fixed \(\delta>0\) such that K is holomorphic on \(|z|\le\delta\), using the branch through zero, and \(|K(z)|\le C T\). Moreover \(\Lambda\) extends holomorphically around zero, with \(\Lambda''(0)>0\), and on smaller fixed disks, with all fixed derivatives,
\[
      T^{-1}F_N(z,w)\longrightarrow e^{w/p}\Lambda(z),\qquad
      T^{-1}K(z)\longrightarrow\Lambda(z).                             \tag{1}
\]
Uniformly for real \(|t|\le\delta\), decreasing \(\delta\) if necessary, the probability tilt by \(e^{tV}\) in either model satisfies
\[
 cT\le K''(t)\le CT,\qquad
         |E_t e^{i\theta V}|
                 \le e^{-c T\sin^2(\theta/2)}+ e^{-c T}
                              \qquad(\theta\in\mathbb R).              \tag{2}
\]
Here \(E_t\) denotes the real vertex tilt with unchanged sampling convention, distinct from the notation for a change in Poisson activity in T52.

For the iid case set
\[
 A(z,w)=N(e^w-1-w)+F_N(z,w),\qquad A_w(z,w_z)=0,\quad |w_z|\le C T/N.
\]
There is a unique such small solution, holomorphic with \(w_0=0\). Put \(D=A_{ww}(z,w_z)\), and let \(A_j\) be the jth partial derivative in w at the saddle. Thus \(D=N+O(T)\). Uniformly for small complex z,
\[
            K(z)=A(z,w_z)-\tfrac12\log(D/N)+O(1/N).                   \tag{3}
\]
To reach \(O_J(N^{-J})\) for any fixed integer \(J\ge1\), add
\[
         \log\left(1+\sum_{q=1}^{J-1} C_q(z)\right)
           -\log\left(1+\sum_{q=1}^{J-1} C_q(0)\right),                \tag{4}
\]
where
\[
 C_q(z)=\sum_{\sum_{j\ge3}(j-2)n_j=2q}
          \frac{(-1)^{l/2}(l-1)!!}{D^{l/2}}
              \prod_{j\ge3}\frac{(A_j/j!)^{n_j}}{n_j!},\qquad
                 l=\sum_{j\ge3} j n_j .
\]
The sums use nonnegative integers. Each has \(l\) even and \(C_q=O_q(N^{-q})\). These estimates also hold with fixed z derivatives on smaller disks. In particular
\[
             K(z)=F_N(z,0)-\frac{F_{N,w}(z,0)^2}{2N}
                            +O(T^3/N^2+T/N).                           \tag{5}
\]
The correction may have order one already in dimension three. Inputs are T52 (1) including the joint transform, and T51 (1) for the real pressure limit.

## 2. Analytic extraction of the fixed input

For real z,w near zero the Poisson model at mean \(N e^w\) gives the first limit in (1) on real arguments by T51, including the factor \(e^{w/p}\) from rescaling T. The bounds in T52 give normal convergence on smaller complex disks. Explicitly one may extract subsequences of the uniformly bounded Taylor coefficients by Cauchy's inequalities, obtaining locally uniform limits. Two such analytic limits agree on real rectangles and hence everywhere by the one-variable identity theorem successively in the two coordinates. This proves the first assertion of (1) and the Poisson assertion for K.

All fixed derivatives of \(F_N\) are \(O(T)\) on smaller disks. The saddle equation is
\[
               w=\log(1-F_{N,w}(z,w)/N)
\]
using the branch near one. The right side maps a fixed small disk in w to a disk of radius \(O(T/N)\) with derivative \(O(T/N)\), uniformly for z in a fixed small disk. Iteration proves existence, uniqueness there and analytic dependence. Since \(F_N(0,w)=0\), one has \(w_0=0\). In particular \(D=N+O(T)\).

Let \(E_{\rm P}\) denote expectation at the original Poisson mean N and M its total count. Put
\[
         Q(z,v)= e^{-Nv} E_{\rm P}\exp(zV+v M).
\]
On small disks \(Q(z,v)=\exp A(z,v)\). Integrating \(Q(z,w_z+i\phi)\) against \(d\phi/(2\pi)\) over \([-\pi,\pi]\) gives \(E_{\rm P} [e^{zV}{\bf1}_{M=N}]\) by absolute convergence. Division by that integral at \(z=0\) gives the iid transform.

We first control the remote arcs, uniformly for complex z. For \(a=\Re w_z\) consider the real Poisson law with mean \(Ne^a\). With probability at least \(1-e^{-cN}\) the points outside the concentric half ball have a hull containing the half ball. Indeed choose a fixed fine net of directions and require a point in each cap of height \(1/8\) in these directions. The support function is 1-Lipschitz and every cap has fixed positive mass. Denote the exterior event of containment by G. On G the vertex count depends only on the exterior, and the interior count is independent Poisson of mean \(Ne^a 2^{-d}\). The factor in the characteristic function of the interior therefore has modulus
\[
           \exp\{-Ne^a 2^{-d}(1-\cos(\phi+\Im w_z))\}.
\]
The integral of \(e^{|z| V}\) under the real law is at most \(e^{CT}\) by T52. The expectation on \(G^c\) is at most \(e^{CT-cN}\) by Cauchy–Schwarz and T52 at \(2|z|\), shrinking the z disk. Returning to Q costs \(e^{N(e^a-1-a)}=\exp(O(T^2/N))\). It follows that for each fixed small \(\phi_0>0\),
\[
         \sup_{\phi_0\le|\phi|\le\pi}
           |Q(z,w_z+i\phi)/\exp A(z,w_z)|\le e^{-c_{\phi_0}N},
\]
since \(A(z,w_z)=O(T)\) and \(T=o(N)\). Exterior containment was used before the complex integration. No separate conditioning on the total input is used for this bound.

For \(|\phi|\le\phi_0\) expand at \(w_z\). The linear term vanishes, the quadratic term is \(-D\phi^2/2\), and the rest has modulus at most \(CN|\phi|^3\). Take \(\phi_0\) sufficiently small in the domain of the analytic estimate. The modulus of the ratio is at most \(e^{-cN\phi^2}\). The integral consequently equals
\[
         \frac{\exp A(z,w_z)}{\sqrt{2\pi D}}
            \left(1+\sum_{q=1}^{J-1} C_q(z)+O_J(N^{-J})\right)         \tag{6}
\]
with the square root near \(\sqrt N\). Here is a justification of arbitrary fixed order. Set \(y=\sqrt N\phi\). Restrict first to \(|y|\le\log N\), with the rest smaller than every inverse power. After keeping the quadratic Gaussian, the higher exponent is
\[
           \sum_{j\ge3} (A_j/N)(iy)^j N^{-(j-2)/2}/j! .
\]
Insert a complex variable v in place of \(N^{-1/2}\). The exponential of this series is uniformly bounded for \(|v|\le c(1+|y|)^{-3}\) by the Cauchy bounds for A on a fixed disk. Its Taylor polynomial through degree \(2J-1\) thus has remainder \(O_J(N^{-J}(1+|y|)^{6J})\) on the restricted range. Integrate with the Gaussian, extend the finite terms to the real line, and use vanishing of the odd terms. The even Gaussian moment of degree l divided by the zeroth is \((l-1)!!(N/D)^{l/2}\), also for complex \(D/N\) near one by analytic continuation. This yields exactly (6).

At \(z=0\) the same formula has \(A=0,\ D=N\). Dividing proves nonvanishing of the iid transform and (3)–(4) with analytic error. It gives the bound on K and the iid convergence in (1) since \(A(z,w_z)=F_N(z,0)+O(T^2/N)\). Finally \(w_z=-F_{N,w}(z,0)/N+O(T^2/N^2)\). Expanding A to the quadratic Poisson term with the linear contribution of \(F_N\) gives (5) after including \(O(T/N)\) for the logarithmic factor and remainder.
## 3. A one-vertex switch preserving the input size

In the coordinates at a pole
\[
           y=(x/\sqrt S,1-b/S),\qquad 2b\ge |x|^2+b^2/S,
\]
use a cap \(b\le B\) for B a sufficiently large fixed constant. Write \(m=d-1\). Choose \(u_0,\ldots,u_m\) the vertices of a regular simplex centered at zero in \(\mathbb R^m\) with unit circumradius. Use small disjoint boxes around
\[
       (u_i,1)\quad(0\le i\le m),\qquad (0,4),\qquad
                   (0,1/5),\quad (0,2).
\]
Call them the ring boxes, the deep box, and the high and low boxes. Take equal volumes for the last two. For sufficiently small fixed boxes and sufficiently large S these are all strictly in the ball. A cap is active when it contains one point per ring box, one in the deep box, one in the union of high and low boxes and no others. We show that switching the last point between the low and high boxes increases the vertex count by exactly one, with all other vertex statuses unchanged for any exterior configuration.

At the nominal positions the low point is interior to the simplex formed by the ring and deep point, and remains so by continuity. The high point is strictly exposed in the pole direction. All ring points are strictly exposed in both choices by normals proportional to \((2u_i/\sqrt S,1)\). Indeed the minimized quantity is \(b-2u_i\cdot x\), equal to \(-1\) at its ring center and strictly larger at all other prescribed centers. Points outside the cap have \(b>B,\ |x|\le\sqrt{2b}\), and \(b-2\sqrt{2b}\) is large for B large. These strict inequalities persist in the boxes.

To check that inserting the high point cannot remove any other vertex, suppose a unit normal n gives the high point at least the value on every ring point. Write H for this high point and \(r_i\) for the ring points, with subscripts x,b referring to the coordinates above. The comparisons imply
\[
           \sqrt S\, n'\cdot(r_{i,x}-H_x)
                                 \le n_d(r_{i,b}-H_b) .
\]
The convex hull of \(r_{i,x}-H_x\) contains a fixed neighborhood of zero and the differences on the right in parentheses are positive, bounded above and away from zero. Thus \(n_d>0\) and \(v=\sqrt S n'/n_d\) has bounded norm \(C_d\). For all such slopes the deep point has \(b-v\cdot x\) strictly above the minimum among the ring sites, by the centered simplex and small perturbations. Every exterior point has \(b-v\cdot x\ge b-C_d\sqrt{2b}\), larger than that same minimum by fixing B sufficiently large. The constants for the slope bound were chosen using only the ring and high boxes. It follows that if the high point ties or beats the old maximum, every maximizer among the other sites after removal of the low point is a ring point. Any old vertex outside the ring has a strictly exposing normal and keeps it. The ring points themselves remain exposed as already proved. The low point was interior, and adding a point cannot make an old nonvertex into a vertex. This proves the switch assertion, including simultaneous use of disjoint active caps.

One can pack at least \(cT\) disjoint caps of this fixed height \(B/S\). Take a maximal family of directions of chord separation \(3\sqrt{2B/S}\) and use covering for the lower bound. On a Poisson sample the states of the caps are independent, with activation probability bounded below by a positive constant. This follows from the volume Jacobian \(1/N\) in the displayed coordinates, the fixed positive volumes of the boxes, and the bound \(|x|\le\sqrt{2B}\) in the cap. The probability of fewer than \(c_1T\) active caps is at most \(e^{-c_2T}\) for small positive \(c_1,c_2\), by the exponential Markov bound on the negative of their count. In the iid model condition the Poisson sample on \(M=N\). The cost of this conditioning is at most \(C\sqrt N\) by (6) at zero, absorbed into the exponential bound since \(T\) is a positive power of N.

Reveal the active states and all positions except those of the high or low choices of active caps, keeping their union counts equal to one. In either model those choices are independent fair Bernoulli variables before tilt, by disjoint Poisson restrictions and the fact that their outcomes do not change M. The vertex count is a revealed baseline plus the sum of the Bernoulli variables, since exact positions within their two boxes do not affect the increments. In particular at zero tilt the total variance is at least cT by conditioning. With (1) this proves \(\Lambda''(0)>0\) and the variance bounds in (2) for small real t.

Under the real tilt the conditional choices remain independent with probability of choosing the high box equal to \(e^t/(1+e^t)\) for each Bernoulli. Also the probability of fewer than \(c_1T\) active caps is still \(e^{-\Omega(T)}\). Indeed the untilted bound and Cauchy–Schwarz give at most
\[
       \Pr(\text{few active caps})^{1/2}
                             \exp(K(2t)/2-K(t)),
\]
using the original probability in this display. The extra exponent is \(O(t^2 T)\) on a smaller interval by the analytic estimates. Each conditional characteristic function of a switch has modulus at most \(\exp(-c\sin^2(\theta/2))\) for real t in that interval. Multiplying and taking expectations proves (2). The bound concerns the unconditioned vertex tilt in the selected input model. No independence of spatial regions under the iid law was assumed.
