# Note LatticeLocal. Local pressure for all lattice polytopes

This is a local counting result for lattice vertex sets of arbitrary polytopes, with no central symmetry or zonotope constraint. It supplies the common constant needed for comparison with the enclosed affine-area law. The local paraboloid, support tests and separated tiling are adapted from Note [Local](Local.md) (L2)–(L3). That file treats continuous labelled volume. Its replication map need not preserve a lattice. Here we count unlabelled sets and use equidistribution of rescaled lattices in both directions of the proof.

## 1. Statement

Let $`d\ge2,\ m=d-1,\ b=m/(d+1),\ \tau=db`$. Write $`D=(-1/2,1/2)^m`$, $`Q(x)=|x|^2/2`$. Let $`X_d`$ be the space of unimodular lattices with invariant probability $`\omega`$. A lattice of mesh parameter $`N>0`$ is
$$
                        \mathcal L=a+N^{-1}\Lambda ,
                    \qquad \Lambda\in X_d,\quad a\in\mathbb R^d .
$$
N may be real. For $`0<\eta<1`$ count finite subsets S of $`\mathcal L`$ such that at every $`(x,z)\in S`$
$$
 \begin{split}
   &x\in D,\quad |z-Q(x)|<\eta^2,\\
   &\exists g\in\mathbb R^m,\quad |g-x|<\eta,\qquad
       w-z>g\cdot(y-x)\quad ((y,w)\in S,\ (y,w)\ne(x,z)).
 \end{split}                                                               \tag{P1}
$$
Include the empty set and give S weight $`\exp(\lambda\,\# S)`$ for any fixed $`\lambda\in\mathbb R`$. Let $`F_\eta(N,\Lambda,a)`$ be the log of this sum divided by $`N^\tau`$, suppressing $`\lambda`$. At zero activity parameter this is the normalized log count. All listed points are strict vertices.

**Theorem.** There is a finite positive $`\mathfrak p_d(\lambda)`$ such that for every nonempty compact $`\mathcal C\subset X_d`$,
$$
 \begin{split}
  \lim_{\eta\downarrow0}\liminf_{N\to\infty}
       \inf_{\Lambda\in\mathcal C,\ a\in\mathbb R^d} F_\eta(N,\Lambda,a)
   &=\mathfrak p_d(\lambda)\\
   &=\lim_{\eta\downarrow0}\limsup_{N\to\infty}
       \sup_{\Lambda\in\mathcal C,\ a\in\mathbb R^d} F_\eta(N,\Lambda,a).
 \end{split}                                                               \tag{P2}
$$
At every fixed tolerance the inner lower limit is at least this constant. The function of $`\lambda`$ is convex, nondecreasing and globally Lipschitz. No fixed-tolerance upper by $`\mathfrak p_d`$, nor a uniform estimate on the whole noncompact space of lattices, is asserted.

## 2. Two external inputs and the exact scaling

**Counting bound.** For any fixed bounded full-dimensional convex region B of positive volume V, consider all finite subsets of $`\mathcal L\cap B`$ in convex position. Their weighted log count, divided by $`N^\tau`$, has limsup at most
$$
                              C_{d,\lambda} V^b .                          \tag{P3}
$$
This holds uniformly for the compact lattice set and all shifts. The **constant** is independent of the compact set and the shape of the fixed region. The threshold N may depend on both.

To verify this, take the lattice to $`\mathbb Z^d`$ by an affine map of determinant magnitude $`N^d`$. There are $`O_{B,\mathcal C}(N^d)`$ sites by the uniform shortest-vector bound, and for all large N the region contains an affinely spanning set by the uniform covering-radius bound. These uniform bounds follow from finitely many local basis neighborhoods on a compact lattice set. A full-dimensional lattice polytope here has volume at most $`N^d V`$ in integer coordinates, in multiples of $`1/d!`$ by triangulation. By [Bárány–Vershik (1992), Theorem 1](https://www.renyi.hu/~barany/cikkek/52.pdf#page=1), the log number of affine lattice equivalence classes of a fixed positive volume W is at most $`C_d W^b`$ up to an additive constant. See also [Bárány, Lemmas 14.2–14.3](https://www.renyi.hu/~barany/cikkek/113.pdf#page=22). Sum over the polynomial number of volumes and place each class by the images of one fixed affine basis of its vertices. This costs a polynomial in the number of sites. Each thin nonempty set in convex position extends to a full-dimensional one by adding at most d sites successively outside its affine span, forming pyramids. Recover the old set by deleting those sites, another polynomial cost. Thus (P3) holds at $`\lambda=0`$. Since all subsets of a vertex set are themselves in convex position, the largest cardinality is at most the unweighted log count divided by $`\log 2`$. This proves (P3) for all weights, and the same bound on cardinalities controls the Lipschitz constant below.

**Equidistribution.** For $`t>0`$, $`x\in\mathbb R^m`$ put
$$
 B_t=\operatorname{diag}(t^{1/d}I_m,t^{-m/d}),\qquad
 S_x(y,w)=(y,w-x\cdot y).
$$
For every $`\omega`$-continuity set E in $`X_d`$,
$$
               \int_D 1_E(B_t S_x\Lambda)\,dx\ \longrightarrow\ \omega(E)
          \quad(t\downarrow0),                                             \tag{P4}
$$
uniformly on compact sets of initial $`\Lambda`$. This is precisely the expanding horospherical equidistribution in [Kleinbock–Margulis, Theorem 1.1 and §1](https://arxiv.org/pdf/math/0702433#page=2). Move the last coordinate to the first, use their block sizes $`1,m`$, parameter $`(m/d)\log(1/t)`$, and row variable $`-x^T`$. The coordinate permutation preserves the lattice space and its probability, including by conjugation for an odd permutation. Approximate the base indicator in $`L^1`$ and compact continuous tests by smooth tests. The resulting convergence against compact continuous tests to a probability gives weak convergence, hence (P4). Uniformity follows by applying it along any contradicting sequence with initial lattices in the compact set. We will only need finitely many fixed continuity sets for each application. No equidistribution on a fixed grid of centers is invoked.

**Child map.** For a tile of side t centered at x use
$$
       (y,w)\longmapsto
          (x+t y,\ Q(x)+t x\cdot y+t^2 w).
$$
It scales height error by $`t^2`$ and sends a slope g to $`x+tg`$. Its inverse takes $`\mathcal L`$ to a translated lattice of mesh parameter M and state $`\Lambda'`$, where
$$
     M=N t^{(d+1)/d},\qquad
     \Lambda'=B_t S_x\Lambda,\qquad M^\tau=N^\tau t^m .                     \tag{P5}
$$
Indeed the inverse linear map is $`\operatorname{diag}(t^{-1}I_m,t^{-2}) S_x`$. The last identity in (P5) converts sums of child log counts directly to normalized base volume. It is the discrete source of the affine-area power.

## 3. Finite comparison of lattice states

Fix $`0<\epsilon<1/8`$ and $`0<\delta<1/4`$. Choose disjoint relatively compact Borel continuity sets $`E_1,\ldots,E_J\subset X_d`$ of total measure above $`1-\delta`$, small enough that for any two lattice states in one set there is a linear map A of determinant one taking the first to the second and satisfying $`\|A-I\|\le c_d\epsilon^2`$. Such sets follow from the local basis charts on the lattice space, inner regularity, and a finite cover by small balls with null boundaries followed by successive differences. The constant $`c_d`$ here can be taken arbitrarily small. Let $`E_0`$ be the remainder, and $`\omega_j=\omega(E_j)`$.

For each $`j>0`$ and M write
$$
         w_j(M)=\sup_{\Lambda'\in E_j,\ a'\in\mathbb R^d}
                                  F_\epsilon(M,\Lambda',a').
$$
All these quantities eventually lie between zero and a common $`C=C(d,\lambda)`$ by (P3) in a fixed containing box. Ignore empty cells. For any state $`\Lambda''\in E_j`$ and **any** shifted lattice of this state and mesh M, the normalized log sum with base $`(1+\epsilon)D`$ and tolerance $`2\epsilon`$ is at least $`w_j(M)`$ for all sufficiently large M.

Indeed apply A to the source lattice, then translate by a vector of norm at most $`C_{\cup\overline E_j}/M`$ to reach the given target shift, by the covering radius. This same invertible affine map transfers every source set injectively and preserves weights. In a bounded box point displacement is $`O_d(c_d\epsilon^2)+O_{\cup\overline E_j}(1/M)`$. The normal $`(g,-1)`$ transforms by $`A^{-T}`$, with last component still negative. After normalizing it back to $`-1`$, the slope change is $`O_d(c_d\epsilon^2)`$ because the source slopes are bounded. The inequalities against all other points remain strict since the map is affine. Lipschitz continuity of Q on this enlarged box, first choosing $`c_d`$ small and then M large, gives the enlarged height and slope tolerances and the enlarged base. This comparison does not require perturbing vertices individually or a common lower bound on their pairwise margins.

## 4. Upper count, with t fixed before N

Let $`U`$ denote the upper iterated limit in (P2) for an arbitrary compact initial set. With a fixed $`0<t<1/4`$ and parent tolerance $`\eta\le t\epsilon`$, partition the base by cubes of side t with a common shifted grid of centers. For almost every shift the finitely many candidate parent points all avoid grid faces. Keep the entire cubes that meet D, using them also for boundary cells. By (P5), restriction of a parent set to one child is a subset allowed by (P1) at tolerance $`\epsilon`$. Forgetting cross-cell constraints only increases the sum of weights, since the restrictions determine the parent and weights multiply. Thus the normalized log sum is at most $`t^m`$ times the sum over centers of the following scores:
$$
    s_M(B_tS_x\Lambda),\qquad
       s_M=\sum_{j=1}^J w_j(M)1_{E_j}+C\,1_{E_0}.
$$
The bound at $`E_0`$ holds for all sufficiently large N **at this t**, by (P3) on the compact image of the initial set times $`\overline{2D}`$ under the child map. We use a universal C by enlarging it once in §3. It need not bound arbitrary lattices at a fixed mesh.

Average this inequality over a uniform shift in a grid cell. For each integrable score the integral of the sum over a randomly translated grid of spacing t is $`t^{-m}`$ times its spatial integral. This is simply partitioning $`\mathbb R^m`$ into translates of the shift cell. Our bound becomes
$$
                   F_\eta(N,\Lambda,a)
            \le\int_{(1+t)D}s_M(B_tS_x\Lambda)\,dx .
$$
The exterior strip costs $`O_d(Ct)`$. On D the error replacing the integral by $`\sum_{j>0}\omega_j w_j(M)+C\omega_0`$ is $`o_{t\downarrow0}(1)`$ **uniformly for the varying bounded scores**. This follows by (P4) on the single finite partition fixed by $`\epsilon,\delta`$. Take N large first at fixed t, then use $`\eta\downarrow0`$ and $`t\downarrow0`$. Thus
$$
              U\le A_{\epsilon,\delta}+C\delta,\qquad
              A_{\epsilon,\delta}:=\limsup_{M\to\infty}
                                      \sum_{j>0}\omega_j w_j(M).           \tag{P6}
$$
The limsup in M is over real values. The upper argument alone also applies to a subsequence of integer N.

## 5. Lower count, with M fixed before N

Let L denote the lower iterated limit for any nonempty compact initial set, possibly different. Fix M sufficiently large for all the comparisons on $`E_j,\ j>0`$. Put $`t=(M/N)^{d/(d+1)}\to0`$ and use child bases $`x+t(1+\epsilon)D`$ with centers on a shifted grid of spacing $`l=t(1+9\epsilon)`$, keeping only bases contained in D. Fill children with state in $`E_j,\ j>0`$, using the enlarged families of §3, and leave all other children empty. Each filled family has log sum at least $`M^\tau w_j(M)`$. In the parent the slope error is below $`2t\epsilon`$, height error below $`4t^2\epsilon^2`$. These satisfy any fixed parent tolerance eventually. Between distinct filled children the projected distance h is at least $`8t\epsilon`$. Every chosen supporting-plane gap to a point of another child is at least
$$
                     h^2/2-2t\epsilon h-8t^2\epsilon^2>0 .
$$
The lower construction therefore produces allowed unions with distinct choices giving distinct sets. The weight multiplies, including empty choices. This step uses both the position and the slope requirements in (P1).

The resulting log lower bound holds for every grid shift, so it holds after averaging. By (P5) the normalized lower bound is
$$
 (1+9\epsilon)^{-m}
       \int_{(1-t(1+\epsilon))D}\sum_{j>0} w_j(M)1_{E_j}(B_t S_x\Lambda)\,dx .
$$
The missing strip is negligible. Apply (P4) at this fixed M, uniformly in the initial compact set. This holds for every fixed positive parent tolerance, hence after taking its limit to zero. Now let M run through a sequence realizing the limsup in (P6), obtaining
$$
                     L\ge(1+9\epsilon)^{-m} A_{\epsilon,\delta}.           \tag{P7}
$$
No lower comparison is needed in the cusp $`E_0`$. Combining (P6)–(P7), $`U\le(1+9\epsilon)^m L+C\delta`$. Send both parameters to zero. The opposite inequality for the same compact set is automatic. Since the choices of initial compact sets for the two bounds were independent, all limits agree.

Finiteness follows from (P3). For positivity fix any one such pair of parameters. For a fixed sufficiently large M each cell with positive measure has weight at least $`M^{-\tau}\log(1+e^\lambda)>0`$ in the sense of its score, by choosing a source shift with the origin present. Use the fixed-M lower bound **before** sending M to infinity. Convexity, monotonicity and a common Lipschitz bound in $`\lambda`$ follow by taking the upper limits of the log sums and using the cardinality bound from §2. For convexity use the simultaneous upper inequality at each pair of endpoints, then the limits. This proves (P2).

## 6. What this proves and what could have failed

The main comparison uses equidistribution of **linear** lattice states. No assumption on equidistribution of the affine shifts occurs. The latter are handled by uniform transfer on compact cells with a small height and base slack. Sampling just one grid of centers could introduce arithmetic aliasing. Averaging the grid offset works because every upper partition is an upper bound and every lower packing a lower bound. Letting t depend on N in the upper cusp estimate without further control would be a different claim. A box squeezed around an integer subspace can have arbitrarily many sites for fixed volume, which is why the ordering in §4 is material.

For a reproducible check, calculate the determinant $`t^{d+1}`$ and both diagonal entries of the normalized inverse in (P5). Compare their ratio $`1/t`$ with the expanding shear of (P4), then check both occurrences of the grid spacing factor and the gap at $`h=8t\epsilon`$. The external inputs are (P3) through the stated lattice counting theorem and (P4) through the indicated homogeneous-dynamics theorem. Everything else in the local argument is a finite comparison or an iterated limit. The result is analytic, without a Lean verification or a numerical evaluation of $`\mathfrak p_d`$. A separate global transfer is required for arbitrary compact hulls, particularly nonsmooth ones.
