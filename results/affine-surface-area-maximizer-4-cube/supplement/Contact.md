# Note Contact. Contact pairs centered by affine area

Fix $`d=m+1\ge 2,\ \beta=1/(d+1),\ b=m\beta,\ k=db`$. Let M be **any** maximizer of $`\Omega=\int\kappa^\beta\,dS`$ in a compact convex K with interior. Use a.e. generalized curvature and zero value for thin sets. Define the affine-area centroid
$$
             c=\frac{\int_{\partial M} X\kappa^\beta\,dS}{\Omega(M)}.
$$
Then there is a polytope Q made from at most $`d^2+2d`$ contacts of M with K such that
$$
          \boxed{\quad c-\tfrac1d(K-c)\ \subseteq Q\subseteq M .\quad}        \tag{C1}
$$
For a simplex, c is the ordinary centroid of K, every facet barycenter is on M and their convex hull is the left side in (C1). The factor $`1/d`$ about this prescribed center is sharp, since no larger reflected copy about the centroid fits into a simplex. The theorem needs no smoothness of either body, no restriction on the dimension of faces, and no uniqueness input.

For background, [Gordon, Litvak, Meyer and Pajor, §3](https://www.math.ualberta.ca/~alexandr/papers/GLMPlast.pdf#page=4) develop John's decomposition for general pairs in maximal volume position. Every affine-area maximizer is in maximal volume position among its own affine images by affine covariance. Here a **projective** variation fixes the center in advance by the surface integral and gives both barycentric conditions in the same decomposition. The proof specifies the allowed supporting family.

## 1. A contact representation with prescribed center

Translate c to zero. This is interior by positivity of the area, since the affine measure of any supporting face is zero. Indeed a face of lower surface dimension is null, and on a facet the curvature is zero in its relative interior. Existence and positivity follow from [Compactness §1](Compactness.md). Represent K as
$$
 K=\{x:y\cdot x\le1\quad(y\in E)\}
$$
for any compact defining family E, for instance the scaled facet normals of a polytope. There is a finitely supported probability on contact pairs $`(X,Y)\in M\times E,\ Y\cdot X=1`$ such that
$$
       \mathbb EY=0,\qquad
       \mathbb E[X Y^{\mathsf T}]=I/d,\qquad \mathbb EX=0 .                  \tag{C2}
$$
Contacts exist since otherwise there is uniform slack and M can be enlarged.

For a vector a, matrix B and covector v consider the maps
$$
        T_t x=\frac{(I+tB)x+t a}{1-t v\cdot x}.
$$
They are defined with positive denominator near M and preserve convexity for small $`|t|`$. At first order the affine-area change, divided by $`k\Omega(M)`$, equals
$$
                               \operatorname{tr}B/d.                        \tag{C3}
$$
To see this factor the map as $`x\mapsto x/(1-t v\cdot x)`$ followed by the affine map with linear part $`I+tB+t^2 a\otimes v`$ and translation $`t a`$. Its linear determinant is positive near zero. The projective factor replaces the homogeneous gauge P by $`P-t v\cdot x`$. Its degree-one Hessian is unchanged. By [Origins (O1)](Origins.md) or [Rigidity (H1)](Rigidity.md), the transformed affine area at the same ray is the old affine element multiplied by $`(1-t v\cdot X)^{-m}`$. The derivative integrates to zero by the chosen center. The affine factor contributes $`b\operatorname{tr}B`$ in relative area, proving (C3).

Containment of the image amounts to
$$
         Y\cdot X+t(Y\cdot a+Y\cdot BX+v\cdot X)\le1
                                               \quad((X,Y)\in M\times E).
$$
If (C2) failed, strict separation from the compact convex hull of the contact triples would give a test $`(a,B,v)`$ whose contact values $`Y\cdot a+Y\cdot BX+v\cdot X`$ are all strictly below $`\operatorname{tr} B/d`$. Subtract a multiple of I from B strictly between these numbers. This subtracts the same constant on both sides. The new contact values are strictly negative and (C3) strictly positive. By compactness the test remains negative in a neighborhood of the contact pairs, with uniform original slack elsewhere. Thus $`T_tM\subseteq K`$ for small positive t, a contradiction. The contact triples lie in the affine hyperplane with trace equal to one, so Carathéodory gives the bound $`d^2+2d`$ on their number.

For every $`z\in K`$ the nonnegative weights $`1-Y\cdot z`$ have expectation one. The new barycenter of X is
$$
                 \mathbb E[(1-Y\cdot z)X]=-z/d .
$$
This proves (C1) with Q the convex hull of the selected contact points. The same proof gives $`-M^\circ/d\subseteq\operatorname{conv}\{Y\}`$ in these centered coordinates by reversing the two variables. The centroid need not be the volume centroid of M.

## 2. Simplex and box

For a simplex let the ordinary centroid instead be the origin. Write its vertices $`p_0,\ldots,p_d`$ and its facet equations $`y_i\cdot x=1`$, where $`y_i\cdot p_j=1`$ for $`i\ne j`$ and $`y_i\cdot p_i=-d`$. From (C1), testing the included point $`c+(c-p_i)/d`$ against facet i yields $`y_i\cdot c\le0`$ for every i. These inequalities imply $`c=0`$ since the simplex is bounded. The points $`-p_i/d`$ are exactly the facet barycenters and must belong to M. In these coordinates the chosen family in (C2) can be the $`d+1`$ facet normals. Each then has mass $`1/(d+1)`$, and applying the matrix identity to $`p_i`$ gives $`\mathbb E[X\mid Y=y_i]=-p_i/d`$.

For an axis-parallel box scaled to $`[-1,1]^d`$, use the same zero-centered argument first in coordinates about its affine-area centroid c. Returning to box coordinates, put
$$
     q_i^\pm=\Pr[Y=\pm e_i/(1\mp c_i)],\qquad
     x_i^\pm=\mathbb E[X+c\mid Y=\pm e_i/(1\mp c_i)]
$$
where X and Y in this formula are the centered variables from (C2). The first and second moment equations give
$$
        q_i^\pm=\frac{1\mp c_i}{2d},\qquad x_i^+-x_i^-=2e_i .
$$
Indeed $`q_i^+/(1-c_i)=q_i^-/(1+c_i)`$ and the i-th coordinate of the column equation gives twice this common value equal to $`1/d`$. In particular all facets carry weight. These identities alone leave tangential offsets. For comparison, coordinate symmetries of each cube optimizer are treated separately in [Projection](Projection.md). The contact proof does not use them.

## 3. What follows for unrestricted lattice polytopes

In simplex coordinates a fixed inner simplex $`D=-K/d`$ is contained in every optimizer. For every fixed $`\epsilon>0`$, uniformly chosen geometric polytopes P in the grid of [LatticeGlobal](LatticeGlobal.md) satisfy
$$
    \limsup_{n\to\infty} n^{-k}\log\Pr\!\left[
       \sup_{x\in D}\operatorname{dist}(x,P)\ge\epsilon
       \ \text{or}\ \max_i\operatorname{dist}(-p_i/d,V(P))\ge\epsilon
                                      \right]<0 .                            \tag{C4}
$$
Indeed all maximizing pairs $`(M,Z)`$ have $`Z=\partial M`$, by (LP2) and the density of extreme points in [Rigidity §1](Rigidity.md). All the facet barycenters lie on $`\partial M`$. Neither closed bad event contains a maximizing pair. By compactness and upper semicontinuity the maximum of $`\Omega`$ over that closed admissible family is strictly below $`A(K)`$ when nonempty. Use (LP3) at zero vertex weight and subtract (LP1), multiplying the gap by $`\mathfrak p_d(0)>0`$. The same fixed-tolerance containment conclusion holds with the **common** intersection of all optimizing hulls in any wall for which that intersection is nonempty. In general the center in (C1) may depend on the optimizer. We have no single-shape inference from (C2)–(C4) alone.

**Reproduction and rejected shortcuts.** Check the mixed second-order term in the affine factor of $`T_t`$, multiply the support inequality by its positive denominator before separating, and keep the term $`v\cdot X`$ in the linear tests. Affine tests alone omit the last condition of (C2) with the prescribed c. Replacing the nonnegative weight $`1-Y\cdot z`$ by a signed weight would lose convex containment. Notes Origins and Compactness supply (O1) and the compactness facts. Projection gives symmetry but leaves open equality between two different symmetric optimizers. The fixed-tolerance lattice statement depends on a separate analytic counting argument. No prior-art or machine certification is assumed.

Inputs: Note [Compactness](Compactness.md), Note [Origins](Origins.md), Note [Rigidity](Rigidity.md), Note [Projection](Projection.md), Note [LatticeGlobal](LatticeGlobal.md).
