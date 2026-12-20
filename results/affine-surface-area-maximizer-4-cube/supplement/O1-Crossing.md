# Note O1. Crossing of nearby maximizers and tests for a nested pair

## 1. Statements

Let $`M,N`$ be global maximizers of generalized affine surface area among compact convex subsets of $`[-1,1]^4`$. Write $`h=h_M,\ k=h_N`$ for their support functions, $`d=d_H(M,N)`$, $`E=\{\pm e_i\}`$, and use unnormalized spherical area $`d\omega`$. Put on $`\mathbb S^3\setminus E`$
$$
 \begin{split}
    Hf&=\nabla^2_S f+fI,\qquad A=Hh,\quad B=Hk,\\
    a&=(\det A)^{-1/5},\quad b=(\det B)^{-1/5},\qquad W=Ha,\quad Z=Hb .
 \end{split}
$$

**O1.** There are $`c,\epsilon>0`$ such that if $`0<d<\epsilon`$, there exist unit normals $`u_+,u_-`$ at distance at least $`c`$ from $`E`$ with
$$
           (k-h)(u_+)\ge c d,\qquad (h-k)(u_-)\ge c d.                      \tag{1}
$$
In particular a strictly nested pair has Hausdorff separation bounded below by a uniform positive constant. The number of members of any inclusion chain in the maximizing family is uniformly bounded.

**O2.** Suppose $`M\subsetneq N`$. There must be a free normal with $`h<k`$ at which the eigenvalues $`\lambda_1\ge\lambda_2\ge\lambda_3>0`$ of $`B^{-1/2}AB^{-1/2}`$ satisfy
$$
                 \sqrt{1+\lambda_1}>
                   \sqrt{1+\lambda_2}+\sqrt{1+\lambda_3}.                   \tag{2}
$$
In particular $`\lambda_1>3`$. There must also be a free normal with $`h<k`$, possibly different, at which
$$
                       k\,|\nabla_S(h/k)|_{B^{-1}}^2
                                    >3\big[1-(h/k)^2\big].                 \tag{3}
$$
Equivalently, writing $`x_M(u),x_N(u)`$ for the corresponding support points and $`s=h(u)/k(u)`$, the tangent vector $`x_M(u)-s x_N(u)`$ must have squared $`B^{-1}`$-norm greater than $`3 k(u)(1-s^2)`$. Thus a sufficient condition for an optimizer $`N`$ to have no proper nested optimizer inside it is that for every free unit normal $`u`$ and every $`x\in N`$ with $`0<x\cdot u<k(u)`$, putting $`s=(x\cdot u)/k(u)`$, one has
$$
              |x-s x_N(u)|_{B^{-1}}^2\le 3k(u)(1-s^2).                     \tag{4}
$$
The condition can be restricted to $`x`$ in the same closed signed-permutation chamber as $`u`$.

The conclusions give restrictions on actual global maximizers. Neither the existence of a nested pair nor its full exclusion is asserted. The comparison uses the affine normal scalars $`a,b`$ and two integrations by parts in the support equation. It does not require the analytic family construction.

## 2. Integrability and the free equation

The inputs Note [W1](W1-Separation.md), T1, D1 and F1 give positive definite $`A,B`$, real analyticity on the free sphere and signed-permutation invariance. Near a pole write $`r`$ for the size of its affine normal coordinate $`p`$ in $`n+p`$, comparable to angular distance. Uniformly on the family,
$$
 \begin{split}
   A,B&\asymp r^{-5/7}I,\qquad a,b\asymp r^{3/7},\\
   W,Z&=O(r^{-11/7}),\qquad
   \delta=k-h=O(r^{9/7}),\qquad
   |\delta|/d\le C r^\alpha\quad(d>0),                                    \tag{5}\\
   \alpha&=(9+\sqrt{249})/14>9/7 .
 \end{split}
$$
The estimates hold for each fixed derivative order with the cost $`r^{-1}`$ per derivative, including derivative upper bounds corresponding to the two-sided estimates. Indeed F1 §§2–3 give uniform smooth convergence of the rescaled free graphs on compact annuli to the common model $`C|x|^{9/2}`$. Legendre transformation on fixed annuli of scaled slopes is smooth, by uniform convexity there and smooth inversion. Thus the corresponding translated support in $`n+p`$ has the common leading radial model of degree $`9/7`$ with smooth annular convergence. This gives the first two bounds after the smooth change to spherical coordinates, and $`a/b\to1`$. The bound on $`\delta/d`$ is F1 (1). In F1 §3 one takes the closed outer sphere or a fixed bounded outer collar. In particular compact free charts vary smoothly along convergent sequences of maximizers.

On the free sphere, writing $`\operatorname{cof}`$ for the cofactor matrix,
$$
                         \operatorname{cof} A:W=0,\qquad
                         \operatorname{cof} B:Z=0.                          \tag{6}
$$
In fact the W1 distributional equation gives $`\int a\operatorname{cof} A:H\phi=0`$ on free tests. The cofactor of $`Hf`$ is divergence free by the Codazzi identity on the unit sphere. In local orthonormal indices the latter is $`\nabla_i(Hf)_{jk}=\nabla_j(Hf)_{ik}`$, by the curvature commutator. Differentiating the alternating cofactor expression gives zero divergence by antisymmetry. Thus integration by parts gives (6).

Write $`[P,Q,R]`$ for the symmetric trilinear polarization of the determinant in dimension three, with $`[P,P,Q]=\operatorname{cof} P:Q/3`$. For any two fixed spherical Hessians the matrix contracting the third argument is divergence free by polarization. In particular
$$
                     \int f [Hg,P,Q]=\int g [Hf,P,Q]                      \tag{7}
$$
on compact free tests with $`P,Q`$ such Hessians.

Here are the cutoff checks for extending these calculations. Around each pole use a cutoff changing on $`r\asymp\epsilon`$, with derivative costs $`C/\epsilon,C/\epsilon^2`$. The shell volume is $`O(\epsilon^3)`$. In (7) the error terms involving derivatives of the cutoff cost at most the order obtained by assigning a factor $`\epsilon^{-2}`$ to the undifferentiated product $`fg`$, since the individual derivative bounds in (5) have that scaling. For $`f,g=a,b`$ in either order and $`P,Q=A,A`$ or $`B,B`$, the net power is $`3+6/7-2-10/7=3/7>0`$. This estimate also applies with $`g=b^2/a`$ and $`f=a`$. For $`f=a`$ or $`b,\ g=\delta`$, one of $`P,Q`$ equal to $`W`$ or $`Z`$ and the other to $`A`$ or $`B`$, it is $`3+3/7+9/7-2-11/7-5/7=3/7>0`$. These same shell exponents give absolute integrability by summing geometrically, including after the indicated integrations. In particular we need no individual integral with a **nonvanishing** support times $`[Z,Z,B]`$ at a pole.

## 3. Mixed pressure identities

The following two identities hold for every pair:
$$
 \begin{split}
              \int \delta[W,Z,A+B] &=0,                                    \tag{8}\\
            3\int \delta[Z,Z,A+B]&=
             \int a^2\,\operatorname{cof} A
                         [\nabla (b/a),\nabla (b/a)] .                    \tag{9}
 \end{split}
$$
All integrals in this manuscript without a specified domain are over the free sphere. For (8), move the Hessian $`W`$ onto $`\delta`$ in (7). The result is
$$
        \int a[B-A,Z,A+B]
                 =\int a[Z,B,B]-\int a[Z,A,A].
$$
The first term vanishes by (6), and the second equals $`\int b[W,A,A]=0`$. For (9) the same calculation with $`b`$ instead of $`a`$ gives $`-\int b\,\operatorname{cof} A:Z`$ after multiplication by three. Integrate by parts and subtract the zero equation (6) for $`a`$ tested against $`b^2/a`$. Completing the square gives exactly the right side of (9). This is the ordinary ground state identity for the positive solution $`a`$; all boundary errors are covered by §2.

For distinct bodies the right side of (9) is **strictly positive**. Otherwise $`b/a`$ is constant on the connected free sphere, hence one by (5), and $`\det B=\det A`$. Test the weak equation at $`h`$ with $`\delta`$. It vanishes because $`\delta`$ vanishes at the poles, or by cutting it off and applying free stationarity. The errors in the latter proof are $`O(\epsilon^{3-1+9/7-2})`$ since $`a\operatorname{cof} A=O(r^{-1})`$. Thus
$$
                 \int (\det A)^{4/5}
                   \big(\operatorname{tr}(A^{-1}B)-3\big)=0 .
$$
Under equality of determinants the integrand is nonnegative, vanishing only where $`A=B`$. Continuity gives equality throughout. Hence $`H\delta=0`$, making the degree-one extension linear on the connected free cone since its Hessian vanishes. Evenness then implies $`\delta=0`$, proving strictness.

## 4. Crossing in the small-distance limit

Suppose $`d_i\to0`$ for a sequence of distinct pairs. After passing to a subsequence both bodies tend to one optimizer $`P`$. The normalized support differences $`\delta_i/d_i`$ converge uniformly along a subsequence to a continuous even function $`f`$ of sup norm one by F1. For the limiting optimizer write $`A_0=Hh_P,\ a_0=(\det A_0)^{-1/5},\ W_0=Ha_0`$. Dividing (8) by $`d_i`$ and passing to the limit gives
$$
                \int f\,\det A_0\,
                |A_0^{-1/2} W_0 A_0^{-1/2}|^2=0 .                         \tag{10}
$$
Indeed the limiting bracket is $`2[W_0,W_0,A_0]`$, which equals $`-(\det A_0)|A_0^{-1/2}W_0 A_0^{-1/2}|^2/3`$ by trace zero in (6). The integrands are bounded by $`C r^{\alpha-27/7}`$ near each pole using (5), with integrable radial power including $`r^2dr`$, and converge on every compact free patch.

The density in (10) is positive on a dense open subset of the free sphere. If $`W_0`$ vanished on an open patch it would vanish everywhere off the poles by analyticity. The homogeneous extension of $`a_0`$ would then be linear, incompatible with being positive and even there. Since $`f`$ is continuous and nonzero with $`f=0`$ at the poles, (10) forces both signs on the free sphere. A sequence violating (1) with $`c,\epsilon`$ tending to zero contradicts this conclusion by evaluating at two fixed points of strict opposite signs of its limit. Compactness of the maximizing family bounds the cardinality of any subset with pairwise distance at least $`\epsilon`$, proving the claim about chains.

## 5. Two tests for separated nested bodies

Assume now $`0<h\le k`$ and $`M\ne N`$. Set
$$
           S=B^{-1/2} Z B^{-1/2},\qquad T=I+B^{-1/2} A B^{-1/2}.
$$
Thus $`\operatorname{tr} S=0`$. By (9), at some free point with $`\delta>0`$,
$$
                3[Z,Z,A+B]=\det B\,\operatorname{tr}
                              \big((\operatorname{cof}S)T\big)>0 .          \tag{11}
$$
Diagonalize $`T`$ with entries $`t_i=1+\lambda_i`$ in nonincreasing order. Write $`S_{22}=u,S_{33}=v,S_{11}=-u-v`$. The trace in (11) is
$$
       -t_3u^2-t_2v^2+(t_1-t_2-t_3)uv
                  -t_1 S_{23}^2-t_2 S_{13}^2-t_3 S_{12}^2 .
$$
This is nonpositive if $`\sqrt{t_1}\le\sqrt{t_2}+\sqrt{t_3}`$, because the ordering then gives $`|t_1-t_2-t_3|\le2\sqrt{t_2t_3}`$. This proves (2).

To see (3), put $`s=h/k,\ f=1-s=\delta/k`$, and $`C_Z=\operatorname{cof} Z`$. Use $`A+B=2B-H(k f)`$ and the product identity
$$
                 \int k f C_Z:H(kf)=
                    \int k f^2 C_Z:B -\int k^2 C_Z[\nabla f,\nabla f].
$$
This follows by expanding the Hessian and integrating the divergence of $`k^2 f C_Z\nabla f`$. The cutoff terms vanish, since $`f=O(r^{9/7})`$, $`\nabla f=O(r^{2/7})`$, $`C_Z=O(r^{-22/7})`$ and $`k,\nabla k`$ are bounded. The net shell power for a cutoff derivative is $`3+9/7+2/7-22/7-1=3/7>0`$. We obtain
$$
 \begin{split}
   3\int \delta[Z,Z,A+B]
     &=\int k\det B\left\{-\tfrac12(1-s^2)|S|^2+
                                 (\operatorname{cof}S)[Y,Y]\right\},\\
   Y&=\sqrt{k}\,B^{-1/2}\nabla s.                                          \tag{12}
 \end{split}
$$
Here $`\operatorname{cof} Z=\det B\,B^{-1/2}(\operatorname{cof}S)B^{-1/2}`$, and $`\operatorname{tr}(\operatorname{cof}S)=-|S|^2/2`$. The cofactor of a traceless symmetric three-by-three matrix is $`S^2-|S|^2 I/2`$. Each squared eigenvalue of $`S`$ is at most $`2|S|^2/3`$, by summing the other two and using Cauchy–Schwarz. Therefore $`\operatorname{cof} S\le |S|^2 I/6`$. The integral in (12) is strictly positive by (9). At $`s=1`$ the gradient vanishes by $`s\le1`$, so positivity forces $`|Y|^2>3(1-s^2)`$ somewhere with $`s<1`$. This proves (3).

At any free normal $`u`$, the identity $`x_M(u)=h(u)u+\nabla h(u)`$ and its analog for $`N`$ yield $`x_M-s x_N=k\nabla s`$. This proves the equivalence and condition (4). A support point of a signed-permutation-invariant body lies in the same closed chamber as its supporting normal. Indeed any sign mismatch at a nonzero normal coordinate could be corrected by reflection to increase the pairing, and permuting an out-of-order pair of absolute coordinates would also increase the pairing when the absolute normal coordinates are strictly ordered. At ties and zero coordinates, uniqueness of the support point gives invariance under the stabilizer. This justifies the chamber restriction.

## 6. Checks and limits

* The trilinear form is normalized by $`[P,P,P]=\det P`$. With $`S=\operatorname{diag}(-2,1,1)`$, $`T=\operatorname{diag}(8,2,2)`$ gives zero in the trace test (11), and $`T=\operatorname{diag}(9,2,2)`$ gives $`1`$. This verifies that the matrix test has a genuine threshold. These are pointwise matrices only, with no global realization claimed.
* The same $`S`$ attains the upper eigenvalue bound $`|S|^2/6`$ for the cofactor. For an origin-centered ellipsoid the unit ball calculation transported by a linear map gives the stronger coefficient one in (4), but that example is not an optimizer of the cube. For the unit ball this is simply $`|x-su|^2\le1-s^2`$ for $`x`$ in the ball.
* Note [W1](W1-Separation.md), statements 1 and 3. Note [T1](T1-Tangent.md), T1 and T2. Note [D1](D1-Difference.md), §§1–2. Note [F1](F1-Finite.md), F1 and §§2–4, with the outer collar convention in §2 above. These are used for the four-dimensional cube.
* Signed matrix identities alone do not rule out a separated pair satisfying (2) and (3). No estimate here forces (4) for all optimizers. The bound on chain cardinality is existential.
