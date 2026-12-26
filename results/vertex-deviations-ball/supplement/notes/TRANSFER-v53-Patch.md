# TRANSFER T53 · A single patch formula for the Poisson vertex transform

26 December 2026. A local derivative on one tangent patch determines the extensive logarithm to absolute error smaller than any inverse power. The integration uses a constant volume density. All geometry of the changing ball is confined to the integration domain and the angular source.

## 1. Statement

Use the uniform solid unit d-ball in fixed dimension \(d\ge2\) and its normalized Poisson law \(E_w\) with mean \(Ne^w\) as in T52. Write \(V\) for the number of vertices, \(v_d\) for the volume of the ball, \(a_d=d v_d\) for the area of its sphere, and
\[
 m=d-1,\quad S=N^{2/(d+1)},\quad T=S^{m/2},\quad
 \eta=1/S,\qquad F_N(z,w)=\log E_w e^{zV}.
\]
Define \(G(x)=(1-16|x|^2)_+^2\) on \(\mathbb R^m\) and
\[
              A(\eta)=a_d^{-1}\int_{|x|\le1/4}
                       G(x)(1-\eta |x|^2)^{-1/2}\,dx .
\]
For \(R\ge2\) and \(D=100(1+m)\), assume \(0\le \eta m D^2 R^2\le 1/100\). On the cylinder
\[
    \mathcal B_R=[-D R,D R]^m\times[0,D^2R^2]
\]
retain the region \(2b\ge |x|^2+\eta b^2\) with coordinates \((x,b)\), and let \(E_{\eta,R,w}\) denote Poisson expectation with constant intensity \(e^w dx\,db/v_d\) there. At \(\eta=0\) this defines a flat patch. Use the same normalized complex continuation for w.

Count a site i if \(|x_i|_\infty\le R\) and there exists \(v\in[-10R,10R]^m\) such that
\[
          b_i-v\cdot x_i<
               \min\left(10 R^2,\min_{j\ne i}(b_j-v\cdot x_j)\right).
                                                                         \tag{1}
\]
Write W for the count, \(J_\eta\) for the sum over the counted sites of
\[
         G\left(x_i/\sqrt{(1-\eta b_i)^2+\eta |x_i|^2}\right).
\]
Put
\[
            P_R(\eta,z,w)=
       \frac1{A(\eta)}
          \frac{E_{\eta,R,w}[J_\eta e^{z W}]}{E_{\eta,R,w} e^{z W}}.
\]
There are positive constants \(\delta,c,C\), depending only on d, for which on \(|z|,|w|\le\delta\) all these ratios are analytic with \(|P_R|\le C\) and the denominators are nonzero. For \(\eta=N^{-2/(d+1)}>0\) and R in the indicated range,
\[
   \left|T^{-1}\partial_z F_N(z,w)-P_R(\eta,z,w)\right|\le C e^{-cR}.
                                                                         \tag{2}
\]
The same estimate holds for each fixed number of further z and w derivatives on a smaller polydisk. In particular
\[
        F_N(z,w)=T\int_0^z P_R(\eta,s,w)\,ds +O(T |z| e^{-cR}).         \tag{3}
\]
For integer N large take \(R=\lceil\log_2(N+2)\rceil^2\). The right side integral including the factor T, and any fixed z,w derivatives, can be evaluated to absolute error \(O_J(N^{-J})\) for any fixed J using a deterministic finite sum of \(\exp((\log N)^{O_d(1)})\) bit cost at rational complex arguments of bit length polynomial in \(\log N\) within a smaller polydisk. The same holds for \(F_N\) by (2)–(3). The cost is an asymptotic upper bound, with no practical onset asserted. Only the matched value \(\eta=1/S\) is used for this evaluation claim.

Use T52 (1)–(3), with its fixed enlarged neighborhoods, and T50 §3 locality. Real N is allowed apart from the bit cost statement.

## 2. Tangent coordinates and masks

Let the pole be the last coordinate vector. For an original site \(y=(y',y_d)\) use the affine coordinates
\[
                        x=\sqrt S\,y',\qquad b=S(1-y_d).
\]
The ball becomes \(2b\ge |x|^2+\eta b^2\) and the intensity becomes \(e^w dx\,db/v_d\) since \(ST=N\). If a site anywhere in this transformed ball has \(b-v\cdot x\le 10R^2\) for a v as in (1), then
\[
                  |x|^2/2\le b\le 10R^2+10R\sqrt m\,|x|.
\]
It follows that \(|x|\le(20\sqrt m+5)R,\ b\le D^2R^2\). Thus (1) detects strict winners in the full ball. The corresponding unit normal is \((v/\sqrt S,1)/\sqrt{1+\eta|v|^2}\), so every site counted by W is an actual vertex. Equality occurs only as specified by the strict comparison, with the convention that a tied competitor prevents a strict win at that slope.

For any T52 node of scale \(h\le R^2/16\) with an assigned site satisfying \(|x_i|_\infty\le R,\ y_{i,d}>0\), that site has a witnessing normal n with
\[
                 S(1-n\cdot y_i)<2h .
\]
Its radial depth is below \(2h\), and the scaled chord to its direction is below \(2\sqrt h\). Hence \(n_d>1/2\) and
\[
       |\sqrt S\, n'|_\infty \le R/(1-2h/S)+2\sqrt h < 2R .
\]
For the bound on \(n_d\), use \(y_{i,d}>0\) and \(|y_i'|\le\sqrt m R/\sqrt S\) together with the depth and the hypothesis on \(\eta\). With \(v=\sqrt S\,n'/n_d\), we have
\[
         b_i-v\cdot x_i=S(1-n\cdot y_i/n_d)
                         \le S(1-n\cdot y_i)/n_d < 4h .
\]
It satisfies (1). Thus on such scales the mask for W is exactly the site condition \(|x_i|_\infty\le R,\ y_{i,d}>0\). For larger h and a site in the cylinder, its direction is within scaled chord \(C_d R\) of the pole since \(y_d\ge1-D^2 R^2/S\). Its node center is at scaled distance \(O_d(R+\sqrt h)\) from the pole. Every other site in the cylinder is therefore within scaled distance \(O_d(\sqrt h)\) of the center and has radial depth at most \(D^2 R^2=O_d(h)\). A fixed enlargement of the T52 neighborhoods suffices to decide the entire mask. Outside the cylinder no site is counted. This realizes W by the allowed Borel weights on the unique assigned sites of T52. Existence in (1) is measurable by rational approximation of v within the box and strict inequalities.

The global source is \(G(\sqrt S\,y'/|y|)\) in the upper hemisphere and zero elsewhere. Its directions have scaled chord at most one from the pole, and on sites of W it gives exactly \(J_\eta\). Every assigned site in a node with center at scaled distance at most \(R/8\) from the pole and \(h\le (R/8)^2\) satisfies the small-scale mask. Hence the full count and source, and their versions masked to W, agree on all those nodes. The constants for these observations can be enlarged for bounded R, including \(R<8\).
## 3. Rotation average

By T52 the masked logarithm \( \log E_w e^{zW+u J_\eta}\) exists and its modulus is bounded by \(C T (|z|+|u|)\). In fact
\[
                 \left|\log E_w e^{zW+u J_\eta}\right|
                                      \le C R^m (|z|+|u|) .             \tag{4}
\]
To see this, delete the nodes that can contribute to the mask, using T52 (9) in its proof. At scale h there are at most \(C(1+R/\sqrt h)^m\) such cells by packing since every counted site has direction within scaled distance \(C R\) of the pole. Sum with the exponential weights of T52 (9). The derivative with respect to the source parameter at zero is uniformly bounded by T52 (2). For \(\eta=0\) the same conclusions follow by taking \(\eta\downarrow0\) with R fixed. The cylinder is bounded, the changed wall has volume zero at equality, and the Poisson series converges absolutely and locally uniformly with bounded exponential weights per point. Estimate (4) supplies a positive lower bound for the modulus of the partition function at fixed R. This argument also identifies the limiting source derivative by convergence of the two expectations.

Average the global angular source over pole orientations, giving normalized spherical integral \(A(\eta)/T\). Indeed, use the parameter \(x=\sqrt S\,\xi'\) on the upper hemisphere for a unit direction \(\xi\), which gives the Jacobian in §1. Rotational invariance of the full transform, also with complex w, shows that its log derivative under this source at \(u=0\) equals \((A(\eta)/T)\partial_z F_N(z,w)\). The masked derivative equals \(A(\eta)P_R(\eta,z,w)\) by integration over the cylinder, since outside the cylinder the normalized independent Poisson factor is one. Apply T52 (3) at radius \(R/8\) for \(R\ge8\), and the uniform derivative bound for smaller R. The function \(A(\eta)\) is bounded above and away from zero. This proves (2). Integration and Cauchy estimates prove the rest of (3).

## 4. A deterministic evaluation bound

Here are details to handle small probabilities and individual near ties in the finite formula. With R as in §1 the full cylinder has volume \(O_d(R^{d+1})\). In the ratio cancel the common Poisson void factor, and expand both numerator and denominator as sums over lists with the corresponding factorial denominators. Truncate the number of sites at
\[
                 L=\lceil R^{d+2}\rceil .
\]
On a fixed slightly larger polydisk than needed for numerical evaluation the modulus of the jth term is bounded by
\[
                     (1+j)(C_d R^{d+1})^j/j!
\]
since \(0\le W,J_\eta\le j\). The discarded sum is at most \(\exp(-c L\log R)\) for large R by the factorial bound and a geometric series. The modulus of the full denominator before normalization is at least \(\exp(-C R^{d+1})\) by (4) and the void factor. The absolute sums are at most \(\exp(C R^{d+1})\) up to polynomial factors. This proves a superpolynomially small ratio error from the truncation.

Use the whole cylinder product for each j and multiply by the indicators of membership in the curved region. Partition each coordinate interval into \(2^{R^{d+4}}\) equal parts and use midpoint cubature. We justify the treatment of discontinuities here. The curved region tests and the box tests are polynomial sign tests on individual points. The strict feasibility comparisons in (1) can also be decided by the signs of \(O_d((1+j)^{C_d})\) polynomials of bounded degree, each using only \(O_d(1)\) points. Indeed eliminate the m coordinates of v one at a time from the affine inequalities including its box. At a given coordinate split each coefficient by sign. Keep zero-coefficient constraints, and compare each lower with each upper bound, using a strict comparison if either bound is strict. Clear denominators with the known signs. This gives necessary and sufficient conditions at that step including empty one-sided families. Across all branches the possible new inequalities are formed by pairings of old ones with finitely many sign choices per pairing. Thus after the fixed m steps only polynomially many different expressions and signs can occur, with bounded degree and bounded numbers of original inequalities used per expression. The polynomials for this feasibility test have integer coefficients of size at most \(R^{C_d}\). The curved test \(2b-|x|^2-\eta b^2\) has linear coefficient two. Identically zero polynomials entail no discontinuity.

For clarity, on a uniform cube \([-1,1]^q\) the proportion with \(|P|\le\epsilon\) for a polynomial of bounded degree and fixed q, having a coefficient of modulus at least one, is \(O(\epsilon^c)\) for \(0<\epsilon<1\). In one variable of degree at most \(D'\ge1\), on a sublevel set of length l one can choose \(D'+1\) points of separation at least \(l/(4(D'+1))\) by successive exclusion. Lagrange interpolation gives every coefficient \(O_{D'}(\epsilon l^{-D'})\). For more variables choose a coefficient polynomial in the last variable expansion that itself has a coefficient of modulus at least one, and use induction on the exceptional set where that polynomial is below \(\sqrt\epsilon\) in modulus. Off it use the one-variable estimate after dividing by \(\sqrt\epsilon\). This proves the claimed bound. Scaling a box to such a cube here loses at most \(R^{C_d}\) in the coefficient lower bound by the inverse affine substitution. Gradients are bounded by \(R^{C_d}\) on all relevant boxes for every sign polynomial. Consequently the proportion of midpoint cells where any comparison can differ from its midpoint value is at most
\[
                (1+L)^{C_d}R^{C_d}\,2^{-c_d R^{d+4}}
\]
by bounding the polynomial throughout every cell touching its zero set and taking a union bound. Unused coordinates do not change relative volume. The source weights are uniformly Lipschitz up to polynomial factors throughout the cylinder, by the lower bound on \(1-\eta b\). On cells of unchanged comparisons their smooth variation is thus also negligible after summing all j. These estimates, the preceding absolute sums and denominator bound prove a ratio error \(O_J(N^{-J})\) for every fixed J. All bounds apply on a slightly larger parameter polydisk, so they persist under fixed parameter derivatives by Cauchy's inequality.

The membership polynomial signs on the grid use rational arithmetic and \(\eta=N^{-2/(d+1)}\), where a comparison to a nonnegative rational can be raised to the \(d+1\) power. All feasibility signs are rational. The source uses its squared argument and thus only fixed-degree algebraic operations. Evaluate \(A(\eta)\) by the convergent binomial series in \(\eta |x|^2\) integrated radially, with geometric tail, and use the elementary formulas for \(v_d,a_d\) in fixed dimension. The one-dimensional integral over \(s=t z,\ 0\le t\le1\) can be treated by the same number of midpoint subdivisions as a single coordinate. Its first derivative in t and those of fixed parameter derivatives of the integrand are bounded on smaller disks by (2), (4) and Cauchy estimates. One can differentiate the finite formulas directly. All terms require only arithmetic, the constants just described and bounded or polynomial-size exponential arguments. For example compute \(\pi\) by the alternating arctangent series at \(1/5,1/239\) using \(16\arctan(1/5)-4\arctan(1/239)\), take fixed-degree roots by bisection and exponentials by Taylor series with absolute remainder bounded by the exponential of the argument modulus times the first omitted factorial term. Precision \(R^{C_d}\) bits with sufficiently large fixed exponent is enough, since the total term count including all cubature summands is \(\exp(O_d(L R^{d+4}))\), the absolute sums and inverse denominators are at most exponential in a polynomial in R, and the derivative orders are fixed. Equivalently round the terms to a common dyadic mesh with this precision and add exactly before each quotient. This gives the asserted bit bound and absolute errors. No exact evaluation of a rare count probability is an input to the formula.
