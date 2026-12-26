# TRANSFER T25 · Exact sampling at a prescribed vertex count and a volume ceiling

26 December 2026. Take the solid three-ball, or K under the inner and outer bounds and the polynomial-cost rational membership and volume oracles of TRANSFER T24. Use N iid uniform volume sites, \(V_N\) vertices and \(U_N\) hull volume fraction. Take \(4\le k\le N\) and a positive rational \(u\le1\). Let L include the description length of K and the bit length of u. The constants can depend on the fixed rational ball bounds of T24.

## 1. Statement

Using independent fair bits one can draw the entire labelled continuous sample exactly under any of
\[
             \{V_N=k,\ U_N\le u\},\quad
             \{V_N\le k,\ U_N\le u\},\quad
             \{V_N\ge k,\ U_N\le u\}.
\]
The expected bit cost, including a reading of all coordinates to absolute precision \(2^{-p}\) for any requested integer \(p\ge1\), is at most
\[
  \exp\big(O(\sqrt J\log(2N))\big)\operatorname{poly}(L+p+1),
  \quad J=
  \begin{cases}
     k &\text{for equality or the lower count tail},\\
     \min(N,\max(k,\lceil2^{18}\sqrt N\rceil))&\text{for the upper count tail}.
  \end{cases}                                                         \tag{1}
\]
Retain the streams for later precision. This is exact in distribution with almost surely terminating finite readings. In particular at \(N=2k,\ u=1\) one does not simulate the rare event by waiting for an ordinary sample to meet it.

There is an effective constant \(u_*>0\) depending only on the fixed bounds such that for \(0<u\le u_*\) the same result holds for conditioning by density at \(U_N=u\), with the versions specified in §4. In addition the method gives an exact independent draw of the intrinsic data \(Y\sim\nu_k^*\) of T21 (5) at cost (1) with \(N=J=k\). It can draw the intrinsic reference count law \(\pi_N\) of T21 and then the data at that count, also restricted to one of the indicated count tails, at the same bound, using the full count range via \(k=4\) and the upper tail.

Use T24 (4),(7)–(10) including its mesh construction and proof, T23 for the retained general-position grid weights on arbitrary subcollections, T22 (2),(5) for finite bounds, and the proof of T21 §§2–3 for shape coordinates. We use the idea of one recursive trial including failure, and removal sampling of grid subsets, as in LIFT G131 §§G5–7 and T159 (T8)–(T9). The proof below treats a full three-dimensional shell with changing volume powers and arbitrary count thresholds. It does not import acceptance bounds from those special cases.

## 2. A single trial of specified mass

First take \(u\ge u_*\), or any fixed positive lower bound. Use the original threshold directly without replacing it by another threshold. Use the rational arrays of T24 for each needed count with a common mesh within its recursive calls. Refine until \(L_{j,m}>0,\ D_{j,m}\le2L_{j,m}\) on the rows through that count and \(j+m\le N\). By T24 §4 we can and do take \(1/h\le(2N)^C\). Here and below a fixed multiplicative constant can be absorbed in C. Write \(T=u|K|\), \(W=|\operatorname{conv}X|\), \(\mathcal V\) for distinct sites all vertices. We construct a trial at \((j,m)\) with success submeasure
\[
              \frac{{\bf1}_{X\in K^j,\,\mathcal V,\,W\le T}
                                      W^m\,dX}{D_{j,m}},               \tag{2}
\]
meaning the missing probability is failure. For \(j=3,m=0\) draw uniformly on the box of T24 (8) and require all sites in K. The hull is a triangle almost surely. Terms with zero \(D_{3,m}\) are never drawn. In every recursion run just one subtrial and propagate its failure.

For \(j\ge4\), use the summands in T24 (8) divided by \(D_{j,m}\) as probabilities.

**Grid term.** Choose a passing plus subset of size j with weight \((\widehat W+C_3 h)^m\), give it uniform order, and fill each cube uniformly. The subset draw is exact. Given an available set S of representatives, let \(F(S)\) be the sum of those weights over passing j-subsets, obtained by T23. Use zero if there are too few candidates. While \(|S|>j\) discard an i with probability
\[
                    \frac{F(S\setminus\{i\})}{(|S|-j)F(S)}.
\]
Every subset permits \(|S|-j\) deletions, and induction gives its required weight probability. There are polynomially many calls in the candidate count, with no change to the bit bound in (1). When filling the cubes require the actual list to be in K, successful and below the volume ceiling. Accept it with probability
\[
                         \big(W/(\widehat W+C_3 h)\big)^m .
\]
This covers (2) exactly on the products whose representative lists pass, since the cube density and ordering cancel the factors \(h^{3j}j!\) of T24 (7).

**Deletion terms.** For the summand indexed by \(0\le i\le m\), run one trial at \((j-1,m-i)\). Choose the inserted label uniformly from the j slots. Let P be the retained hull and \(W_-=|P|\). With fresh bits generate a site with subdensity
\[
              \frac{1}{C_5 h}
              {\bf1}_{(P+[-16h,16h]^3)\setminus P}\,dx ,               \tag{3}
\]
using \(C_5=96(2R_0+32)^2\) of T24. To do so put \(P_0=P\), \(P_l=P_{l-1}+[-16h,16h]e_l\) for \(l=1,2,3\). Choose axis l uniformly, a sign uniformly, and a uniform point in the square \([-R_0-16,R_0+16]^2\) in the other coordinates. If the corresponding line misses \(P_{l-1}\), fail. From the endpoint in the chosen sign move out by an independent uniform length in \((0,16h)\). Convexity makes every nonempty fiber an interval, possibly a point. The two added intervals are disjoint up to endpoints, and each point of \(P_3\setminus P\) belongs to one of the three additions almost everywhere. The density is (3), including when the initial hull is a triangle.

Require the full X to be in K, successful and below the ceiling, with its representative list **failing** the plus test. Test membership in K before any grid lookup. Require also that the chosen label be the first, in list order, whose site is in (3)'s shell relative to the other sites. Any successful list missed by the grid has at least one such label by T24 §3. Given these checks, accept with probability
\[
                               \big(W/(W_-+C_5 h)\big)^m .
\]
Indeed the full hull stays in the enlarged P, proving this is at most one. For each required list and its unique slot, the contribution before this acceptance, summed over i and including the branch probabilities, is the density
\[
 \frac1{D_{j,m}}\sum_{i=0}^m\binom mi (C_5 h)^i W_-^{m-i}
                   =\frac{(W_-+C_5 h)^m}{D_{j,m}} .
\]
This uses \(0^0=1\) for the triangle case. It proves (2). For \(j\ge4\) success probability \(J_{j,m}/D_{j,m}\) is at least one half.

## 3. Count choices

For the fixed count j use \(m=N-j\) in (2). For a mixture over counts use weights \(b_j=\binom Nj D_{j,N-j}\) at allowed j. Each top-level array may use its own first passing mesh. Upon success the common physical normalization is \(|K|^N\), so conditioning by success gives exactly the desired mixture of ordered vertex lists by T24 (4). The same procedure will be used inside a fixed reference cube in §4.

For an upper-tail mixture we need not first compute all \(b_j\). Compute through J of (1). Use \(g_j=b_j\) on this range and \(g_j=2 b_J\,2^{-(j-J)}\) above it. If \(j>J\) is chosen with proposal weights g, compute \(b_j\) now and accept that count with probability \(b_j/g_j\), failing the trial on rejection. These are valid probabilities by T24 (10) and the factor-two bounds on the arrays at each count. The sum of the g weights is at most three times the sum of the b weights. In all cases repeat independent whole trials to success.

The work at a chosen j is bounded as in (1) with j in place of J by the finite computations and §5 below. For \(j=J+t\) the draw probability is at most \(2\cdot2^{-t}\), and
\[
 \sum_{t\ge1}2^{-t}\exp(C\sqrt{J+t}\log(2N))
        \le \exp\{C\sqrt J\log(2N)+O(\log^2(2N))\}.
\]
For example use \(\sqrt{J+t}\le\sqrt J+\sqrt t\) and absorb half of the geometric exponent by completing a square. When this summation is needed \(J\ge\sqrt N\), giving (1).

Given ordered vertices, choose the vertex labels uniformly among all j-subsets, respecting the list order. Fill the other labels independently and uniformly in the actual hull, as in T21 (6). A triangulation into tetrahedra from one hull vertex and the nonincident facets suffices. Choose one by its volume, and use the four successive spacings of three uniform numbers in increasing order with endpoints zero and one as its barycentric weights. The sorted numbers have constant joint density on their ordered simplex, so this is a uniform draw.
## 4. Tiny volumes and the intrinsic distribution

Take the maximal-simplex data of T21 §2, keeping also their anchor indices. To simplify arithmetic use a scalar frame in place of whitening. For \(v=|K|,\ L_Y=\operatorname{conv}Y\), take
\[
           C_v=(v/|L_Y|)^{1/3}L_Y,\qquad H=b+A C_v .
\]
Thus b is the first anchor and A is the matrix of the three physical anchor differences multiplied by \((|L_Y|/v)^{1/3}\). This uses the same standardizing determinant as T21 (5). The Y law of that formula is unchanged, since its unnormalized shape measure depends on v just by a factor \(1/v\). Writing \(v_B=|B|\), raw successful lists weighted by \(W^{N-j}\) therefore give
\[
       v^N\,\frac{v_B}{v}\,H_j^*\,d\nu_j^*(Y)\,
            {\bf1}_{b+A C_v\subseteq K,\,t\le u}\,t^{N-4}\,dA\,db ,
                       \qquad t=|\det A|,                              \tag{4}
\]
with uniform anchor subset independently. This is T21 (6) before the choice of j labels from N. The data and placement determine all sites by applying the same scale and map to the individual \(Y_i\). Maximal simplex ties are null. Since \(1/6\le |L_Y|\le8\), the \(C_v\) lie in a fixed bounded box and contain a simplex with a fixed positive inradius. Although zero need not be an interior point, all fitting maps have \(|b|+\|A\|\) bounded, by the first anchor and the images of the simplex.

First use \(K_0=[-1,1]^3,\ v_0=8\) in §§2–3 with a **fixed** volume ceiling \(u_{\rm ref}=2^{-60}\). Filter the successful draws by requiring all nine entries of A and three entries of b to have magnitude at most \(1/1000\). All such placements fit every \(C_{v_0}\), since \(C_{v_0}\subset[-4,4]^3\). Consequently in (4) the integral over the filtered placements is independent of Y and j for the fixed N. It is comparable uniformly in N to \(u_{\rm ref}^{N-3}/(N-3)\). In the coordinates of T21 (7) the slice mass is bounded above by integrating \(1/\Delta\) in a bounded box. For the lower bound take the first two columns Q within \(2^{-18}\) per entry of \(2^{-13}[e_1,e_2]\) and take the absolute values of the last tangential and translation entries at most \(2^{-18}\). The column area \(\Delta\) is at least \(2^{-28}\), so all \(0\le t\le u_{\rm ref}\) and either determinant sign work. The same slice upper bound holds for the unfiltered placement law by boundedness of fitting pairs. Thus the filter has acceptance bounded below by a positive constant uniformly even given j and Y. At a single count it yields exactly \(\nu_j^*\). At several counts it gives the intrinsic law proportional to \(\binom Nj H_j^*\) with the corresponding conditional data law.

Next draw a fresh placement for K, using the desired v in \(C_v\). In the column frame of T21 (7) write
\[
 A=(r p_1,\ x p_1+s p_2,\ y_1p_1+y_2p_2+
                       \varsigma t(p_1\times p_2)/(rs)).
\]
Take \(p_1\) uniform on the sphere and \(p_2\) uniform on the perpendicular circle, and \(\varsigma=\pm1\) uniformly. Choose a fixed rational \(M_0\ge1\) large enough for all fitting pairs. Draw r on \([0,M_0]\) with density proportional to r, s uniformly there, and \(x,y_1,y_2,b_1,b_2,b_3\) independently uniformly on \([-M_0,M_0]\). This gives exactly the bounded-box measure proportional to \(d\xi/\Delta\) of T21 (7), by successive polar Jacobians \(r^2s\) and \(\Delta=rs\). For the inequality event use t equal to u times the maximum of \(N-3\) independent uniforms on \([0,1]\), giving density proportional to \(t^{N-4}\). For conditioning by density at u use \(t=u\). Accept when \(b+A C_v\subseteq K\), testing the mapped sites. On failure restart the **whole** experiment including the reference count and data. For small enough fixed \(u_*\) the success probability is bounded below uniformly even given the data and t. Indeed use Q in a small fixed box around \(\lambda[e_1,e_2]\) and take y,b small. For \(\lambda\) sufficiently small this fits by the inner ball of K and the outer bound on \(C_v\), then take \(u_*\) small compared to \(\lambda^2\) times the allowed perpendicular size. The effective choices of T22 §5 apply with these two bounds.

The accepted law follows from (4). All extra normalizations are constant in j and Y, including \(v^N v_B/v\) and the t integral over the full proposal interval. Fixing t in this formula uses the continuous determinant disintegration for that frame, by T21 (7)–(8). The proof of (8) needs the uniform outer bound and boundedness of fitting maps, both available here. The resulting conditional law is the specified density version. For the interior sites one can draw inside \(L_Y\) first and then apply the same scale and placement, avoiding small physical tetrahedra. This process uses no test of exact equality to u on an ordinary continuous sample.
## 5. Precision of the trials

Use binary uniform integers with rejection at powers of two for rational choices, and independent uniform bit streams retained for all real draws. The discrete cost is as in T23–24 with \(1/h\le(2N)^C\), since binary integer rejection uses at most two attempts in expectation. We prove that the real decisions and evaluations require only polynomial expected additional work in \(N+L+p\). The recursion need not be affine in the streams.

### 5.1. Densities before testing

In §§2–3 and in the reference experiment of §4 the ceiling has a fixed positive lower bound. Throughout the array with \(j\ge4\), \(D_{j,m}\ge\exp(-C N\log(2N))\) by comparison to \(J_{j,m}\). Indeed take a smaller fixed ceiling in T22 (5) and use the polynomial lower ratios of T22 (2) starting from \(H_4^*>0\), including the factor \(v^{j+m}\) of raw volume. The bound also holds for \(D_{3,0}\).

For a single invocation the unnormalized density of a completed candidate list **before** its last tests and acceptance is at most \(\exp(C N\log(2N))\) on a fixed box. The grid calculation yields \((\widehat W+C_3h)^m/D_{j,m}\) on passing products. The insertion calculation summed over powers gives at most j contributions bounded by \((W_-+C_5h)^m/D_{j,m}\) on their shells. This uses exactly the subtrial density (2), allowing overlaps before the tests. The retained list on which extrusion is attempted likewise has the bound in its own coordinates, and its fresh independent square coordinates have bounded density. The initial raw box at j=3 is immediate. One can condition on which subtrial is called at each step since it receives fresh randomness. No bound conditioning a fixed proposed subset on eventual success is needed.

On a fixed bounded cube in a fixed number of variables the volume where a nonzero polynomial P of bounded degree with rational coefficients of bit length B satisfies \(|P|\le2^{-q}\) is at most
\[
                             2^{C(B+1)-c q}.                           \tag{5}
\]
For a constant this follows from its nonzero magnitude. Otherwise regard P as a polynomial of positive degree in one variable. Where its leading coefficient has magnitude at least \(2^{-q/2}\), factor over the complex numbers. At least one root is within \(2^{-q/(2\deg P)}\) of the argument, giving the required length bound. On the remaining set apply induction in the other variables to that nonzero leading coefficient. A bounded number of coordinates of the lists above can be used in (5), since integrating out the rest of the fixed box loses at most an exponential in N.

### 5.2. Finite tests, extrusion and propagation

Hull incidence on the ordinary lists can use signs of determinants on at most four points. For shifted hulls in the shell test use the hull of the shifted vertices, each shift a corner of the adding box. Membership can be checked by the subsimplices of size at most four, with affine spans and barycentric comparisons. For the extrusion, \(P_{l-1}\) is the hull of at most four shifts per retained vertex, from the previous intervals. Project onto the two base coordinates. At almost every base within the projection the top and bottom points on its line are obtainable as maxima and minima of height interpolations on triples with affinely independent projections and the base in their projected triangle. Indeed a linear optimum under the three equations giving mass and two coordinates can be taken with linearly independent columns by eliminating dependent entries, leaving at most three. A base on a projected segment or a degenerate projection is null. Use determinant tests for the planar triangles and barycentric interpolation, taking extrema of interval enclosures without needing to break exact ties.

Every determinant, denominator or sign test just described is a bounded-degree polynomial in a bounded number of coordinates of the current list, or of the preceding list and the fresh square point, after clearing the simple denominators. Identically zero polynomials due to repeated shifts or special projections are recognized by fixed-dimensional expansion and processed as exact zeros, including skipping singular interpolation triples. The other coefficients have \(O(\log(2N))\) bits up to constants of the fixed boxes. The chosen power-of-two grid tests have the same type of coordinate thresholds. There are polynomially many such local tests per continuous stage, accounting for the polynomial mesh resolution. Thus by (5) and §5.1 the probability of any nonidentical tested expression or used determinant denominator being smaller than \(2^{-q}\) in absolute value is at most
\[
                      \min\{1,\exp(CN\log(2N))\,2^{-c q}\}            \tag{6}
\]
after changing constants. This includes all at most N levels. One may take a union over all index choices for such tests irrespective of earlier test results.

For a K membership test with coordinate approximation of Euclidean error \(\epsilon\), use exact rational tests on a contracted and enlarged copy, by fixed factors \(1\pm C\epsilon\) with \(C>1/\beta\) and small \(\epsilon\). The undecided layer is contained in the difference of analogous copies of twice that tolerance and has volume \(O(\epsilon)\). Thus (6) applies at \(\epsilon=2^{-q}\). To test W against T, use tetrahedra and the volume oracle. On any fixed enclosing cube centered at zero in the list coordinates, the Lebesgue measure \(F(s)\) of \(W\le s\) obeys \(F(t)\le(t/s)^j F(s)\) for \(0<s<t\), by contracting the list about zero. This bounds the near-threshold layer by (6) since T is bounded away from zero in these trials. For acceptance ratios the denominator before raising to a power is at least \(c h\). On the relevant interval \([0,1]\) the mth power has Lipschitz bound m for \(m\ge1\). Compare to a fresh independent uniform, giving (6) for the comparison slack. Constant cases are immediate.

On the event that the local denominators and nonzero comparison slacks exceed \(2^{-q}\), a single extrusion uses functions with propagation factor at most \((2N)^C 2^{C q}\) on sufficiently accurate intervals. This follows by bounding numerator and denominator derivatives of the barycentric formulas in the fixed box, using twice the reciprocal denominator bound. The extrema preserve the maximum entry error. Volume computations add at most a polynomial factor in N. Consequently \(O(N(q+\log(2N))+p)\) bits with large enough fixed constants suffice to propagate through the whole chain to the required slacks and to absolute output precision \(2^{-p}\). One can perform the tests by interval refinement, increasing q geometrically and restarting the arithmetic with the same retained bits. The realized q needed has polynomial moments by (6). In particular no expansion of a rational function of the streams through all recursion levels is used.
### 5.3. Placement, interior points and output

In the successful raw list, compare squared simplex determinants and use an inverse matrix on the winning simplex to obtain Y. The comparisons for distinct subsets are nonzero polynomials and the determinant is nonzero off null sets, so the precision bound (6) applies, including small denominators. For ordinary interior sampling the hull volume itself is at least the largest tetrahedral volume. For \(L_Y\), it is at least \(1/6\). Its faces are determined by those of the raw list. The operations obtaining Y, the affine frame and its positive cube root and the normalized volumes consequently require at most a polynomial in N times \(2^{Cq}\) as error propagation factor when these determinant slacks hold. There is only fixed nesting depth after the extrusion chain. The reference acceptance filter on A and b also has a precision bound of form (6). In fact under (4) given j the placement has bounded support and density at most \(C N\) in the twelve entries, by \(t\le u_{\rm ref}\) and the uniform slice lower bound used in §4. Hence its probability within \(2^{-q}\) of one of the twelve entry cutoffs is at most \(C N 2^{-q}\).

For the fresh placement in §4 draw \(r=M_0\sqrt{Z}\) from a uniform Z, and obtain \(p_1\) by normalizing a uniform vector from the unit ball, then \(p_2\) by projecting a second such independent vector perpendicular to \(p_1\) and normalizing it. Rotational symmetry gives the required laws. Ball vectors are obtained by rejection in the cube, with constant expected attempts. Norms within \(2^{-q}\) of the rejection threshold have probability \(O(2^{-q})\) per attempt. Each normalization length, r and s has probability \(O(2^{-q})\) of being below \(2^{-q}\), by the ball and cylinder volumes or the explicit scalar densities. On the complementary events all fresh placement computations have error propagation factor at most \(C2^{Cq}\), allowing fixed extra precision for square roots. The translation b is independent uniform in its fixed box before testing. Conditional on the remaining data, each mapped coordinate vector thus has probability \(O(2^{-q})\) of being in the uncertain layer of K. These estimates are independent of how small u is. In particular no inversion of a final nearly singular physical map is needed.

Volume-proportional choices among at most polynomially many tetrahedra use cumulative probabilities and fresh uniform comparisons. An indecisive comparison at tolerance \(2^{-q}\) costs \(O(2^{-q})\) per threshold. Spacings can be obtained by sorting through minima and maxima. Rational interval arithmetic with rounding and bisection for the indicated roots therefore costs polynomial work at each precision, including the volume oracle. For the ball-vector rejection a sum over attempts is justified by the geometric tail and fresh randomness per attempt. For the full trial, (6) and the extra bounds above prove polynomial expected precision work, including any requested p. Almost sure termination follows since all undecided tolerances tend to zero in probability, using nested enclosures.

The probability of acceptance of a whole trial is bounded below by a positive constant, by (2), §3, and when used the two placement tests of §4. Independent restarts thus give the expected work bound (1) by summing the costs conditional on reaching each trial. The uniform interior points and output readings can be performed only on success with the same bound, by the acceptance lower bound. Reading retained streams does not alter their conditioned law. This proves the assertions.

At \(j=4\) the insertion branches use \(W_-=0\) and the fixed triple law. For \(m=0\) the extra acceptance power is identically one. In the placement experiment the cancellation across j uses \(m=N-j\) and the resulting common exponent \(N-4\). Using the unweighted j-site reference for every possible j in a mixture would generally leave a j-dependent integral. The exact density conditioning claim is restricted to the displayed small-volume range. No ordinary-event sampler at a null equality is invoked.
