# TRANSFER T31 · Total positivity in the proportional vertex tail

26 December 2026. Take the solid unit three-ball in normalized volume. Use TRANSFER T30 (1), including its definition of \(z=k^2/d_*\). With \(P_j\) the all-vertex probability for j iid points and \(L_j\) the moment of covered fraction conditional on this event, set
\[
      A_j=P_j L_j(N-j)/j!,\qquad B_j=j! A_j,\qquad
      p_j=\Pr(V_N=j)=\frac{N!}{(N-j)!} A_j\quad(j\le N).
\]
Here N tends to infinity through integers, \(p_j=0\) for \(j>N\). For \(A,B\) retain the signed powers also above N. Fix \(0<c<1<C\) and positive integers d and r.

## 1. Statements

For all sufficiently large N and \(a=A,B,p\), take any minor of order at most r of the Toeplitz array
\[
                             (a_{i-j})_{i,j\in\mathbb Z}
\]
in increasing rows and columns. Require all its indices \(i-j\) in \([cN,CN]\) for \(A,B\), or at least \(cN\) for p. Its determinant is strictly positive whenever the diagonal entries are positive and zero otherwise.

Define the Jensen polynomial of degree at most d by
\[
                     J_{k,d}(X)=\sum_{j=0}^d\binom dj a_{k+j} X^j .
\]
For \(cN\le k\le CN\) for \(A,B\), and \(cN\le k\le N\) for p, it has only simple negative zeros, with the convention that a nonzero constant has none.

Here are precise local limits. In the p case first suppose \(m=N-k\to\infty\). Use
\[
 \begin{array}{c|ccc}
        a&A&B&p\\ \hline
        \beta& 1/z& k/z&m/z\\
        \sigma^2&2/k&1/k&2/k+1/m .
 \end{array}
\]
Throughout the indicated ranges,
\[
 \boxed{
 \begin{split}
 \det(a_{k+i-j})_{0\le i,j<r}
       &\sim a_k^r\sigma^{r(r-1)}\prod_{j=0}^{r-1} j!,\\
 \sigma^{-d} a_k^{-1} J_{k,d}((\sigma X-1)/\beta)
                   &\longrightarrow {\rm He}_d(X).
 \end{split}}                                                        \tag{1}
\]
The polynomial convergence is coefficientwise to the monic probabilists' Hermite polynomial. For p and m fixed, including zero, put \(q=\min(d,m)\). Then
\[
 \boxed{
 \begin{split}
 \frac{\det(p_{k+i-j})_{0\le i,j<r}}{p_k^r}
       &\longrightarrow\prod_{j=0}^{r-1}\frac{j!\,m!}{(m+j)!},\\
 p_k^{-1} J_{k,d}(zX)&\longrightarrow
                   q! X^q L_q^{(|m-d|)}(-1/X)
 \end{split}}                                                        \tag{2}
\]
with generalized Laguerre polynomials. Orders are fixed before the limit. These conclusions concern the proportional upper range and its right endpoint. They give no real-rootedness assertion for the full count generating polynomial.

## 2. A smooth local ratio

In the setting of (1), for any fixed H and desired integers \(p_0,J_0>0\), there are smooth functions f on \([-1,1]\) depending on the parameters such that for integers \(|s|\le H\)
\[
 \frac{a_{k+s}}{a_k\beta^s}
     =f(\sigma s)+o(\sigma^{J_0}),\qquad
                     f(v)\longrightarrow e^{-v^2/2}\ \text{in } C^{p_0}. \tag{3}
\]
For the contribution of A use the function in T30 (1) at \(v/(\sigma\sqrt k)\), charge \(N/k-1\) in a fixed compact subset of \((-1,\infty)\), and a sufficiently large precision order. This contributes
\[
                    -v^2/(k\sigma^2)+o_{C^{p_0}}(1)
\]
to the smooth log ratio and costs an arbitrarily high power on the required lattice. This uses \(\sigma\ge k^{-1/2}\). In every case \(J_0\) and the smoothness order can be chosen independently.

For B the factorial correction is the log of \((k+s)!/(k! k^s)\). At fixed s expand \(\sum_{i=1}^{s}\log(1+i/k)\) through any fixed order L, using oriented integer sums for negative s. The first term is \(s(s+1)/(2k)\). At order \(l\ge2\) it gives a polynomial in s of degree \(l+1\) divided by \(k^l\) with fixed coefficients. Indeed the finite difference of the sum is a polynomial of degree l and its value at zero is fixed. Now set \(s=v/\sigma\) in each retained polynomial. The resulting contribution in \(C^{p_0}\) is \(v^2/(2k\sigma^2)+o(1)\). The original Taylor error on the specified finite set is \(O_H(k^{-L-1})\). For p use the log of \(m!/((m-s)!m^s)\) in exactly the same way, summing \(\log(1-i/m)\) from zero through \(s-1\). This gives \(-v^2/(2m\sigma^2)+o(1)\) since \(\sigma\ge m^{-1/2}\), with error \(O_H(m^{-L-1})\) on the lattice. These oriented sums agree with both factorial ratios also at negative s. Taking \(2L>J_0\) and exponentiating proves (3).

## 3. Consecutive rows and columns

Divide by \(a_k\) and remove \(\beta^{i-j}\) by row and column scaling. The determinant multiplier from these geometric factors is one. Replace row i by its forward difference of order i starting at zero, using the original rows, and do the same with columns. Both triangular transformations have diagonal one. Divide row i by \(\sigma^i\) and column j by \(\sigma^j\). Choose \(J_0,p_0>2r\) in (3). By the integral formula for differences and smooth convergence, the new entries tend to
\[
              \left.\partial_x^i\partial_y^j e^{-(x-y)^2/2}\right|_{x=y=0}.
\]
Factoring the kernel as \(e^{-x^2/2} e^{xy} e^{-y^2/2}\) gives determinant \(\prod_{j<r}j!\) since the two single-variable factors act by unit triangular matrices on derivatives. This proves the first line of (1).

In the bounded m case use T30 itself at fixed s, which gives
\[
               z^s p_{k+s}/p_k\longrightarrow m!/(m-s)!
\]
where a reciprocal factorial at a negative integer is zero. In column j pull out \(m!/(m+j)!\). The remaining entries are falling factorials \((m+j)_{\underline i}\), monic polynomials of degree i at \(m+j\), including zeros for \(i>m+j\). Their determinant is the Vandermonde \(\prod_{j<r}j!\). This proves the first line of (2).

## 4. Arbitrary minors with a support boundary

We give the matrix argument for clarity at the boundary. In a finite rectangular array let the positive entries in each column form an initial segment of the rows, with these segments nested increasingly from left to right. All other entries are zero. A minor with a zero on the selected diagonal is forced to vanish, since at that diagonal place the selected columns up to it have too few available rows. Suppose all minors of order at most r on consecutive rows and consecutive columns with positive diagonal are strictly positive. We prove the same for arbitrary rows and columns.

Induct on r, with order one immediate. Lower orders hold in full. First take r consecutive columns and arbitrary r rows with positive diagonal. Keep all rows in the interval they span. Divide each row by its entry in the last of these columns, which is positive. Delete that column after taking each row minus its successor, giving an array with one fewer row and one fewer column. A consecutive minor of size l of this array equals the minor in the normalized array on the corresponding \(l+1\) consecutive rows, the chosen l columns and the last column. This follows by row differences and expansion at the final column. The sign is positive for positive diagonal and zero otherwise, by the induction hypothesis if \(l+1<r\) and the original consecutive assumption if \(l+1=r\). In particular the order-one cases give the same support pattern inherited from the earlier row of each pair. The new array therefore satisfies the induction hypothesis through order \(r-1\). For the selected rows of the normalized array, taking consecutive differences between selected rows and expanding at the last column gives a determinant whose rows are sums over disjoint consecutive intervals of this new array. All terms are nonnegative by induction and choosing the first row in each interval gives a positive term.

Now take r arbitrary rows and r arbitrary columns with positive diagonal. Retain the selected rows and the entire interval of columns. Divide each column by its positive first entry. Take each column minus its predecessor, dropping the first column and first row. The same determinant identity now uses the first row and consecutive columns of the normalized array. For order r this is justified by the preceding paragraph, and for smaller orders by induction. The positive pattern is inherited from the later column of each pair. Apply induction to this difference array, sum over the gaps between selected columns and choose the last difference in each gap to get a positive term. This finishes the proof of the matrix assertion.

In the Toeplitz application the entire rectangle spanned by any permitted minor still lies in the permitted range. Every consecutive minor with positive diagonal is positive for large N by (1)–(2), uniformly by passage to subsequences with fixed m or \(m\to\infty\) in the p case. The signed moments defining A and B have no zeros at the upper boundary. The matrix assertion now applies.
## 5. Zeros at fixed degree

In (3) take \(p_0,J_0>d\). At each fixed real X the rescaled polynomial in (1) is, up to \(o(1)\), \((-1)^d\) times the order d forward difference at zero with step \(\sigma\), divided by \(\sigma^d\), of
\[
             f(v)\exp\big(v\log(1-\sigma X)/\sigma\big).
\]
Its limit is \((-1)^d\) times the dth derivative at zero of \(e^{-v^2/2-Xv}\), equal to \({\rm He}_d(X)\). Evaluation at \(d+1\) distinct points proves coefficient convergence. With m fixed the direct ratio limit of §3 gives
\[
 \sum_{j=0}^q \binom dj \frac{m!}{(m-j)!}X^j
                       =q!X^q L_q^{(|m-d|)}(-1/X)
\]
by expanding the Rodrigues formula \(L_q^{(b)}(x)=e^x x^{-b}(d/dx)^q(e^{-x}x^{q+b})/q!\).

For completeness the limiting Hermite polynomial has d distinct real zeros, and the Laguerre polynomial has q distinct positive zeros. Indeed the Rodrigues formulas, with \({\rm He}_d(x)=(-1)^d e^{x^2/2}(d/dx)^d e^{-x^2/2}\), imply orthogonality to every polynomial of smaller degree by integration by parts against the respective positive weights \(e^{-x^2/2}\) on the real line and \(x^b e^{-x}\) on the positive half-line. The boundary terms vanish for \(b\ge0\). Fewer sign changes would contradict orthogonality by taking the product of linear factors at the sign changes. Thus in either case disjoint sign brackets capture the full degree for large N. The original zeros in (1) are negative since the limiting brackets are bounded and \(\sigma\to0\). In (2) the reciprocal substitution gives negative brackets directly and the degree is exactly q. As before the subsequence argument gives a uniform onset in the stated sense.
