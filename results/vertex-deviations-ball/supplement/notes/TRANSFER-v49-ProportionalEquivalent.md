# TRANSFER T49 · Sharp proportional vertex probabilities in the solid three-ball

26 December 2026. We give the equivalent with all powers and the constant factor, including when half the points are vertices. The same six numbers work for every fixed positive fraction of vertices. They have independent limits from a finite angular sum using only volume powers zero, one and two. The volume law under either count conditioning also has a constant correction in each fixed cumulant.

## 1. Statements

Let \(V_N,U_N\) denote the number of hull vertices and the fraction of volume covered by N independent volume-uniform points in the solid three-ball. Write
\[
 P_k=\Pr(V_k=k),\qquad Q_k=\mathcal L((X_1,\ldots,X_k)\mid V_k=k),
       \qquad L_k(p)=E_{Q_k} U_k^p .
\]
Use the labelled constants of CELL P688 (2), S702 (1),
\[
 D=12\pi c_3,\quad \kappa=9h_*/2,\quad \alpha,\quad C_*,
       \qquad \ell=26/9-\alpha,\qquad d_*=D/e .
\]
Here \(h_*>0\) and \(1/40<\alpha<8/9\), hence \(\ell>2\). Use two more constants
\[
 \begin{split}
 C&=\lim_{j\to\infty}
       \big(E_{Q_j}[j(1-U_j)]-3h_*j^{1/3}-\ell\log j\big),\\
 \beta&=\ell-\lim_{j\to\infty}
       \big(\operatorname{Var}_{Q_j}[j(1-U_j)]-h_*j^{1/3}\big),\\
 A_{\rm vol}&=C+\ell+\beta .
 \end{split}                                                          \tag{1}
\]
The two limits have power errors. Section 5 specifies all six numbers by finite sums without the original probabilities as inputs. All logarithms are natural unless a base is displayed.

**Volume moment.** For q in any fixed compact interval inside \((0,\infty)\), define
\[
 \mathcal L_k(q)=
 -\kappa k^{1/3}(q^{2/3}-1)
      -(q-1)(\ell\log k+A_{\rm vol})+(\ell q+\beta)\log q .
\]
Then uniformly for large integer k and some \(\eta>0\),
\[
 \boxed{\quad \log L_k(k(q-1))=\mathcal L_k(q)+O(|q-1| k^{-\eta}).\quad}     \tag{2}
\]
For every fixed positive derivative order in q the error is \(O(k^{-\eta'})\) with some \(\eta'>0\) possibly depending on the order.

**Local and upper tail probabilities.** Put \(q=N/k,\ m=N-k\). Uniformly over the actual integers \(k\to\infty,\ 0\le m\le A k\) for any fixed \(A>0\), for some \(c>0\),
\[
 \boxed{\begin{split}
 \Pr(V_N=k)
   &=\binom Nk (D/k)^k
       k^{\,\alpha-\ell(q-1)} q^{\,\ell q+\beta}
       \exp\{-\kappa(kq^2)^{1/3}+C_*-(q-1)A_{\rm vol}\}
          \left(1+O(e^{-c(\log k)^{2/3}})\right),\\
 \frac{\Pr(V_N\ge k)}{\Pr(V_N=k)}
   &=1+\frac{d_*m}{(k+1)^2}\big(1+O(k^{-1/3})\big).
 \end{split}}                                                         \tag{3}
\]
In particular at \(N=2k\) the local mass and the upper tail are both equivalent to
\[
 \boxed{\quad
   \frac{2^{2\ell+\beta}}{\sqrt\pi}\, e^{C_*-A_{\rm vol}}\,
       k^{\alpha-\ell-1/2}
       \left(\frac{4D}{k}\right)^k
             \exp\{-2^{2/3}\kappa k^{1/3}\}.
 \quad}                                                               \tag{4}
\]
The additional log cost of the volume factor here is
\(-\kappa(2^{2/3}-1)k^{1/3}-\ell\log k+(2\ell+\beta)\log2-A_{\rm vol}+O(k^{-\eta})\).
The ratio statement in (3) compares the actual probabilities. Its small increment cannot be inferred by dividing two formulas at the precision of the first line.

**Cumulants.** Let \(Z=k(1-U)\), \(W=-k\log U\). Use either the prescribed k-point law \(Q_k\) tilted by \(U_k^{k(q-1)}/L_k(k(q-1))\), with \(U=U_k\) and the q range of (2), or the N-point law with \(U=U_N,\ q=N/k\) in (3), conditional on \(V_N=k\) or \(V_N\ge k\). For either \(Y=Z,W\) and each fixed positive integer r,
\[
 \boxed{\begin{split}
  \operatorname{cum}_r Y&=(-1)^r\partial_q^r\mathcal L_k(q)+O(k^{-\eta_r}),\\
  E Y&=3h_*(k/q)^{1/3}+\ell\log(k/q)+C+\beta(1-1/q)+O(k^{-\eta_1}),\\
  \operatorname{Var}Y&=h_*k^{1/3}q^{-4/3}+\ell/q-\beta/q^2+O(k^{-\eta_2})
 \end{split}}                                                         \tag{5}
\]
for some \(\eta_r>0\). The derivatives act on the displayed smooth function before specializing q. No derivatives of integer-valued data are required.

The results apply to nonsingular affine images with the same coefficients. Rates and onsets are implicit. Use CELL P688 (2), G689 (1)–(5) and S702 (1), TRANSFER T1 §2, T2 (3), T4 (1)–(2) with §§2–3,7, T17 (1) with §4, T18 (1), T29 (1),(6),(8), T33 (1)–(4) with §4, T45 (1)–(2) and T48 (1). All grand inputs use activity \(et^2/D\) against volume probability with count factorials. We first use \(C=3(K-C_D)\) of T29 and the averaged covariance definition of \(\beta\) in T33. Their descriptions (1) follow in §4.
## 2. Why a fixed function of the ratio suffices

Enlarge the compact interval to include 1 in its interior. In the successful grand law at real t weighted by \(\exp(-at(1-U))\) use \(a=q-1\) and
\[
             \mathcal D(t,a)=E_{t,a}[t(1-U)]-3h_*(t/q)^{1/3}.
\]
The two comparisons required in T33 (3) are now available. First T45 gives \(C_0(t,a)=-(4/9)\log(t/q)+C_D+O(t^{-\gamma})\), with the first partial charge derivative at fixed t. Second T48 (1) gives the signed comparison of \(qB(qx,q-1)\) with \(B(\tau x,0)\), uniformly for \(1\le\tau\le2\). This last assertion concerns signed integrals on every subinterval of \([T,2T]\) in \(dx/x\), with no division by the logarithmic length.

For clarity, the limiting covariance in this application of T33 (4) is
\[
             \beta=6\lim_{T\to\infty}
                    \frac1{\log2}\int_T^{2T} B(x,0)\frac{dx}{x}
                          -\frac89 .
\]
The variation in \(\tau\) at zero charge is essential. As shown in T33 §4 it compares the integrals on \([uT,vT]\) and \([u\tau T,v\tau T]\) for \(1\le u\le v\le2\), with a power error. Summing over successive doublings and a possible last shorter step gives a continuous uniform limit independent of the starting scale. By scale invariance and additivity it is a constant times \(\log(v/u)\). Then T45 (2) gives \(q(d/dq)\mathcal D(qx,q-1)\) equal to \(\beta/q\) with the same type of signed error. Here x is fixed in the derivative. Integrating from one uses T29 (1) for the value there. The bound on the log-size derivative in T29 (6) converts signed to pointwise control for the resulting discrepancy, by taking a sufficiently small inverse power as interval length in log size. Thus T33 (4) gives
\[
 \mathcal D(t,q-1)=\ell\log(t/q)+C+\beta(1-1/q)+O(t^{-\eta}) .          \tag{6}
\]
This inference did not require a pointwise asymptotic for B.

Every fixed number of q derivatives of the remainder of (6) at fixed t still has power decay. Indeed each such derivative has a subpower bound by T29 (6). For derivative r use a one-sided or interior rth difference divided by the rth power of a step \(t^{-\eta/(r+1)}\). The error from the difference approximation is bounded by the step times the subpower bound for derivative \(r+1\), and the quotient itself by \(O(t^{-\eta/(r+1)})\). One may work throughout on an enlarged compact.

In particular T18 (1) with its differentiated remainder, equivalently the first equality with \(\mathcal D\) in T29 (8), gives
\[
   -\partial_q\log L_k(k(q-1))
           =3h_*(k/q)^{1/3}+\mathcal D(k,q-1)+O(k^{-1/3})
\]
with each fixed number of derivatives at this precision for the extraction error. The grand parameter here is k, with the charge factor varying at fixed k. Insert (6) and integrate from one. The initial value of the logarithm is zero, and the integrated leading term uses \(9h_*/2=\kappa\). The integral of the residual with negative sign is
\[
      -(q-1)(\ell\log k+C)+\ell(q\log q-q+1)-\beta(q-1-\log q).
\]
This gives exactly (2), including its derivative estimates.

## 3. Count conditioning and the upper tail

By T1 §2, for \(k\ge4\),
\[
             \Pr(V_N=k)=\binom Nk P_k L_k(m).
\]
Indeed each choice of k labels must give a successful hull, and every remaining point must fall in it. The label events are disjoint up to null sets. In particular at \(m=0\) the identity gives \(P_k\), and at one extra point it gives \((k+1)P_k E_{Q_k}U_k\). At \(N=5\) this is the simplex identity \(5E_{Q_4}U_4=1-P_5\). For general m the law of the hull given exactly k vertices is the power tilt of \(Q_k\).

Insert P688 (2) and (2) above. The stretched exponent combines to \(-\kappa k^{1/3}q^{2/3}\). The logarithmic powers give \(\alpha-\ell(q-1)\), and the remaining constants give precisely the first line of (3). The power error is absorbed by the P688 error. The ratio in (3) is T2 (3) with the actual m, using zero increment when \(m=0\). Stirling's formula for \(\binom{2k}k\) now gives (4). A check on the change of regime in (2) comes from Taylor expansion at one. For \(m/k^{2/3}\to b\) finite and nonnegative one gets \(L_k(m)\to e^{-3h_* b}\). At a fixed positive \(m/k\) the nonlinear exponent and the polynomial loss both matter.
## 4. Constant corrections to the conditional volume law

The prescribed W under the power tilt has cumulant generating function near zero
\[
           \log L_k(k(q-1-u))-\log L_k(k(q-1))
\]
in variable u. These powers are in the finite-moment interior for all large k by T18. The first line of (5) for W now follows from (2) with derivatives. In particular every fixed cumulant has size \(O(k^{1/3})\). Direct differentiation gives the next two lines.

The same assertions hold for Z with an additional \(O(k^{-1/3})\) error at every fixed order. Here are details accounting for the cancellations needed at higher orders. Write \(R=k^{1/3}\). Every fixed absolute moment of order j of W is \(O_j(R^j)\) by nonnegativity and the moment partition formula. For fixed r and positive integers \(j_1,\ldots,j_r\) of sum b,
\[
       |\operatorname{cum}(W^{j_1},\ldots,W^{j_r})|
                                      =O_b(R^{b-r+1}).
\]
Indeed expand the cumulant by partitions of the r groups, then each moment by partitions of the individual b entries. A partition of the b entries survives exactly if it connects the r groups. If its induced grouping has l components, its coefficient is the sum of \((-1)^{|P|-1}(|P|-1)!\) over partitions P of these l components. This is one for \(l=1\) and zero otherwise by the cumulants of the constant one. A connecting partition with d blocks has \(d\le b-r+1\), since a block of size j can reduce the number of components by at most \(j-1\). This proves the bound.

Use \(Z=k(1-e^{-W/k})\) and its Taylor polynomial in W of degree \(d_0=r+2\) with remainder at most \(W^{d_0+1}/(k^{d_0}(d_0+1)!)\). In fixed norms the polynomial has size \(O(R)\) and the remainder \(O(R(R/k)^{d_0})\). By the partition formula and Hölder its insertion into a cumulant of order r costs at most \(O(R^r(R/k)^{d_0})\). For the polynomial terms the leading one is the W cumulant and each of total degree \(b>r\) costs \(O(R(R/k)^{b-r})=O(k^{-1/3})\) by the connecting partition bound. This proves the assertion. Taking \(q=1\) now proves both limits in (1), with the indicated errors, and verifies that the six coefficients used in the theorem are consistently normalized.

It remains to justify the fixed-order statement for the entire upper tail. Put \(p_j=\Pr(V_N=j)\). By T2 (3) at each \(j\ge k\), \(p_{j+1}/p_j\le C_A/k\) for \(j<N\). Thus the mixing weights over \(j=k+i\) are bounded by \((C_A/k)^i\). At each such j the variables of interest with factor k are \(k/j\) times those at factor j, with ratio parameter \(N/j\in[1,1+A]\). Their raw moments of fixed order l are uniformly \(O_l(R^l)\). For \(0\le i\le r+2\) and \(j\le N\) all cumulants up to order r of the scaled variables differ by power errors from the corresponding ones at k. Indeed multiply each explicit leading expression in (5) by \((k/j)^l\) at order l. The differences from changing the size and ratio by these bounded count increments cost \(O_r((R+\log k)/k)\) by smoothness, and the original errors remain power small.

For a direct mixture check take moment series through degree r in a formal variable, and divide every series by the moment series at k. At bounded increments as above the quotient has constant one and all higher coefficients power small, by exponentiating the difference of the truncated cumulant series. At other increments its coefficient of degree l is bounded by \(O_r(R^l)\) by the raw moment bounds and formal series division. Their total contribution is at most \(O_r(R^r k^{-r-3})\). The weighted average of all quotients thus has constant one and higher coefficients power small. Taking the formal logarithm proves (5) for the upper tail.
## 5. Evaluating the coefficients independently

Use the finite rational angular sum \(A_{j,m}\) and mesh \(H_j\) of T4 §§1–3, rejecting a failed test 2 before test 3. Put \(v=4\pi/3\) and define
\[
  \widehat P_j=j! H_j^{3j}v^{-j}A_{j,0},\qquad
  u_{j,l}=\frac{A_{j,l}}{v^l A_{j,0}}\quad(l=1,2).
\]
Use arbitrary defaults on any small inputs with zero denominators or nonpositive logarithm arguments. For integers n tending to infinity solve
\[
  2^i b_n+2^{i/3}c_n+i d_n+e_n
                =\log\widehat P_j+j\log j,\qquad j=2^i n,\quad 0\le i\le3.
\]
Set
\[
  \widehat{\log D}=b_n/n,\quad \widehat\kappa=-c_n/n^{1/3},
\quad \widehat h=2\widehat\kappa/9,\quad
  \widehat\alpha=d_n/\log2,\quad \widehat C_*=e_n-\widehat\alpha\log n,
      \quad \widehat\ell=26/9-\widehat\alpha .
\]
This is the four-size system of G689 (1) with a different finite sum. It is nonsingular, for example by eliminating the affine sequence using second differences and then using \(2\ne2^{1/3}\), both different from one. Complete the construction using only the two fixed powers at n:
\[
 \begin{split}
 \widehat C &= n(1-u_{n,1})-3\widehat h\,n^{1/3}-\widehat\ell\log n,\\
 \widehat\beta&=\widehat\ell+\widehat h\, n^{1/3}
                                -n^2(u_{n,2}-u_{n,1}^2).
 \end{split}
\]
For some positive c the sum
\[
 n|\widehat{\log D}-\log D|+n^{1/3}|\widehat\kappa-\kappa|
      +|\widehat\alpha-\alpha|+|\widehat C_*-C_*|
      +|\widehat C-C|+|\widehat\beta-\beta|
                         =O(\exp(-c(\log n)^{2/3})).                   \tag{7}
\]
Indeed T4 (1) gives errors in \(\log\widehat P_j\) and the two bounded moments of order \(O(\exp(-(\log j)^2))\). P688 (2) in the fixed linear system gives the first four terms of (7), decreasing c to absorb logarithms in the constant term. The factor \(n^2\) in the variance does not exhaust the T4 precision. Apply (1) with its power errors and again absorb logarithmic factors. This proves (7).

For full substitution in (3) take \(p=\lfloor\log_2 k\rfloor\) and \(n=2^{\max(1,p-\lfloor p^{3/5}\rfloor)}\). Then \(8n=o(k)\) and even multiplication of the bound in (7) by \(k/n\) leaves \(O(\exp(-c'(\log k)^{2/3}))\). Hence using the six approximants gives the same relative precision with some \(c'>0\), uniformly on the stated range. If D and \(\kappa\) are kept symbolic, the other four numbers can instead be replaced for an equivalent by taking \(n=2^{\lceil\log_2(p+2)\rceil^2}=k^{o(1)}\), since the remaining amplification is at most \(O(\log k)\).

The full-substitution expression admits deterministic evaluation to additional relative error \(O(k^{-1})\) in
\[
             \exp\left(O\!\left(\sqrt k\,e^{-c''(\log k)^{3/5}}\right)\right)
\]
bit operations for some \(c''>0\). In fact T4 §7 gives an exponent \(O(\sqrt n\,\exp(O(\sqrt{\log n}))\log^2 n)\) at each of the four sizes. All remaining arguments have polynomial bit lengths or can be evaluated to the needed absolute precision with polynomial work. For example compute the four log inputs and \(u_{n,l}\) to absolute error \(k^{-10}\), and use \(O(\log^2 k)\) fractional bits with sufficient integer range for the fixed system and exponents. Rational factors can be combined exactly before taking logarithms. Reduce logarithms by powers of two to \([1,2]\) and use the series for \(2\operatorname{arctanh}((x-1)/(x+1))\), use bisection for cube roots, and scale the exponential argument to a bounded interval by powers of two before Taylor evaluation and repeated squaring. The polynomial amplifications, including \(n^2\) and \(k/n\), are harmless at this precision. A binomial coefficient can be computed exactly. The estimates are asymptotic and give no practical onset.

Finally, nonsingular affine transformations preserve vertex counts, relative hull volumes and the volume-uniform law. All assertions follow on the image body.
