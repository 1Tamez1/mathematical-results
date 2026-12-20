#import "style.typ": *

== A second construction using polynomial evaluation <sec-poly>

Here is an alternative proof of the positive-noise upper bound with a finite arithmetic decoder. It combines the interpolation idea of the original §3 with the small family and transition times of #seeq(21). The signal itself is an explicit finite sum. We keep $a,j,s,K,H,P,S,Q,sigma$ as above. Replace the constants and the width by
$ C_s=1+sum_(i=0)^(s-1) k^i, quad D=16r k C_s K, quad W=C_s B, quad A=sigma W. $
Use the same projection fallback for $R<=D$ and otherwise $B=floor(R/D)$. Again $S Y<=2K L$ for $Y=R a delta$. Thus $A(a+2)<=12 C_s Y/D<=1$ and $2 A r a Q<=8 r k C_s S Y/D<=L$.

#lead[Levels and interpolation]
For $t$ a nonnegative integer put $d_(i)(t)=floor(t/B^i) mod B$. Define the polynomial and the level index on channel $ell$ by
$ U_(t)(X)=sum_(i=0)^(s-1) d_(i)(t) X^i, quad J_(ell)(v)=W v_ell+U_(T(v))(ell+1). $
The evaluation is in $[0,W)$, even on shifted vectors outside the digit range. For each channel separately set
$ theta_i= max{0,min{1,Q(a x_i-q_i)-I_(i ell)}}, quad f_(ell)(x)=sigma bb(E) J_(ell)(q+b), $
where the average is over independent bits $b_i$ of means $theta_i$. This notation specifies a sum with $2^r$ terms. No bits are drawn by the device. For every $x$ we have $A q_ell<=f_(ell)(x)<=A(q_ell+2)$. On a survivor $b=e^ell$ with probability one, so the signal equals $sigma J_(ell)(q^ell)$.

For fixed $I=I_(i ell)$ the mean $q_i+theta_i$ is continuous, nondecreasing and $a Q$-Lipschitz along its axis. In each bin the mean rises by one during a single slot. The limits at a bin change coincide since $0<=I<I+1<=Q$. To compare two inputs, couple the two bits on each axis using the same uniform threshold. In finite terms their joint weights for $(1,1)$ and $(0,0)$ are the minimum of their means and one minus the maximum, with the remaining mass given to the ordered pair dictated by the larger mean. Take the product over the axes. For each axis the two shifted integers are ordered almost surely, by the bins if different and by the thresholds otherwise. Their expected absolute gap is exactly the absolute gap of their means. Finally
$ sigma abs(J_(ell)(v)-J_(ell)(w)) <= 2 A sum_i abs(v_i-w_i). $
Indeed a distinct integer vector pays at least one unit in the sum, enough for the entire change of the remainder. Averaging proves the bound $2 A r a Q$ on the Lipschitz constant, including across simultaneous bin changes.

#lead[Carries]
Send the fields in #seeq(24) and $s$ extra bits on each channel. For $t=T(q)$ and $d=T(e^ell)$ these are the carries $c_1,dots,c_s$ defined by
$ c_i=ind_{(t mod B^i)+(d mod B^i)>=B^i}, quad
  d_(i)(t+d)+B c_(i+1)=d_(i)(t)+d_(i)(d)+c_i. $
Here $c_0=0$. The identity follows by dividing the sum by $B^i$ and by $B^(i+1)$ and subtracting the quotient identities. Thus the known shifts and carries determine the difference $U_(t+d)-U_t$, including its highest coefficient. This also handles $B=1$.

#lead[Direct decoding]
For each received coordinate put $z_ell=floor(y_ell/delta)$, possibly negative. The signal bounds and the floor inequality give
$ 4 W q_ell <= z_ell+2, quad z_ell<=4 W(q_ell+2)+1, quad
  z_ell-1<=4 J_(ell)(q^ell)<=z_ell+2 quad "on survivors". $
The first two inequalities apply even on erasures. Thus $u_ell=floor(max{0,z_ell+2}/(4W))$ lies between $q_ell$ and $q_ell+2$, since $3<4W$. If the transmitted residue is $b_ell$, return $u_ell-((u_ell+9-b_ell) mod 9)$ as the coarse bin, truncating at zero. This returns $q_ell$ for every allowed reading, including ties.

On each surviving channel the last interval has width three, so $floor(max{0,z_ell+2}/4)=J_(ell)(q^ell)$. Reduce modulo $W$ and subtract the known signed sum
$ sum_(i=0)^(s-1)(d_(i)(d)+c_i-B c_(i+1))(ell+1)^i. $
Call the result $v_ell$. It equals $U_(t)(ell+1)$. Write $V$ for the surviving indices and evaluate
$ T_0=sum_(ell in V) v_ell product_(i in V, i!=ell) (B-i-1)/(ell-i). $
This is exact rational arithmetic with nonzero denominators. Replacing $B$ in this display by an indeterminate gives a polynomial of degree below $abs(V)$ agreeing with $U_t$ at all $abs(V)$ nodes. Since $abs(V)>=s$, the root bound gives equality. In particular $T_0=U_(t)(B)=t mod B^s$. The argument allows $B$ itself to be a node. Add $B^s$ times the transmitted quotient to recover $t$, and read its digits in base $a+1$. Divide all the recovered bins by $a$.

The decoder is total. On arbitrary packets use the nonnegative part of the numerator of the reduced fraction for $T_0$, and, for a cube-valued decoder, clip the final output. All decisions use only the packet and integer readings, so the decoder is Borel. An independent check scans possible bin vectors with the transmitted fields and the displayed inequalities. It gives the same answer on every required input by uniqueness. The alphabet bound #seeq(19) now has the extra factor $2^(k s)$ and the new $D$. Neither changes the rate. The same exceptional sets give the same seed count, so #seeq(25) completes this alternative proof. #done
