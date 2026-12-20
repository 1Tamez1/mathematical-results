#import "style.typ": *

== Transfer without changing any tolerance

#title[Theorem 10][A single testing law]
#emph[Let $delta>0$ and use the uniform law on $cal(G)$ in #seeq(4). Write $M_(cal(G))$ for its least passing alphabet, allowing a fraction $p$ of exceptions. For each $r,k$ there is $D>=1$ such that
#eq(39,[$ M_(cal(G))<=M_p<=M_"lot"<=M_"pub"<=D M_(cal(G)). $])
More precisely, success of any $M$-symbol code on at least a $1-p$ fraction of this grid implies a family of $P>=1$ Borel codes with $M'<=D M$ and $p P<=D$. There are Borel exceptional sets for the codes, with each point belonging to at most $p P$ of them. One can take $P=1$ when $p=0$. The grid is independent of $p$ and $M$. The conclusion allows a complete replacement of the original code.
]

#lead[Proof] The first inequality of #seeq(39) uses the test law as a prior. The next two were just proved. For the last and the quantitative statement, when $k>=r$, use #seeq(5) on the grid and the all-points upper bound, with just one seed. When $k<=r$, #seeq(5) and #seeq(16) already imply a lower bound for every passing size, and §§2 and 5 give the required families at the same parameters.

Here is a direct accounting for $r=k+m$, useful because it retains the scale supplied by the mesh. Put $a=ceil(N)$. For $delta>=epsilon$, #seeq(5) pays for #seeq(7) within $2 dot 90^k 9^m$, since $(4 delta a+2)(3 epsilon)(3/delta)<=90$ and $(a+1)3 epsilon<=9$. For $delta<=epsilon$, put
$ D_0=20(2k+3)/eta, quad C_* = 15^m D_0^k/eta, $
where $eta$ is the fixed quota in #see(4). In the first alternative of #seeq(16) we have $(a+1)^m<=C_* M$, so #seeq(7) costs at most $10^k C_* M$. In the second, put
#eq(40,[$ R=(eta epsilon y)/(2(2k+3)), quad 10 epsilon y=D_0 R. $])
Then $(R a delta) T<=eta y$, where $T=(2k+3)/delta$. Since $y<=T$ and $eta^j y^j<=eta y^j<=p(L T)^j$, both inequalities in #seeq(18) hold. Multiplying the middle inequality of #seeq(16) by $(a+1)^m$ gives $(a+1)^m<=C_* M R^s$, using $5 epsilon(a+1)<=15$ and $s<=k$. If $R<=1$, #seeq(7) suffices again. Otherwise Lemma 12 gives at most $(2D_j)^s H (C_*+1) M$ symbols and $p P<=2 binom(r,j)$, where $D_j$ denotes $D$ from that lemma. The maximum over these bounds and one is dimension-dependent only. At $p=0$ the scale alternative is impossible. The factor may also absorb $2 binom(r,j)$ for each eligible $j$ to cover the seed bound. This proves all assertions. #done
