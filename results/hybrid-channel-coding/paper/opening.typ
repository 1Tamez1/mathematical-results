#import "style.typ": *
#maketitle[SENDING A PROBABILITY VECTOR \ THROUGH NOISY COORDINATES][
A single Lipschitz map transmits $r$ real coordinates through $k$ bounded outputs, together with a finite message. We determine, up to factors depending only on the dimensions, the least alphabet when the receiver must tolerate every error in a closed ball and the sender may discard a prescribed mass of a known source law. The uniform law witnesses the lower bound for the worst law. When $1<=k<r$, the balance between the exceptional mass and the sensitivity of the map has $k$ distinct stages. We also treat exactly zero noise, a general modulus of continuity, probability simplices, piecewise affine queries with side information, and the congestion of maps of grid skeletons.
]

#heading(level:1, numbering:none, outlined:false)[Introduction]

A sender observes a point $x$ of the cube $[0,1]^r$ and transmits it through $k$ real coordinates and one symbol of a finite alphabet. The real coordinates are the value of a single map of Lipschitz constant $L$ into $[0,1]^k$, used for every symbol. They reach the receiver with an error of size at most $delta$ in each coordinate. The receiver has to recover $x$ to within $epsilon=1/N$, except on a set of probability at most $p$ under the law of $x$. We ask how large the alphabet must be.

If no exception is allowed, the answer follows from known estimates for waists of cubes, see Shi and Tsukamoto in #see(14). Our main result concerns $p>0$. For $1<=k<r$ the least alphabet that suffices for every law is, up to factors depending only on $r$ and $k$,
$ M_p asym max lr({1,N^r delta^k,N^(r-k) min lr({1,min_(1<=j<=k)(N delta E_j)^(s_j)})}), $
where $E_j=max{1,1/(L p^(1/j))}$ and $s_j=k-j+1$. Each $j$ gives the minimum for a range of parameters. The uniform law already requires an alphabet of this order.

The lower bound comes from an overlap inequality for cubical chain maps, in which the mesh may be chosen separately in each degree. For the upper bound we stagger the changes of several integer residues, so that the receiver can still decode while some of them are changing. A finite grid with a fixed law tests all codes with positive noise. At $delta=p=0$ the situation is different. One scalar needs of order $N^(r-1)$ messages for $r>=1$, while two scalars need only one.

Theorem 1 states the result in all cases. #see(3) and #see(4) contain the lower bound and #see(5) the upper bound. The later sections treat the extensions. The main statements have been proved in Lean as well. The file DECLARATIONS.md in the same repository gives the corresponding declarations.

