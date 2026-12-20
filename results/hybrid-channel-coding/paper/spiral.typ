#import "style.typ": *
#block(width:100%,above:10pt,below:10pt,breakable:false)[
  #set text(size:9.55pt, fill:quiet)
  #set par(justify:false,leading:.48em)
  #grid(columns:(50mm,1fr),gutter:5mm,align:horizon,
  block(width:50mm,height:47mm)[
    #let rad = 21mm
    #let at(x,y) = (24mm + 2 * x * rad,23mm - 2 * y * rad)
    #let seg(a,b,s) = place(top+left,line(start:a,end:b,stroke:s))
    #let w(x) = calc.min(x - calc.floor(x), 1 - (x - calc.floor(x))) - .25
    #let pair(t) = at((1+t/4)*w(t),(1+t/4)*w(t+.25))
    #for (p,q) in (((-.5,-.5),(.5,-.5)),((.5,-.5),(.5,.5)),((.5,.5),(-.5,.5)),((-.5,.5),(-.5,-.5))) {
      seg(at(..p),at(..q),.5pt+fine)
    }
    #for i in range(4) {
      let x = w(i/4)
      let y = w((i+1)/4)
      let z = w((i+2)/4)
      seg(at(x,y),at(y,z),.7pt+fine)
      seg(at(2*x,2*y),at(2*y,2*z),.7pt+fine)
      seg(at(0,0),at(2*x,2*y),(paint:fine,thickness:.48pt,dash:"dashed"))
    }
    #for i in range(192) {
      seg(pair(i/64),pair((i+1)/64),(thickness:1.04pt,paint:sea,cap:"round"))
    }
    #for i in range(4) {
      let p = pair(i)
      place(top+left,dx:p.at(0)-1.9pt,dy:p.at(1)-1.9pt,circle(radius:1.9pt,fill:clay))
    }
    #place(top+left,dx:20mm,dy:21mm,[$(1/2,1/2)$])
  ],
  [
    #smallcaps[A planar example.] With $r=1$, $k=2$, $n=3$ and $Q=4$, the signal is
    $ x arrow.r.bar R(3 x,3 x/4), quad 0<=x<=1. $
    The thin diamonds are the two boundaries of the annulus. The heavy curve makes three turns. The dots mark the four inputs $0,1/3,2/3,1$ at angle zero. Their radii separate the turns without a digital branch label. We use small integers here to illustrate the geometry.
  ])
]
