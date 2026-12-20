#import "style.typ": *
#let phase-figure() = block(width:100%,breakable:false,above:10pt,below:10pt)[
  #set text(size:9pt,fill:quiet)
  #let unit-x = 48mm
  #let unit-y = 13mm
  #let point(x,y) = (10mm + x * unit-x, 45mm - y * unit-y)
  #let ln(x0,y0,x1,y1,stroke) = line(start:point(x0,y0),end:point(x1,y1),stroke:stroke)
  #let at(x,y,body) = place(top+left,dx:point(x,y).at(0),dy:point(x,y).at(1),body)
  #let tick(x,body) = at(x,0,box(inset:(top:3.5pt), width:0pt,
    place(top+center,body)))
  #let ytick(y,body) = at(0,y,box(width:0pt,
    place(top+right,dx:-5pt,dy:-4.3pt,body)))
  #block(width:100%,height:53mm)[
    #let guide=(paint:fine, thickness:.44pt)
    #for y in (1,2,3) {place(top+left,ln(0,y,2.85,y,guide))}
    #for (x,y) in ((0.4,1.8),(1.2,2.6),(2.4,3)) {
      place(top+left,ln(x,0,x,y,(paint:fine,thickness:.7pt,dash:"dashed")))
    }
    #place(top+left,ln(0,0,0,3.2,.6pt+quiet))
    #place(top+left,ln(0,0,2.85,0,.6pt+quiet))
    #place(top+left,ln(0,.6,2.85,.6,(paint:clay,thickness:.72pt,dash:"dotted")))
    #for (x0,y0,x1,y1) in ((0,.6,.4,1.8),(.4,1.8,1.2,2.6),(1.2,2.6,2.4,3),(2.4,3,2.85,3)) {
      place(top+left,ln(x0,y0,x1,y1,1.65pt+sea))
    }
    #for (x,y) in ((0.4,1.8),(1.2,2.6),(2.4,3)) {
      at(x,y,place(top+left,dx:-2.3pt,dy:-2.3pt,circle(radius:2.3pt,fill:sea)))
    }
    #ytick(0,[$0$])
    #ytick(.6,[#text(fill:clay)[$0.6$]])
    #for y in (1,2,3){ytick(y,[$#y$])}
    #tick(.4,[$0.4$])
    #tick(1.2,[$1.2$])
    #tick(2.4,[$2.4$])
    #at(-.14,3.5,[$E$])
    #at(2.89,.12,[$beta$])
    #at(.04,1.94,[#text(fill:sea)[$j=1$]])
    #at(.65,2.67,[#text(fill:sea)[$j=2$]])
    #at(1.65,2.68,[#text(fill:sea)[$j=3$]])
    #at(2.43,2.77,[#text(fill:sea)[All points]])
    #at(1.82,.48,[#text(fill:clay)[Volume exponent]])
  ]
  #set par(leading:.49em)
  #smallcaps[Figure 1.] The limiting exponent $E$ for $r=6$, $k=3$, $u=4/5$ and $L=1$.
  The four slopes are $3,1,1/3,0$. The dots are ties at successive stage boundaries.
  The left endpoint shows the limit as $beta$ decreases to zero.
]

