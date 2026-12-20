#let ink = black
#let sea = black
#let clay = black
#let fine = black
#let quiet = black

// Classical journal typesetting, black only.
#let template(short: "Probability vector through noisy coordinates", body) = {
  set document(title: "Sending a probability vector through noisy coordinates",
    author: "Diego Tamez", date: datetime(year: 2026, month: 12, day: 20))
  set page(paper: "a4", margin: (x: 32mm, top: 30mm, bottom: 30mm),
    header: context {
      let p = counter(page).get().first()
      if p > 1 {
        set text(size: 8.5pt)
        if calc.even(p) [#p #h(1fr) DIEGO TAMEZ #h(1fr)]
        else [#h(1fr) #upper(short) #h(1fr) #p]
      }
    },
    footer: context {
      if counter(page).get().first() == 1 { align(center, text(size: 8.5pt)[1]) }
    })
  set text(font: "New Computer Modern", size: 10.6pt, lang: "en", fill: black, hyphenate: true)
  show math.equation: set text(font: "New Computer Modern Math")
  set par(justify: true, leading: .58em, spacing: .58em, first-line-indent: 1.3em)
  set heading(numbering: "1.1")
  show heading.where(level:1): it => {
    v(13pt, weak: true)
    block(sticky: true, above: 14pt, below: 10pt)[#h(1.3em)#text(size: 10.6pt, weight: "bold")[#if it.numbering != none [#counter(heading).display("1.") ]#it.body.]]
  }
  show heading.where(level:2): it => block(sticky: true, above: 12pt, below: 9pt)[#h(1.3em)#text(size: 10.6pt, weight: "regular")[#if it.numbering != none [#counter(heading).display("1.1.") ]#emph[#it.body.]]]
  show raw: set text(size: 9pt)
  show strong: it => emph(it.body)
  set list(indent: 1.3em, body-indent: 6pt, marker: [--])
  set enum(indent: 1.3em, body-indent: 6pt)
  set table(stroke: none, inset: (x:6pt,y:3.5pt))
  body
}
#let title(name, desc) = [#v(8pt, weak: true)#smallcaps[#name] (#desc).#h(4pt)]
#let lead(body) = [#emph[#body.]#h(3pt)]
#let done = [#h(1fr)#box(width:5.6pt,height:5.6pt,stroke:0.45pt+black)]
#let th(body) = body
#let note(body) = block(inset: (x: 1.8em), above: 8pt, below: 8pt, body)
#let eq(n,body) = [#block(above:7pt,below:7pt,width:100%,breakable:false)[
  #set par(first-line-indent: 0pt)
  #grid(columns:(24pt,1fr,24pt),align:(left+horizon,center+horizon,right+horizon),
    [(#n)], body, [])
]#label("eq-"+str(n))]
#let maketitle(titlebody, abstract) = {
  set par(first-line-indent: 0pt)
  v(14mm)
  align(center, text(size: 12pt, weight: "bold", titlebody))
  v(9pt)
  align(center, smallcaps[By Diego Tamez])
  v(4pt)
  align(center, text(size: 9.5pt)[20 December 2026])
  v(8pt)
  block(inset: (x: 2.4em), text(size: 9.4pt, abstract))
  v(6pt)
}
#let mathname(x) = math.op(x)
#let all = math.upright("all")
#let pub = math.upright("pub")
#let lot = math.upright("lot")
#let err = math.upright("err")
#let vol = math.op("vol")
#let rank = math.op("rank")
#let spanop = math.op("span")
#let lip = math.op("Lip")
#let supp = math.op("supp")
#let dist = math.op("dist")
#let diam = math.op("diam")
#let idop = math.op("id")
#let law = math.op("Law")
#let ind = math.bb("1")
#let F2 = $bb(F)_2$
#let cube(d) = $[0,1]^#d$
#let ns = $norm(dot)_infinity$
#let cost = math.op("cost")
#let avg = math.op("avg")
#let cod = math.op("code")
#let caplabel = math.op("cap")
#let sign = math.op("sgn")
#let freq = math.op("freq")
#let ceilq(z) = math.ceil(z)
#let less = $lt.tilde$
#let more = $gt.tilde$
#let asym = $asymp$
#let con = math.op("cone")
#let msg = math.op("msg")
#let obs = math.op("obs")
#let divs = $divides$

#let seeq(n) = link(label("eq-"+str(n)),text(fill:ink)[(#n)])
#let secs=("model","count","overlap","converse","slots","expansion","zero","phases","public","modulus","rank","simplex","skeleton","sources")
#let see(n) = link(label("sec-"+secs.at(n - 1)),text(fill:ink)[§#n])
