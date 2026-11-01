#let cover() = {
  let red = rgb("7b2326")
  let gold = rgb("ead6a2")
  page(
    width: 152mm,
    height: 229mm,
    margin: 0pt,
    numbering: none,
    header: none,
    footer: none,
    fill: red,
  )[
    #counter(page).update(0)
    #set text(font: "Libertinus Serif", fill: gold)
    #place(top + center, dy: 48mm)[
      #align(center)[
        #set text(size: 29pt)
        #set par(leading: 4pt)
        #smallcaps[Representation Theory] \
        #smallcaps[of Finite Groups] \
        #smallcaps[and Associative Algebras]
      ]
    ]
    #place(top + center, dy: 115mm)[
      #align(center)[
        #set text(size: 22pt)
        #set par(leading: 4pt)
        #smallcaps[Charles W. Curtis] \
        #smallcaps[Irving Reiner]
      ]
    ]
    #place(top + center, dy: 177mm)[
      #text(size: 14pt)[#smallcaps[AMS Chelsea Publishing]]
    ]
    #place(bottom + center, dy: -16mm)[
      #align(center)[
        #grid(
          columns: (auto, auto),
          align: horizon,
          column-gutter: 2pt,
          text(size: 17pt)[AMS],
          text(size: 7pt)[#smallcaps[American \
            Mathematical \
            Society]],
        )
      ]
    ]
  ]
  pagebreak()
}
