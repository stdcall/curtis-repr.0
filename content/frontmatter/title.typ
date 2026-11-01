#import "../main-defs.typ": source

#let title-page() = {
  set page(header: none, footer: none)
  set par(justify: false, first-line-indent: 0pt)
  v(17mm)
  source(1)
  align(center)[
    #text(size: 21pt)[REPRESENTATION THEORY]
    #linebreak()
    #text(size: 16pt)[OF FINITE GROUPS]
    #linebreak()
    #text(size: 16pt)[AND ASSOCIATIVE ALGEBRAS]
    #v(20mm)
    #text(size: 15pt)[CHARLES W. CURTIS]
    #linebreak()
    #text(size: 9pt)[UNIVERSITY OF OREGON]
    #v(9mm)
    #text(size: 15pt)[IRVING REINER]
    #linebreak()
    #text(size: 9pt)[UNIVERSITY OF ILLINOIS]
    #v(1fr)
    #text(size: 11pt)[INTERSCIENCE PUBLISHERS]
    #linebreak()
    #text(size: 8pt)[a division of John Wiley & Sons]
    #linebreak()
    #text(size: 8pt)[NEW YORK · LONDON · SYDNEY]
  ]
  pagebreak()
}
