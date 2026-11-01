#import "common.typ": cd, edge, node

#let projective-residue-lifting() = cd(
  cell-size: (12mm, 12mm),
  node((3, 0), $M$),
  node((0, 1), $0$),
  node((1, 1), $P N$),
  node((2, 1), $N$),
  node((3, 1), $overline(M)$),
  node((4, 1), $0$),
  edge((0, 1), (1, 1), "->"),
  edge((1, 1), (2, 1), "->"),
  edge((2, 1), (3, 1), $theta$, "->", label-side: right),
  edge((3, 1), (4, 1), "->"),
  edge((3, 0), (3, 1), $t$, "->"),
  edge((3, 0), (2, 1), $f$, "-->"),
)

#let projective-residue-kernel() = cd(
  cell-size: (12mm, 12mm),
  node((0, 0), $0$),
  node((1, 0), $M'$),
  node((2, 0), $M$),
  node((3, 0), $N$),
  node((4, 0), $0.$),
  edge((0, 0), (1, 0), "->"),
  edge((1, 0), (2, 0), "->"),
  edge((2, 0), (3, 0), $f$, "->"),
  edge((3, 0), (4, 0), "->"),
)
