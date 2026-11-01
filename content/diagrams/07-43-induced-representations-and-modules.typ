#import "common.typ": cd, edge, node

#let outer-induction-factorization() = cd(
  cell-size: (14mm, 36mm),
  node(
    (1, 0),
    $
      (K G_1 ⊗ K G_2) \
      ⊗_(K H_1 ⊗ K H_2) (L_1 hash L_2) \
      =(L_1 hash L_2)^(G_1 times G_2)
    $,
  ),
  node((0, 1), $(K G_1 ⊗ K G_2) times (L_1 hash L_2)$),
  node(
    (2, 1),
    $
      (K G_1 ⊗_(K H_1) L_1) \
      hash (K G_2 ⊗_(K H_2) L_2) \
      =L_1^(G_1) hash L_2^(G_2)
    $,
  ),
  edge((0, 1), (1, 0), $t$, "-->"),
  edge((1, 0), (2, 1), $eta'$, "-->"),
  edge((0, 1), (2, 1), $eta$, "->", label-side: right),
)
