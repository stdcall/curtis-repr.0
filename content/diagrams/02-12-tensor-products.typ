#import "common.typ": cd, edge, node

#let balanced-factorization() = cd(
  cell-size: (22mm, 17mm),
  node((1, 0), $T$),
  node((0, 1), $M × N$),
  node((2, 1), $P$),
  edge((0, 1), (1, 0), $phi$, "->"),
  edge((1, 0), (2, 1), $f^*$, "->"),
  edge((0, 1), (2, 1), $f$, "->", label-side: right),
)

#let tensor-summand-factorization() = cd(
  cell-size: (25mm, 20mm),
  node((1, 0), $M⊗_R N$),
  node((0, 1), $M × N$),
  node((1, 1), $M_1 × N$),
  node((2, 1), $P$),
  edge((0, 1), (1, 0), $t$, "->"),
  edge((1, 0), (2, 1), $g^*$, "-->"),
  edge((0, 1), (1, 1), $(pi_1 × 1)$, "->", label-side: right),
  edge((1, 1), (2, 1), $g$, "->", label-side: right),
)

#let kronecker-block() = table(
  columns: 2,
  align: (right, center),
  stroke: none,
  [], $m_1⊗n_j dots.c m_r⊗n_j$,
  $display(vec(delim: #none, m_1⊗n_k, dots.v, m_r⊗n_k))$,
  $display(
    mat(
      augment: #(hline: (1, 2), vline: (1, 2)),
      #hide($bold(T)$), #hide($bold(T)$), #hide($bold(T)$) "";
      #hide($bold(T)$), beta_(k j)bold(T), #hide($bold(T)$) "";
      #hide($bold(T)$), #hide($bold(T)$), #hide($bold(T)$)
    )
  )$,
)

#let induced-block() = table(
  columns: 3,
  align: (right, center, left),
  stroke: none,
  [], $(i,1)dots.c(i, r)$, [],
  $bold(U)(g)=$,
  $display(
    mat(
      augment: #(hline: (1, 2), vline: (1, 2)),
      *, *, *; *, bold(T)(g_j^(-1)g g_i), *; *, *, *
    )
  )$,
  $display(vec(delim: #none, (j,1), dots.v, (j,r)))$,
)
