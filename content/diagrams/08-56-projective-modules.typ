#import "common.typ": cd, edge, node

#let projective-lifting(completed: false) = {
  let lift = if completed { (edge((1, 0), (0, 1), "->"),) } else { () }
  cd(
    cell-size: (10mm, 9mm),
    node((1, 0), $M$),
    node((0, 1), $P$),
    node((1, 1), $R$),
    node((2, 1), if completed { $0.$ } else { $0$ }),
    edge((1, 0), (1, 1), "->"),
    edge((0, 1), (1, 1), "->"),
    edge((1, 1), (2, 1), "->"),
    ..lift,
  )
}
