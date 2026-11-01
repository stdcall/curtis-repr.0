#import "common.typ": cd, edge, node
#import "../main-defs.typ": lmodule

#let injective-extension(completed: false, criterion: false, ideal: false) = {
  let left-node = if criterion { $H$ } else if ideal { $L$ } else { $P$ }
  let right-node = if criterion {
    if completed { $K.$ } else { $K$ }
  } else if ideal { $lmodule(A, A)$ } else { $R$ }
  let labels = not criterion and not ideal
  let extension = if completed {
    (
      edge(
        (2, 0),
        (1, 1),
        if labels { $eta'$ } else { none },
        if labels { "-->" } else { "->" },
        label-side: left,
      ),
    )
  } else { () }
  cd(
    cell-size: (12mm, 12mm),
    node((0, 0), $0$),
    node((1, 0), left-node),
    node((2, 0), right-node),
    node((1, 1), $M$),
    edge((0, 0), (1, 0), "->"),
    edge((1, 0), (2, 0), if labels { $i$ } else { none }, "->"),
    edge(
      (1, 0),
      (1, 1),
      if labels { $eta$ } else { none },
      "->",
      label-side: right,
    ),
    ..extension,
  )
}
