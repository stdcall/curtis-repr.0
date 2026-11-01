#import "@preview/cetz:0.5.2": canvas, draw

#let young(rows) = canvas(length: 1em, {
  import draw: content, rect, set-style
  set-style(content: (
    wrap: text.with(
      top-edge: "bounds",
      bottom-edge: "bounds",
    ),
  ))
  for (i, row) in rows.enumerate() {
    for (j, value) in row.enumerate() {
      rect(
        (1.4 * j, -0.85 * i),
        (1.4 * (j + 1), -0.85 * (i + 1)),
        stroke: 0.4pt,
      )
      if value != none {
        content((1.4 * (j + 0.5), -0.85 * (i + 0.5)), math.equation(str(value)))
      }
    }
  }
})

#let partition-example() = grid(
  columns: 4,
  column-gutter: 1em,
  align: center + horizon,
  [$9 = 3 + 3 + 2 + 1$],
  young(((none, none, none), (none, none, none), (none, none), (none,))),
  young(((1, 2, 3), (4, 5, 6), (7, 8), (9,))),
  young(((1, 3, 5), (4, 8, 9), (2, 6), (7,))),
  [], [table], grid.cell(colspan: 2)[diagrams],
)
