// Commutative diagrams share the book's type and arrow style. Grid nodes
// and maps are supplied by each diagram; distinct arrowheads and dashed
// maps are specified at their edges.
#import "@preview/fletcher:0.5.8": diagram, edge, node

#let cd(..args) = {
  set text(top-edge: "bounds", bottom-edge: "bounds")
  stack(diagram(
    spacing: 0pt,
    node-shape: rect,
    node-inset: 1mm,
    edge-stroke: 0.45pt,
    label-size: 1em,
    label-sep: 0.25em,
    ..args,
  ))
}
