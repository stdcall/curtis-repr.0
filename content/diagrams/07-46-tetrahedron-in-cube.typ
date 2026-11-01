#import "@preview/cetz:0.5.2": canvas, draw

#let tetrahedron-in-cube() = canvas(length: 35mm, {
  import draw: content, line, set-style
  set-style(
    stroke: (paint: black, thickness: 0.7pt),
    content: (wrap: text.with(top-edge: "bounds", bottom-edge: "bounds")),
  )
  let vertices = (
    "1": (0, 1, 1),
    "2": (1, 0, 1),
    "3": (0, 0, 0),
    "4": (1, 1, 0),
    "5": (1, 0, 0),
    "6": (0, 1, 0),
    "7": (1, 1, 1),
    "8": (0, 0, 1),
  )
  let project(v) = (v.at(0) + 0.45 * v.at(1), v.at(2) + 0.28 * v.at(1))
  let hidden = (
    ("1", "6"),
    ("6", "4"),
    ("6", "3"),
    ("1", "3"),
    ("1", "4"),
    ("3", "4"),
  )
  let visible = (
    ("3", "5"),
    ("5", "2"),
    ("2", "8"),
    ("8", "3"),
    ("8", "1"),
    ("1", "7"),
    ("7", "4"),
    ("4", "5"),
    ("2", "7"),
    ("1", "2"),
    ("2", "3"),
    ("2", "4"),
  )
  for (a, b) in hidden {
    line(project(vertices.at(a)), project(vertices.at(b)), stroke: (
      dash: "dashed",
    ))
  }
  for (a, b) in visible {
    line(project(vertices.at(a)), project(vertices.at(b)))
  }
  let anchors = (
    "1": "south",
    "2": "south",
    "3": "north-east",
    "4": "west",
    "5": "north",
    "6": "south-west",
    "7": "south",
    "8": "east",
  )
  for (name, vertex) in vertices {
    content(project(vertex), name, anchor: anchors.at(name), padding: 1.5pt)
  }
})
