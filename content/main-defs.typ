#import "numbering.typ": numbered-record, record-number

#let editorial-notes = sys.inputs.at("editorial-notes", default: "on") != "off"

#let source(n, printed: none) = context {
  let folio = if printed != none { str(printed) } else if n <= 12 {
    numbering("i", n + 2)
  } else if n <= 564 { str(n - 12) } else if n == 565 { "552a" } else if (
    n == 566
  ) {
    "552b"
  } else { str(n - 14) }
  metadata((
    kind: "source",
    file-page: n,
    printed-page: folio,
    position: here().position(),
  ))
}

#let number-text(body) = text(weight: "semibold", style: "normal", body)

#let reference-body(it, caption) = context {
  let target = str(it.target)
  let prefix = target.split(":").first()
  if prefix == "bib" {
    metadata((kind: "bibliographic-mention", target: target))
  }
  let item = if it.element != none { numbered-record(it.target) }
  let number = if item != none { record-number(item) }
  let unnumbered = item != none and item.value.kind == "unnumbered"
  let illustration = (
    prefix == "exm"
      and item != none
      and (
        item.value.at("series", default: none) == "illustration"
      )
  )
  let pending = item == none
  let printed = if pending { "?" } else if unnumbered {
    item.value.name
  } else if prefix == "case" {
    let format = item.value.at("number-format", default: "(1)")
    numbering(format.trim(".", at: end, repeat: false), ..number)
  } else if prefix == "ch" {
    numbering("I", ..number)
  } else if prefix in ("bib", "rem") or illustration {
    str(number.last())
  } else if (
    prefix == "ss"
  ) {
    str(number.first()) + str(number.last())
  } else {
    number.map(str).join(".") + item.value.at("suffix", default: "")
  }
  let body = if caption { it.supplement } else if unnumbered {
    printed
  } else if (
    prefix
      in (
        "eq",
        "th",
        "lem",
        "prop",
        "cor",
        "def",
      )
      or (prefix == "exm" and not illustration)
  ) { [(#number-text(printed))] } else { number-text(printed) }
  let destination = if pending { none } else if (
    it.element.func() == math.equation
  ) {
    it.element.location()
  } else { item.location() }
  metadata((
    kind: "cross-reference",
    target: target,
    resolved: not pending,
    printed: printed,
    position: here().position(),
    target-position: if not pending { destination.position() },
  ))
  if pending { body } else { link(destination, body) }
}

#let reference-rules(body) = {
  show ref: it => {
    let caption = it.supplement not in (auto, none, [])
    let shown = reference-body(it, caption)
    if caption { shown } else { box(shown) }
  }
  body
}

#let idx(target: none, ..path) = {
  assert(path.named().len() == 0 and path.pos().len() > 0)
  let refs(body) = {
    if body.func() == ref { (body.target,) } else if body.has("children") {
      body.children.map(refs).flatten()
    } else if body.has("body") { refs(body.body) } else { () }
  }
  let destination = if target == none { () } else { refs(target) }
  assert(
    target == none or destination.len() == 1,
    message: "An index target must contain one native reference",
  )
  let value = (kind: "index-mark", path: path.pos())
  if target != none { value.insert("target", str(destination.first())) }
  [#metadata(value)<index-mark>]
}

#let editorial-note-counter = counter("editorial-note")
#let ed-note(body) = if editorial-notes {
  editorial-note-counter.step()
  context {
    let mark = "*" + str(editorial-note-counter.get().first())
    footnote(numbering: _ => mark)[#body~— _Ed._]
    counter(footnote).update(n => n - 1)
  }
}

#let Hom = math.op("Hom")
#let End = math.op("End")
#let Aut = math.op("Aut")
#let ker = math.op("ker")
#let im = math.op("im")
#let tr = math.op("tr")
#let rank = math.op("rank")
#let rad = math.op("rad")
#let Irr = math.op("Irr")
#let cf = math.op("cf")
#let char = math.op("char")
#let GL = math.upright("GL")
#let SL = math.upright("SL")
#let lmodule(ring, module) = math.attach(module, bl: ring)

#let editorial-bibliography = context if (
  editorial-notes and query(cite).len() > 0
) {
  bibliography("../editorial.bib", title: [Editorial references])
}
