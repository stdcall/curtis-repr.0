#import "numbering.typ": (
  case-counter, case-number-format, family-counter, illustration-counter,
  item-counter, numbered-record, object-number, record, record-number,
  remark-counter,
)
#import "note-layout.typ": contains-note, keep-note-runs

#let number-text(body) = text(weight: "semibold", body)

// Parenthetical comments retain the author's roman text inside a statement.
#let statement-comment(body) = text(style: "normal", body)

// Preserve a deliberately vacant position in the shared statement series.
#let numbering-gap() = item-counter.step()

#let sequence = [].func()
#let join-pieces(pieces) = sequence(
  pieces
    .map(it => {
      if it.func() == sequence and not it.has("label") { it.children } else {
        (it,)
      }
    })
    .flatten(),
)

#let prepend-heading(body, head) = {
  let flatten(it) = {
    if it.func() == sequence and not it.has("label") {
      it.children.map(flatten).flatten()
    } else { (it,) }
  }
  let pieces = flatten(body)
  // Named lists prepend invisible counter/state updates to their native enum.
  // Inspect the first layout element, preserving that prelude in its order.
  let invisible = (
    [ ].func(),
    parbreak,
    metadata,
    counter("heading-probe").update(0).func(),
    state("heading-probe", 0).update(0).func(),
  )
  let first = pieces.position(it => it.func() not in invisible)
  if first == none { return join-pieces((head, body)) }
  let opening = pieces.at(first)
  let advertised-block = pieces
    .slice(0, first)
    .any(it => (
      it.func() == metadata and it.value == (kind: "block-opening")
    ))
  let block-opening = (
    advertised-block
      or opening.func()
        in (
          block,
          enum,
          list,
          terms,
          table,
          grid,
          figure,
          heading,
          align,
        )
      or (opening.func() == math.equation and opening.block)
  )
  let lead = if block-opening and head != [] {
    context block(above: 0pt, below: par.leading, sticky: true, head)
  } else { head }
  join-pieces((..pieces.slice(0, first), lead, ..pieces.slice(first)))
}

#let keep-opening-display(body) = {
  if body.func() != sequence { return body }
  let children = body.children
  let first = children.position(it => (
    it.func() == math.equation and it.block
  ))
  if first == none { return body }
  let lead = children.slice(0, first)
  if lead.any(it => (
    it.func() in (parbreak, block, table, list, enum, heading)
  )) {
    return body
  }
  join-pieces((
    context block(above: 0pt, below: par.leading, sticky: true, sequence(lead)),
    ..children.slice(first),
  ))
}

#let statement(
  kind,
  family,
  body,
  italic: false,
  title: none,
  numbered: true,
  variant: none,
) = {
  if numbered and variant == none { family-counter(family).step() }
  let head = context {
    let base = if variant != none {
      let refs(it) = {
        if it.func() == ref { (it.target,) } else if it.has("children") {
          it.children.map(refs).flatten()
        } else if it.has("body") { refs(it.body) } else { () }
      }
      let targets = refs(variant)
      assert(
        targets.len() == 1,
        message: "A theorem variant names its base by one native reference",
      )
      let base = numbered-record(targets.first())
      assert(
        base != none
          and base.value.family == family
          and base.value.kind != "unnumbered",
        message: "A theorem variant requires a numbered theorem",
      )
      (target: targets.first(), record: base)
    }
    if variant != none {
      [#metadata((
        kind: "variant",
        family: family,
        number: record-number(base.record),
        base: str(base.target),
        suffix: "′",
      ))<numbered>]
    } else if numbered { record(family) } else {
      [#metadata((
        kind: "unnumbered",
        family: family,
        number: none,
        name: if kind == none { "Statement" } else { kind },
      ))<numbered>]
    }
    let number = if variant != none {
      record-number(base.record).map(str).join(".") + "′"
    } else if numbered {
      object-number(family, here()).map(str).join(".")
    }
    let prefix = if numbered { [(#number-text(number)) ] } else { [] }
    let name = if kind != none { smallcaps(kind) } else { [] }
    let title-part = if title != none { [ (#title)] } else { [] }
    let period = if kind != none or title != none { [.] } else { [] }
    text(style: "normal", prefix + name + title-part + period + [ ])
  }
  block(above: 0.75em, below: 0.6em, breakable: true, {
    set text(style: "italic") if italic
    keep-note-runs(prepend-heading(body, head))
  })
}
#let theorem(title: none, numbered: true, body) = statement(
  "Theorem",
  "th",
  body,
  italic: true,
  title: title,
  numbered: numbered,
)
#let theorem-variant(base, body) = statement(
  "Theorem",
  "th",
  body,
  italic: true,
  variant: base,
)
#let lemma(title: none, numbered: true, body) = statement(
  "Lemma",
  "lem",
  body,
  italic: true,
  title: title,
  numbered: numbered,
)
#let proposition(title: none, numbered: true, body) = statement(
  "Proposition",
  "prop",
  body,
  italic: true,
  title: title,
  numbered: numbered,
)
#let claim(body) = statement(none, "prop", body, italic: true)
#let corollary(title: none, numbered: true, body) = statement(
  "Corollary",
  "cor",
  body,
  italic: true,
  title: title,
  numbered: numbered,
)
#let definition(title: none, body) = statement(
  "Definition",
  "def",
  body,
  title: title,
)
#let example(title: none, body) = statement(
  "Example",
  "exm",
  body,
  title: title,
)
#let illustration(title: none, numbered: true, body) = {
  if numbered { illustration-counter.step() }
  let head = context {
    if numbered { record("exm", series: "illustration") } else {
      [#metadata((
        kind: "unnumbered",
        family: "exm",
        number: none,
        name: "Example",
      ))<numbered>]
    }
    let ordinal = if numbered {
      [ #object-number("exm", here(), series: "illustration").last()]
    } else { [] }
    emph[Example#ordinal.#if title != none [ #title.]] + [~]
  }
  block(above: 0.75em, below: 0.6em, breakable: true, prepend-heading(
    body,
    head,
  ))
}
#let remark(body) = {
  remark-counter.step()
  let head = context {
    record("rem", series: "remark")
    let ordinal = object-number("rem", here(), series: "remark").last()
    emph[Remark #ordinal.] + [~]
  }
  block(above: 0.75em, below: 0.6em, breakable: true, prepend-heading(
    body,
    head,
  ))
}
#let hint-link(from, number, target) = metadata((
  kind: "hint-link",
  from: from,
  number: number,
  position: here().position(),
  target-position: if target != none { target.position() },
))

#let exercise(body) = {
  family-counter("exc").step()
  block(above: 0.4em, below: 0.4em, context {
    let number = object-number("exc", here())
    let hints = query(metadata.where(value: (
      kind: "hint",
      family: "exc",
      number: number,
    )))
    assert(hints.len() <= 1, message: "An exercise has more than one hint")
    let target = if hints.len() == 1 { hints.first().location() }
    let words = strong[#number.last().]
    let head = (
      box(context {
        record("exc")
        hint-link("problem", number, target)
        if target == none { words } else { link(target, words) }
      })
        + [ ]
    )
    keep-opening-display(prepend-heading(body, head))
  })
}

// Inline hints retain the authors' bracketed form. The exercise's number
// leads to the hint; its word "Hint" leads back to the exercise.
#let close-hint(body) = {
  let pieces = if body.func() == sequence { body.children } else { (body,) }
  let last = pieces
    .enumerate()
    .rev()
    .find(pair => (
      pair.last().func() not in ([ ].func(), parbreak)
    ))
  if (
    last != none and last.last().func() == math.equation and last.last().block
  ) {
    let (index, equation) = last
    let fields = equation.fields()
    let _ = fields.remove("body")
    let target = fields.remove("label", default: none)
    let closed = math.equation(
      ..fields,
      equation.body + math.upright("]"),
    )
    if target != none { closed = [#closed#target] }
    // Keep a separate last paragraph's tail with the concluding display.
    // The first inline paragraph stays with the hint's inline heading.
    let end = index
    while end > 0 and pieces.at(end - 1).func() in ([ ].func(), parbreak) {
      end -= 1
    }
    let start = end
    while start > 0 {
      let previous = pieces.at(start - 1)
      if (
        previous.func() in (parbreak, block, enum, list, table, heading)
          or (previous.func() == math.equation and previous.block)
      ) { break }
      start -= 1
    }
    if start == end or start == 0 {
      join-pieces((..pieces.slice(0, index), closed))
    } else {
      join-pieces((
        ..pieces.slice(0, start),
        context block(
          above: par.spacing,
          below: par.leading,
          breakable: true,
          sticky: true,
          sequence(pieces.slice(start, end)),
        ),
        closed,
      ))
    }
  } else if last != none and last.last().func() in (enum, list) {
    let (index, listing) = last
    let fields = listing.fields()
    let children = fields.remove("children")
    let target = fields.remove("label", default: none)
    let item = children.pop()
    let item-fields = item.fields()
    let inner = item-fields.remove("body")
    let item-target = item-fields.remove("label", default: none)
    let closed-item = item.func()(close-hint(inner), ..item-fields)
    if item-target != none { closed-item += item-target }
    children.push(closed-item)
    let closed = listing.func()(..fields, ..children)
    if target != none { closed += target }
    join-pieces((..pieces.slice(0, index), closed))
  } else { body + [\]] }
}

#let hint(problem, body) = {
  let refs(it) = {
    if it.func() == ref { (it.target,) } else if it.has("children") {
      it.children.map(refs).flatten()
    } else if it.has("body") { refs(it.body) } else { () }
  }
  let targets = refs(problem)
  assert(
    targets.len() == 1 and str(targets.first()).starts-with("exc:"),
    message: "Name the exercise by one native reference",
  )
  text(context {
    let found = numbered-record(targets.first())
    let number = if found == none { ("?",) } else { record-number(found) }
    [#metadata((kind: "hint", family: "exc", number: number))<numbered>]
    let head = context {
      let target = if found != none { found.location() }
      hint-link("hint", number, target)
      if target == none { emph[Hint:] } else { link(target, emph[Hint:]) }
    }
    [\[#head #close-hint(body)]
  })
}
#let proof(body, head: emph[Proof.]) = {
  let contents = keep-opening-display(keep-note-runs(prepend-heading(
    body,
    if head == none {
      []
    } else {
      [#head ]
    },
  )))
  if contains-note(body) {
    // A split enclosing block can defer a note until a later page. Keep
    // note-bearing proofs in the native page flow, with their note runs
    // grouped before layout.
    parbreak()
    contents
    parbreak()
  } else {
    block(above: 0.4em, below: 0.6em, breakable: true, contents)
  }
}

// Named cases retain native list numbering. Their separate counter lets
// references follow an inserted case without changing theorem numbers.
#let case-list(numbering: "(1)", ..items) = {
  // Context hides its resulting enum from structural opening detection.
  metadata((kind: "block-opening"))
  context {
    let previous = case-counter.get()
    let previous-format = case-number-format.get()
    case-counter.update(0)
    case-number-format.update(if type(numbering) == str { numbering } else {
      "(1)"
    })
    enum(numbering: numbering, ..items.pos())
    case-counter.update(previous)
    case-number-format.update(previous-format)
  }
}
#let case(body) = {
  case-counter.step()
  text(context {
    record("case", number-format: case-number-format.get())
    body
  })
}

#let numbered-display(it) = {
  family-counter("eq").step()
  context {
    record("eq")
    let number = object-number("eq", here()).map(str).join(".")
    let tag = [(#number)]
    let natural = measure(math.equation(math.display(it.body))).width
    let reserve = measure(tag).width + 0.75em.to-absolute()
    layout(size => {
      // Wide displays use the right side of the available line so that
      // the left-hand number remains separate from the mathematical body.
      let alignment = if natural > size.width - 2 * reserve { right } else {
        center
      }
      show math.equation: set align(alignment)
      math.equation(
        block: true,
        numbering: _ => tag,
        number-align: start + horizon,
        it.body,
      )
    })
  }
}

#let numbered-table(body, introduction: none) = {
  family-counter("eq").step()
  let numbered = block(above: 0.6em, below: 0.6em, breakable: false, {
    context {
      record("eq")
      let number = object-number("eq", here()).map(str).join(".")
      block(below: 0.5em)[(#number-text(number)):]
    }
    block(width: 100%, align(center, body))
  })
  if introduction == none { numbered } else {
    block(above: 0pt, below: 0pt, breakable: false, {
      introduction
      numbered
    })
  }
}

#let bib-item(body, tag: none) = {
  if tag == none { family-counter("bib").step() }
  block(above: 0.35em, below: 0.35em, context {
    record("bib", tag: tag)
    let n = object-number("bib", here(), tag: tag).last()
    prepend-heading(body, [#n. ])
  })
}
#let bib-group(body) = {
  family-counter("bib").update(0)
  heading(level: 2, numbering: none, outlined: false, body)
}
