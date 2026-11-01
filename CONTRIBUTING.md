# Building and editing

Run `just build` to create the PDF, `just check` for the complete validation
suite, and `just fmt` to format Typst with the editor settings. Machine
settings belong in an untracked `.env` file. Fonts and their licences are
included under `assets/fonts`; system fonts are not used.

Chapters use ordinary level-one headings, numbered in roman numerals.
Level-two section headings have a continuous counter through the book.
Theorems, definitions, lemmas, propositions, corollaries, examples, and
numbered equations share one counter within each section: `(section.item)`.
Exercises have a separate counter within their section. Every numbered
object carries a literal, stable semantic label immediately after it;
references use native `@label` syntax. An inserted object changes the
following numbers and their references automatically.

The shared series omits `(81.17)`, as in this printing. The explicit
`#numbering-gap()` before the next object advances the same native counter
without inventing a statement or setting a number by hand.

A primed restatement uses
`#theorem-variant[@th:base][Text.] <th:restatement>`.
Its number follows the referenced theorem with a prime, while the next
statement keeps the ordinary counting sequence.

The unnumbered-in-section examples introduced by `#illustration[...]`
use their own local series. Call `#continue-sections()` between a chapter
introduction and its first section so that native heading numbers remain
continuous across chapter boundaries.

A standalone example headed simply “Example.” uses
`#illustration(numbered: false)[Text.] <exm:name>`.
Its native references and index entries point to that heading, and it
does not consume a number in either statement series.

Remarks headed “Remark 1”, “Remark 2”, and so on use
`#remark[Text.] <rem:name>`. Their separate counter restarts in each
section; their native references and index entries follow the remark.

Chapter files contain plain markup included by `content/main.typ`.
Import `main-defs.typ` and `statements.typ`. Use the corresponding statement
environment with a body, and `#proof[...]` for proofs. Number a display by
placing an `eq:` label after it. Leave unnumbered displays unlabelled.
Compact tables in the mixed statement series use
`#numbered-table[#table(...)] <eq:name>`; the number is placed above the
native table, and references point to that number.
Use `introduction: [Text]` to keep a table's introductory phrase with it.
Character tables with row and column labels use `labeled-matrix` from
`matrices.typ`; column widths are measured from both labels and entries.
Do not type numbers or layout adjustments in chapter files. Fix typography
in the common style. Keep visible function arguments outside subscript or
superscript groups, for example `$f_i lr((x))$`.

Index entries are generated from `#idx(...)` marks at their targets.
For a named object, use `#idx("Term", target: [@th:semantic-name])`;
the locator and its folio then follow the beginning of that object even
when the mark is placed at the end of a long block.
Math in index names uses dollar pairs, for example `"definition of $M^G$"`.

An inline hint is `#hint[@exc:semantic-name][Text.] <hint:semantic-name>`.
Its original brackets and heading are generated; exercise numbers and hints
link to each other. A concluding hint display retains its native equation
label. When preceded by a separate final prose paragraph after a paragraph
or display, it stays with that paragraph's tail; the paragraph remains
breakable. Single-paragraph inline hints keep their original inline flow.
Named cases use `#case-list([#case[...] <case:name>], ...)`:
the native list and its references share the same local counting order.
Bibliographic descriptions are stored only in `references.bib`, with stable
surname-and-year keys. Preserve the authors' numbering within each group.
The generated bibliography includes page links for text mentions.
The original inline thesis citation in section 81 also takes its
description from `references.bib`, through `bib-description`.

The cover is outside the page count. The title begins the preliminary
series at iii, followed by the publication page, preface, contents, and
notation. The text begins a new arabic series at 1. Typesetting reflows the
text: its folios need not match those of earlier editions. Added leaves
552a and 552b are included in reading order within section 78.

Confirmed textual emendations are recorded in `corrections.json`, which
also supplies the separate corrections PDF. Editorial notes use `#ed-note`;
the `editorial-notes=off` input excludes them and their reference list.

Five manuscript citations were assigned the stable keys
`DeLeeuwUndated`, `ReinerUndatedA`, `ReinerUndatedB`,
`TakahashiUndatedA`, and `TakahashiUndatedB` before their publication
years were established. These are explicit exceptions to the
surname-and-year convention; other undated keys are rejected.
The Reiner identifiers remain stable after their publication details
were established as 1962. Bibliographic fields in `references.bib`
take precedence over the word `Undated` in an identifier. Original
unpublished or forthcoming descriptions may be retained separately
from subsequently confirmed publication data. Dates require
bibliographic evidence.
