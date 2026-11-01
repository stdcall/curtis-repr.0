#import "../main-defs.typ": source

#let publication-page() = {
  set page(header: none, footer: none)
  set par(justify: false, first-line-indent: 0pt)
  v(1fr)
  source(2)
  [10 9 8 7 6]
  parbreak()
  [Copyright © 1962 by JOHN WILEY & SONS, INC.]
  parbreak()
  [ALL RIGHTS RESERVED—Reproduction in whole or in part for any purpose of the
    United States Government will be permitted.]
  parbreak()
  [Library of Congress Catalog Card Number 62-16994]
  parbreak()
  [ISBN 0 470 18975 4]
  v(1fr)
  pagebreak()
}
