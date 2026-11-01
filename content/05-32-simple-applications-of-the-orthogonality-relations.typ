#import "main-defs.typ": *
#import "statements.typ": *

== Simple Applications of the Orthogonality Relations
<sec:simple-applications-of-the-orthogonality-relations>

#idx(
  "Orthogonality relations",
  "simple applications of",
  target: [@sec:simple-applications-of-the-orthogonality-relations],
)
In this section we shall consider a few straightforward consequences of the
orthogonality relations and shall reserve some deeper results for subsequent
sections. Throughout the section we consider only representations and characters
defined over the field of complex numbers $K$.

=== Character tables <ss:character-tables>

#idx("Character tables", target: [@ss:character-tables])
We shall now show how to find the irreducible characters of a #source(237)group
in some easy cases. We may arrange the values ${zeta_i^((j))}$ so as to form the
_character table_ of $G$, in which the rows are indexed by the distinct
irreducible characters starting with the 1-character, and the columns by the
conjugate classes of $G$, starting with the class consisting of the identity
element.

#table(
  columns: 4,
  align: center,
  stroke: none,
  [], [$frak(C)_1$], [$dots$], [$frak(C)_s$],
  table.hline(start: 1), table.vline(x: 1, start: 1),
  [$zeta^((1))$], [$zeta_1^((1))$], [$dots$], [$zeta_s^((1))$],
  [$dots.v$], [$dots.v$], [], [$dots.v$],
  [$zeta^((s))$], [$zeta_1^((s))$], [$dots$], [$zeta_s^((s))$],
)

The different rows of the table are orthogonal to each other in the sense of
@eq:complex-class-row-orthogonality, whereas by
@eq:complex-character-column-orthogonality the columns are orthogonal to each
other in the usual sense of vectors in a complex unitary space. Other relations
among the entries in the table will be established in
§@ss:products-of-irreducible-representations and in §@sec:central-idempotents.

#illustration(title: [Character Table of $S_3$])[
  #idx(
    "Character tables",
    "of $S_3$",
    target: [@exm:symmetric-three-character-table],
  )
  We know that $S_3$ has two one-dimensional representations, which we may
  identify with their characters $zeta^((1))$ and $zeta^((2))$, namely the
  1-representation, and the homomorphism of $S_3$ onto the group ${1,-1}$ whose
  kernel is the alternating group $A_3$.

  There are three classes in $S_3$, which are given by
  $
    frak(C)_1 = {(1)}, quad frak(C)_2 = {(12),(23),(13)}, quad
    frak(C)_3 = {(123),(132)}.
  $
  Therefore $S_3$ has three irreducible characters altogether, and the sum of
  the squares of their degrees must be $[S_3:1]=6$. The third character
  $zeta^((3))$ has degree $2$. For our character table, we have
  #table(
    columns: 4,
    align: center,
    stroke: none,
    [], [$frak(C)_1$], [$frak(C)_2$], [$frak(C)_3$],
    table.hline(start: 1), table.vline(x: 1, start: 1),
    [$zeta^((1))$], [$1$], [$1$], [$1$],
    [$zeta^((2))$], [$1$], [$-1$], [$1$],
    [$zeta^((3))$], [$2$], [$alpha$], [$beta$],
  )
  where $alpha$ and $beta$ remain to be determined. Using the orthogonality
  relations for columns, we have
  $ 1 dot 1+1 dot 1+2 dot beta=0, quad 1 dot 1+1 dot (-1)+2 dot alpha=0, $
  and we obtain $beta=-1$, $alpha=0$. The complete table is therefore
  #source(238)
  #table(
    columns: 4,
    align: center,
    stroke: none,
    [], [$frak(C)_1$], [$frak(C)_2$], [$frak(C)_3$],
    table.hline(start: 1), table.vline(x: 1, start: 1),
    [$zeta^((1))$], [$1$], [$1$], [$1$],
    [$zeta^((2))$], [$1$], [$-1$], [$1$],
    [$zeta^((3))$], [$2$], [$0$], [$-1$],
  )
]<exm:symmetric-three-character-table>

#illustration(title: [Character Table of $A_4$])[
  #idx(
    "Character tables",
    "of $A_4$",
    target: [@exm:alternating-four-character-table],
  )
  An easy calculation shows that $A_4$ has the following classes
  $
    frak(C)_1 & = {1} \
    frak(C)_2 & = {(12)(34),(13)(24),(14)(23)} \
    frak(C)_3 & = {(123),(214),(341),(432)} \
    frak(C)_4 & = {(132),(241),(314),(423)}.
  $
  Next we note that
  $ H = {(1),(12)(34),(13)(24),(14)(23)} △ A_4, $
  and that $A_4 slash H$ is cyclic of order $3$. Letting $omega$ be a primitive
  cube root of $1$, we see that $A_4 slash H$ has besides the 1-representation
  the representations
  $
    H & mapsto 1, quad (123)H mapsto omega, quad (132)H mapsto omega^2, \
    H & mapsto 1, quad (123)H mapsto omega^2, quad (132)H mapsto omega.
  $
  Composing these representations with the natural homomorphism of
  $A_4 -> A_4 slash H$, we obtain three distinct one-dimensional representations
  of $A_4$, which we shall identify with their characters. Since there are four
  classes, there is one additional character of degree $3$, as we find by
  setting the sum of squares of the degrees equal to $[A_4:1]=12$. For the
  character table, we obtain
  #table(
    columns: 5,
    align: center,
    stroke: none,
    [], [$frak(C)_1$], [$frak(C)_2$], [$frak(C)_3$], [$frak(C)_4$],
    table.hline(start: 1), table.vline(x: 1, start: 1),
    [$zeta^((1))$], [$1$], [$1$], [$1$], [$1$],
    [$zeta^((2))$], [$1$], [$1$], [$omega$], [$omega^2$],
    [$zeta^((3))$], [$1$], [$1$], [$omega^2$], [$omega$],
    [$zeta^((4))$], [$3$], [$alpha$], [$beta$], [$gamma$],
  )
  Again using the orthogonality relations on the columns, we find easily that
  $alpha=-1$, $beta=gamma=0$.
]<exm:alternating-four-character-table>

#illustration(title: [Character Table of $S_4$])[
  #idx(
    "Character tables",
    "of $S_4$",
    target: [@exm:symmetric-four-character-table],
  )
  The conjugate classes of $S_4$ #source(239)are $frak(C)_1={(1)}$,
  $frak(C)_2={"2-cycles"}$, $frak(C)_3={"3-cycles"}$, $frak(C)_4={"4-cycles"}$,
  $frak(C)_5={(12)(34),(13)(24),(14)(23)}$. Since $[S_4,S_4]=A_4$, there are two
  one-dimensional representations $zeta^((1))$ and $zeta^((2))$, where
  $zeta^((2))$ maps the elements of $A_4$ onto $+1$ and the elements of
  $(12)A_4$ onto $-1$. As in the case of $A_4$,
  $ H = {(1),(12)(34),(14)(23),(13)(24)} $
  turns out to be a normal subgroup of $S_4$, and, since $S_4 slash H$ is
  non-abelian, we have $S_4 slash H ≅ S_3$ since $S_3$ is the only non-abelian
  group of order $6$. The character $zeta^((3))$ in
  Example~@exm:symmetric-three-character-table yields, upon composition with the
  natural homomorphism of $S_4 -> S_4 slash H$, a third irreducible character of
  degree $2$. By equating the sum of squares of the degrees to $24$, we see that
  the two remaining characters $zeta^((4))$ and $zeta^((5))$ both have degree
  $3$. Finally, from @eq:complex-character-column-orthogonality, we have
  $
    zeta_i^((1)) overline(zeta_1^((1)))
    + zeta_i^((2)) overline(zeta_1^((2)))
    + zeta_i^((3)) overline(zeta_1^((3)))
    + zeta_i^((4)) overline(zeta_1^((4)))
    + zeta_i^((5)) overline(zeta_1^((5))) = 0, quad i=2,3,4,5,
  $
  and this yields
  $ zeta_i^((4))+zeta_i^((5))=0, quad i=2,3,4, $
  and
  $ zeta_5^((4))+zeta_5^((5))=-2. $
  Filling in the table on the basis of the information so far, we have
  #table(
    columns: 6,
    align: center,
    stroke: none,
    [],
    [$frak(C)_1$],
    [$frak(C)_2$],
    [$frak(C)_3$],
    [$frak(C)_4$],
    [$frak(C)_5$],
    table.hline(start: 1), table.vline(x: 1, start: 1),
    [$zeta^((1))$], [$1$], [$1$], [$1$], [$1$], [$1$],
    [$zeta^((2))$], [$1$], [$-1$], [$1$], [$-1$], [$1$],
    [$zeta^((3))$], [$2$], [$0$], [$-1$], [$0$], [$2$],
    [$zeta^((4))$], [$3$], [$alpha$], [$beta$], [$gamma$], [$delta$],
    [$zeta^((5))$], [$3$], [$-alpha$], [$-beta$], [$-gamma$], [$-2-delta$],
  )
  We count the number of elements in the different conjugate classes and apply
  @eq:complex-class-row-orthogonality. We have
  $ h_1=1, quad h_2=6, quad h_3=8, quad h_4=6, quad h_5=3, $
  and
  $
    cases(
      1 dot 1 dot 3+6 dot 1 dot alpha+8 dot 1 dot beta+6 dot 1 dot gamma
      +3 dot 1 dot delta=0,
      1 dot 1 dot 3+6 dot (-1) dot alpha+8 dot 1 dot beta+6 dot (-1) dot gamma
      +3 dot 1 dot delta=0,
      1 dot 2 dot 3+6 dot (0) dot alpha+8 dot (-1) dot beta+6 dot 0 dot gamma
      +3 dot 2 dot delta=0.
    )
  $
  #source(240)Adding the first two equations yields
  $ 6+16 beta+6 delta=0, $
  whereas the last may be written as
  $ 6-8 beta+6 delta=0. $
  These imply $beta=0$, $delta=-1$. Using the orthogonality relations for
  columns $2$ and $4$, we have
  $ alpha gamma=-1, $
  whereas, from our first set of equations, we have
  $ alpha+gamma=0. $
  From these, we obtain $alpha=1$, $gamma=-1$, and the table is completed.
]<exm:symmetric-four-character-table>

For references to other calculations for particular groups, see §20 of van der
Waerden's book [@bib:Waerden1948]. Some other remarks which are useful for
purposes of calculation appear at the end of §@sec:central-idempotents.

=== Permutation groups <ss:permutation-character-orbits>

#idx("Permutation groups", target: [@ss:permutation-character-orbits])

Let $G$ be a subgroup of $S_n$, acting on the set $X={x_1,dots,x_n}$. For each
$g in G$, the map
$ x_i mapsto g x_i, quad 1 <= i <= n, $
is representable by an $n times n$ matrix $bold(T)(g)$ with entries $0$'s and
$1$'s. The trace $tau(g)$ of this matrix is just the number of symbols in the
set $X$ left fixed by $g$.

Suppose now that $X$ has $r$ orbits $X_1,dots,X_r$ relative to $G$; then $G$
acts transitively on each $X_i$, and we may write
$
  bold(T)=mat(
    bold(T)_1, , , bold(0); , bold(T)_2, , ;
    , , dots.down, ; bold(0), , , bold(T)_r
  )
$
where $bold(T)_i lr((g))$ is the matrix describing the action of $g$ on the
orbit $X_i$. Thus
$ tau=tau_1+dots+tau_r $
where $tau_i$ is the character of $bold(T)_i$. Let us write
$X_1={x_1,dots,x_s}$, say, #source(241)and set
$ H_i={g in G: g x_i=x_i}, quad 1 <= i <= s. $<eq:permutation-point-stabilizers>
Since $G$ acts transitively on $X_1$, the subgroups $H_1,dots,H_s$ are mutually
conjugate in $G$, and so
$ [H_i:1]=[H_1:1], quad 1 <= i <= s. $
Now, under the action of $G$, each $x_i$ is left fixed by exactly $[H_i:1]$
elements of $G$. Thus
$ sum_(g in G) tau_1 lr((g)) = sum_(i=1)^s [H_i:1] = s [H_1:1]. $
But on the other hand, the number of distinct images of $x_1$ under $G$ is
$[G:H_1]$, which implies that $s=[G:H_1]$. Therefore
$ sum_(g in G) tau_1 lr((g)) = [G:1], $
and consequently
$ sum_(g in G) tau(g) = r [G:1]. $<eq:permutation-character-orbit-sum>

#theorem[
  Let $G$ be a permutation group on a set $X$, and let $X$ split into $r$ orbits
  under the action of $G$. Then the representation of $G$ by permutation
  matrices has $r$ composition factors isomorphic to the 1-representation.
]<th:permutation-character-principal-multiplicity>
#proof[
  Use @eq:permutation-character-orbit-sum and
  Exercise~@exc:coordinate-function-expansion.
]

The above could have been used to help calculate the character table of $S_3$
(see §@ss:character-tables, Example~@exm:symmetric-three-character-table). For
$S_3$ is a transitive permutation group on $X={1,2,3}$, and thus has a
three-dimensional permutation representation $bold(T)$ with character $tau$,
say. By @th:permutation-character-principal-multiplicity, $bold(T)$ has just one
composition factor isomorphic to the 1-representation $zeta^((1))$, and so
$ tau=zeta^((1))+eta $
for some character $eta$ of degree $2$. Now
$ tau(1)=3, quad tau(123)=0, quad tau(12)=1, $
whence
$ eta(1)=2, quad eta(123)=-1, quad eta(12)=0. $
It is easily seen that $eta$ is not a linear combination of $zeta^((1))$ and
$zeta^((2))$ with non-negative integral coefficients, and thus $eta$ is the
desired irreducible character $zeta^((3))$.

#source(242)Now let $G$ be a transitive permutation group on $X={x_1,dots,x_n}$,
and define $H_i$ by @eq:permutation-point-stabilizers for $1 <= i <= n$. These
subgroups $H_1,dots,H_n$ are mutually conjugate in $G$. Suppose that $X$ splits
into $r$ orbits relative to $H_1$. [It is easily shown (see
Exercise~@exc:stabilizer-double-cosets) that $r$ is the number of
$(H_1,H_1)$-double cosets in $G$, though we do not need this fact here.] By the
preceding theorem we have
$ sum_(g in H_i) tau(g) = r [H_i:1], quad 1 <= i <= n, $
since $X$ splits into $r$ orbits relative to $H_i$ for each $i$. Therefore
$ sum_(i=1)^n sum_(g in H_i) tau(g) = r n [H_1:1]. $
But on the other hand the number $n$ is given by $[G:H_1]$, and so
$ sum_(i=1)^n sum_(g in H_i) tau(g) = r [G:1]. $
On the left-hand side, $tau(g)$ is counted once for each index $i$ such that
$g x_i=x_i$; that is, $tau(g)$ is counted once for each symbol left fixed by
$g$. Since $g$ leaves $tau(g)$ symbols fixed, the left-hand side is just
$ sum_(g in G) tau(g) dot tau(g). $
Using the fact that $tau(g)$ is real (indeed, lies in $Z$), we have thus shown
that
$
  sum_(g in G) tau(g) overline(tau(g)) = r [G:1].
$<eq:permutation-character-rank>
We may use this formula to study doubly transitive permutation groups. We call a
permutation group $G$ on a set $X={x_1,dots,x_n}$ _doubly transitive_ if for any
two ordered pairs ${x,y}$, ${u,v}$ (with $x != y$ and $u != v$) taken from $X$,
there exists an element $g in G$ such that $g x=u$ and $g y=v$.
#idx("Doubly transitive permutation group")

#theorem[
  Let $G$ be a doubly transitive permutation group on at least two symbols, with
  permutation representation $bold(T)$. Then $bold(T)$ is equivalent to
  $bold(1) ∔ bold(U)$ where $bold(1)$ is the 1-representation and $bold(U)$ is
  irreducible.
]<th:doubly-transitive-permutation-constituent>
#proof[
  Since $G$ is doubly transitive on $X={x_1,dots,x_n}$, it is clear that
  $H_1={h in G: h x_1=x_1}$ is transitive on the set ${x_2,dots,x_n}$. Thus $X$
  has two orbits relative to $H_1$, and by @eq:permutation-character-rank we
  have
  $ sum_(g in G) tau(g) overline(tau(g)) = 2 [G:1]. $
  Therefore, by Exercise~@exc:coordinate-function-expansion, $tau$ is a sum of
  two absolutely irreducible #source(243)characters, one of which is the
  1-character by @th:permutation-character-principal-multiplicity.
]

As an illustration, we observe that $S_4$ is a doubly transitive group on
$X={1,2,3,4}$, with a four-dimensional permutation representation whose
character $tau$ satisfies
$
  tau(1)=4, quad tau(12)=2, quad tau(123)=1, \
  tau(1234)=0, quad tau((12)(34))=0.
$
Then $tau=zeta^((1))+eta$, where $eta$ is an irreducible character of degree
$3$, and we have
$
  eta(1)=3, quad eta(12)=1, quad eta(123)=0, \
  eta(1234)=-1, quad eta((12)(34))=-1.
$
(This $eta$ is $zeta^((4))$ of Example~@exm:symmetric-four-character-table,
§@ss:character-tables).

The reader may wish to apply this technique to obtain the character $zeta^((4))$
of $A_4$ in §@ss:character-tables,
Example~@exm:alternating-four-character-table.

=== Products of irreducible representations
<ss:products-of-irreducible-representations>

#idx(
  "Irreducible representation",
  "products of",
  target: [@ss:products-of-irreducible-representations],
)
#idx(
  "Products of irreducible representations",
  target: [@ss:products-of-irreducible-representations],
)

Let $Z_1,dots,Z_s$ be a full set of non-isomorphic irreducible $K G$-modules,
where $G$ is a finite group and $K$ is the complex field. Suppose that
$zeta^((i))$ is the character afforded by $Z_i$, and let $zeta_k^((i))$ denote
the value of $zeta^((i))$ at any element of the conjugate class $frak(C)_k$ of
$G$. We have shown in Theorem~@th:tensor-product-character that the $K G$-module
$Z_i ⊗_K Z_j$ affords the character $zeta^((i)) zeta^((j))$, and therefore we
may write
$
  zeta^((i)) zeta^((j)) = sum_(k=1)^s g_(i j k) zeta^((k)),
$<eq:irreducible-character-product-constants>
where the ${g_(i j k)}$ are a set of uniquely determined non-negative integers
which are in fact the structure constants of the algebra
$K zeta^((1)) ⊕ dots ⊕ K zeta^((s))$. The coefficient $g_(i j k)$ is just the
multiplicity with which $Z_k$ occurs as a composition factor of the $K G$-module
$Z_i ⊗_K Z_j$. We derive now a few relations among the constants $g_(i j k)$.
From @eq:irreducible-character-product-constants we have immediately
$
  g_(i j k) = g_(j i k) quad "for all" i,j,k.
$<eq:character-product-commutativity>
Next let $overline(zeta^((j)))$ be the character $zeta^((j'))$ [see
Theorem~@th:conjugate-irreducible-character]. Then we have
$zeta^((j))=overline(zeta^((j')))$, so that by
@eq:complex-character-row-orthogonality,
$
  sum_(x in G) zeta^((i))(x) zeta^((j))(x)
  &= sum_(x in G) zeta^((i))(x) overline(zeta^((j'))(x)) \
  &= [G:1] delta_(i j').
$
But by @eq:irreducible-character-product-constants and
@eq:complex-character-row-orthogonality,
#source(244)
$
  sum_(x in G) zeta^((i))(x) zeta^((j))(x)
  = sum_k sum_(x in G) g_(i j k) zeta^((k))(x) = [G:1] g_(i j 1).
$
This establishes the formula
$
  g_(i j 1) = cases(
    1 & "if" zeta^((i))=overline(zeta^((j))),
    0 & "otherwise."
  )
$
Next @eq:irreducible-character-product-constants yields by
Exercise~@exc:coordinate-function-expansion,
$
  g_(i j k) = [G:1]^(-1) sum_(x in G) zeta^((i))(x) zeta^((j))(x) zeta^((k'))(x)
$
where $zeta^((k'))$ is the character $overline(zeta^((k)))$. Taking complex
conjugates and using the fact that $g_(i j k)$ is real, we obtain
$
  g_(i j k) = [G:1]^(-1) sum_(x in G) zeta^((i'))(x) zeta^((k))(x)
  zeta^((j'))(x) = g_(i' k j).
$<eq:character-product-reciprocity>
Using @eq:character-product-commutativity and @eq:character-product-reciprocity
repeatedly, we get
$
  g_(i j k) = g_(i' k j) = g_(j i k) = g_(j' k i)
  = g_(k j' i) = g_(k' i j') = g_(i k' j') = g_(i' j' k').
$
We conclude this section with a solution due to Burnside of an interesting
question about multiplication of characters. Namely, given a group character
$zeta$, we can express each of the powers of $zeta$ as an integral linear
combination of the irreducible characters $zeta^((1)),dots,zeta^((s))$. We may
ask for conditions on $zeta$ which guarantee that every $zeta^((i))$ will appear
with non-zero coefficient in some power of $zeta$. One condition is simply that
$zeta$ be the character of a faithful representation of $G$. The question of
when $G$ has a faithful irreducible representation #idx(
  "Faithful irreducible representation",
) is discussed in a paper by Kochendörffer [@bib:Kochendorffer1948] where some
sufficient conditions are given.

#theorem(title: [Burnside [@bib:Burnside1911]])[
  #idx("Burnside theorem", target: [@th:faithful-tensor-powers])
  Let $T:G -> GL(M)$, $M != (0)$, be a faithful representation of a finite group
  $G$ (that is, $T(g)=1$ implies $g=1$). Let $M^n$ denote the $K G$-module
  $M ⊗ dots ⊗ M$ ($n$ factors). Then every irreducible $K G$-module is a
  composition factor of at least one of the modules $M^n$, $n=1,2,dots$.
]<th:faithful-tensor-powers>
#proof[
  Let $tau$ be the character afforded by $T$. We may write
  $ tau^n = sum_(i=1)^s a_(n i) zeta^((i)), quad n >= 1, $
  <eq:tensor-power-character-multiplicities>
  where the ${a_(n i)}$ are non-negative integers. To prove the theorem, we must
  show that for each $i$, there exists an $n$ for which $a_(n i) != 0$. From
  Exercise~@exc:coordinate-function-expansion, we have
  $ a_(n i) = [G:1]^(-1) sum_(t=1)^s h_t overline(zeta_t^((i))) (tau_t)^n. $
  #source(245)Let $X$ denote a complex variable. Then we obtain
  $
    sum_(n=1)^infinity a_(n i) X^n = [G:1]^(-1)
    sum_(t=1)^s h_t overline(zeta_t^((i))) sum_(n=1)^infinity (X tau_t)^n
  $
  where all series involved converge for sufficiently small $abs(X)$. Therefore
  $
    sum_(n=1)^infinity a_(n i) X^n = [G:1]^(-1)
    sum_(t=1)^s frac(h_t overline(zeta_t^((i))) dot X tau_t, 1-X tau_t).
  $<eq:tensor-power-multiplicity-generating-function>
  Now $tau_1=m$ (say) where $m=(M:K)$. On the other hand, $tau_t != m$ for
  $t != 1$, since $tau_t=m$ implies
  (Exercise~@exc:character-degree-identity-matrix) that $T(t)=1$ and thus (by
  hypothesis) that $t=1$. The right-hand side of
  @eq:tensor-power-multiplicity-generating-function therefore contains exactly
  one term with denominator $1-m X$, and so the right-hand side is a non-zero
  rational function of $X$ for each $i$. But then for fixed $i$, it is
  impossible to have $a_(n i)=0$ for all $n$. This completes the proof.
]

Fong and Gaschütz [@bib:Fong1961b] have recently established the analogous
#idx("Burnside theorem", "analogue of")
theorem for the case where the underlying field is a finite field containing the
$[G:1]$-th roots of $1$. A very simple proof of @th:faithful-tensor-powers has
been obtained by Brauer [@bib:Brauer1964a]; also see Steinberg
[@bib:Steinberg1962].
