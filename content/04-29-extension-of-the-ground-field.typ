#import "main-defs.typ": *
#import "statements.typ": *

== Extension of the Ground Field#footnote(numbering: _ => "*")[
  Some preliminary results are given in §@ss:scalar-extension.
] <sec:extension-of-the-ground-field>

#idx(
  "Extension",
  "of a ground field",
  target: [@sec:extension-of-the-ground-field],
)
#idx(
  "Ground field",
  "extension of",
  target: [@sec:extension-of-the-ground-field],
)
Let $A$ be an algebra over the field $K$, and let $L$ be any extension field of
$K$. If $bold(T)$ is a $K$-representation of $A$, obviously $bold(T)$ is also an
$L$-representation of $A$. Indeed we may introduce the algebra
$ A^L = A ⊗_K L $
which is an algebra over $L$, and we may embed $A$ in $A^L$ by means of the
isomorphism defined by $a mapsto a ⊗ 1$, $a in A$. Then $A^L$ consists precisely
of the $L$-linear combinations $sum l_i a_i$ of the elements of $A$, and we may
extend $bold(T)$ to an $L$-representation of $A^L$ by setting
$ bold(T)(sum l_i a_i) = sum l_i bold(T)(a_i), quad l_i in L. $
Some natural questions are:
#case-list(
  numbering: "(i)",
  [#case[If $bold(T)$ is irreducible over $K$, is $bold(T)$ irreducible over
    $L$?]<case:scalar-extension-irreducibility-question>],
  [#case[If two $K$-representations are $L$-equivalent, are they necessarily
    $K$-equivalent?]<case:scalar-extension-equivalence-question>],
  [#case[If $A$ is semi-simple, is $A^L$ also semi-simple?]
    <case:scalar-extension-semisimplicity-question>],
)
In this section, we answer @case:scalar-extension-irreducibility-question and
@case:scalar-extension-equivalence-question and make some remarks about
@case:scalar-extension-semisimplicity-question.

#definition[
  Let $bold(T)$ and $bold(U)$ be $K$-representations of $A$. A matrix $bold(X)$
  _intertwines_ $bold(T)$ and $bold(U)$ if
  #idx("Intertwine")
  $ bold(T)(a) bold(X) = bold(X) bold(U)(a) quad "for all" a in A. $
  <eq:intertwining-matrix-equation>
]<def:intertwining-matrix>

Before switching over to modules, we shall use matrix terminology to prove a
basic lemma.

#lemma[
  Let $bold(T)$ and $bold(U)$ be $K$-representations of $A$, and let $S$
  #source(211)be the set of all matrices $bold(X)$ with entries in $K$ which
  intertwine $bold(T)$ and $bold(U)$. Let $S^L$ be the set of all matrices
  $bold(X)$ with entries in $L$ which intertwine $bold(T)$ and $bold(U)$. Then
  $S^L$ consists precisely of the $L$-linear combinations
  $ sum alpha_i bold(X)_i, quad alpha_i in L, bold(X)_i in S. $
]<lem:intertwining-matrices-scalar-extension>

#proof[
  Each such linear combination obviously lies in $S^L$. Conversely let
  $bold(X) in S^L$, and write
  $
    bold(X) = alpha_1 bold(X)_1 + dots + alpha_n bold(X)_n,
    quad alpha_i in L,
  $
  where ${alpha_1, dots, alpha_n}$ are linearly independent over $K$ and where
  each $bold(X)_i$ has entries in $K$. Substitution into
  @eq:intertwining-matrix-equation yields
  $
    sum alpha_i (bold(T)(a) bold(X)_i - bold(X)_i bold(U)(a)) = 0,
    quad a in A.
  $
  From the linear independence of the ${alpha_i}$ we deduce that for each $i$,
  $ bold(T)(a) bold(X)_i - bold(X)_i bold(U)(a) = 0, quad a in A, $
  and so each $bold(X)_i$ is in $S$. This completes the proof.
]

In module terminology, let $V$ be a left $A$-module (every $A$-module is assumed
to be finite dimensional over $K$). We form the extended module
$ V^L = V ⊗_K L $
and embed $V$ in $V^L$. Then $V^L$ consists of all $L$-linear combinations of
the elements of $V$, and
#idx(
  "Ground field",
  "extension of",
  target: [@eq:scalar-extension-module-dimension],
)
$ (V^L: L) = (V: K). $<eq:scalar-extension-module-dimension>
Furthermore, $V^L$ becomes a left $A^L$-module in a natural way if we define
$ (sum beta_i a_i)(sum gamma_j v_j) = sum beta_i gamma_j (a_i v_j) $
where the ${beta_i}$ and ${gamma_j} in L$, ${a_i} in A$, ${v_j} in V$.

Suppose now that relative to the $K$-basis ${v_1, dots, v_n}$, $V$ affords the
matrix representation $bold(T)$ of $A$. The elements ${v_i}$ are also an
$L$-basis of $V^L$, and relative to this basis, let $V^L$ afford the matrix
representation $bold(T)^L$ of $A^L$. We have at once
$ bold(T)^L bar.v A = bold(T), $
and
$
  bold(T)^L lr((sum alpha_i a_i)) = sum alpha_i bold(T)(a_i),
  quad alpha_i in L, a_i in A.
$

#source(212)
Note however that some $L$-bases of $V^L$ need not be $K$-bases of $V$, so that
in the set of mutually equivalent matrix representations of $A^L$ over $L$, some
of the matrix representations need not arise as extensions of
$K$-representations of $A$.

If $W$ and $V$ are a pair of left $A$-modules, the set of $K$-matrices which
intertwine the $K$-representations they afford is isomorphic (as a $K$-space) to
$Hom_A lr((V, W))$. The preceding lemma may therefore be restated as

#idx("Ground field", "extension of", target: [@prop:hom-scalar-extension])
#claim[
  Let $V, W$ be left $A$-modules. Then
  $ Hom_A lr((V, W)) ⊗_K L ≅ Hom_(A^L) lr((V^L, W^L)). $
]<prop:hom-scalar-extension>

(We shall usually identify these isomorphic $K$-spaces.)

#corollary[
  If $V$ and $W$ have a common composition factor as $A$-modules, the
  $A^L$-modules $V^L$ and $W^L$ also have a common composition factor.
  Conversely, if $V^L$ and $W^L$ are completely reducible $A^L$-modules having a
  common composition factor, then $V$ and $W$ have a common composition factor.
]<cor:scalar-extension-common-composition-factor>

#proof[
  Let $V = V_1 supset V_2 supset dots supset V_r supset (0)$ be a composition
  series for the $A$-module $V$. Then
  $ V^L = V_1^L supset V_2^L supset dots supset V_r^L supset (0) $
  can be refined to a composition series for the $A^L$-module $V^L$. Hence if
  $X_1, dots, X_r$ are the composition factors of $V$, then those of $V^L$ are
  the composition factors of $X_1^L, dots, X_r^L$. From this it follows at once
  that if $V$ and $W$ are $A$-modules having a common composition factor, then
  also $V^L$ and $W^L$ have a common composition factor.

  Conversely let $V^L$ and $W^L$ be completely reducible $A^L$-modules having a
  common composition factor. Then $Hom_(A^L) lr((V^L, W^L)) ≠ 0$, and thus also
  $Hom_A lr((V, W)) ≠ 0$, which implies that $V$ and $W$ have a common
  composition factor. This completes the proof.
]

We may now answer question @case:scalar-extension-equivalence-question in the
affirmative, by means of

#idx(
  "Deuring-Noether theorem",
  target: [@th:noether-deuring-matrix-equivalence],
)
#theorem(title: emph[Noether [@bib:Noether1929], Deuring [@bib:Deuring1932]])[
  Let $bold(T)$ and $bold(U)$ be $K$-representations of $A$ of the same degree
  $d$. If $bold(T)$ and $bold(U)$ are $L$-equivalent, where $L$ is any extension
  field of $K$, then they are $K$-equivalent.
  #idx(
    target: [@th:noether-deuring-matrix-equivalence],
    "Noether-Deuring theorem",
  )
]<th:noether-deuring-matrix-equivalence>

#proof[
  Using the notation of @lem:intertwining-matrices-scalar-extension, let
  ${bold(X)_1, dots, bold(X)_n}$ be a $K$-#source(213)basis of $S$; it is also
  an $L$-basis of $S^L$, by virtue of
  @lem:intertwining-matrices-scalar-extension. The $L$-equivalence of $bold(T)$
  and $bold(U)$ implies that there exist elements $alpha_1, dots, alpha_n in L$
  such that
  $ abs(alpha_1 bold(X)_1 + dots + alpha_n bold(X)_n) ≠ 0. $
  <eq:intertwining-nonsingular-extension-matrix>
  Now let $t_1, dots, t_n$ be independent indeterminates over the field $K$, and
  define
  $
    F(t_1, dots, t_n) = abs(t_1 bold(X)_1 + dots + t_n bold(X)_n)
    in K[t_1, dots, t_n].
  $
  By virtue of @eq:intertwining-nonsingular-extension-matrix, we know that
  $F(t_1, dots, t_n)$ is not the zero polynomial; it is clearly homogeneous of
  degree $d$. One may easily establish by induction on $n$ that if $K$ has more
  than $d$ elements, then there exist elements $a_1, dots, a_n in K$ such that
  $F(a_1, dots, a_n) ≠ 0$. But then $a_1 bold(X)_1 + dots + a_n bold(X)_n$ is a
  non-singular element of $S$, and so $bold(T)$ and $bold(U)$ are
  $K$-equivalent.

  On the other hand, suppose that $K$ does not have more than $d$ elements. We
  then choose some finite extension $E$ over $K$ with more than $d$ elements.
  The above discussion shows that we can find elements $b_1, dots, b_n in E$
  such that $F(b_1, dots, b_n) ≠ 0$, and consequently $bold(T)$ and $bold(U)$
  are $E$-equivalent. Switching to module terminology, we are now faced with the
  following situation:

  We are given a pair of $A$-modules $V$ and $W$, and we have a finite extension
  $E$ of $K$ such that
  $ V ⊗_K E ≅ W ⊗_K E $
  as $A ⊗_K E$-modules. Thus there exists an isomorphism
  $ theta: V ⊗_K E ≅ W ⊗_K E $<eq:noether-deuring-module-isomorphism>
  such that $theta(a y) = a theta(y)$ for $a in A$, $y in V ⊗_K E$, where we
  have identified $A$ and $A ⊗ 1$. But let
  $ E = K e_1 ⊕ dots ⊕ K e_r, quad r = (E: K). $
  Then
  $ V ⊗_K E = V ⊗ e_1 ⊕ dots ⊕ V ⊗ e_r, $
  so that as a left $A$-module, $V ⊗_K E$ is isomorphic to an external direct
  sum of $r$ copies of $V$. From @eq:noether-deuring-module-isomorphism we then
  deduce that
  $ V ∔ dots ∔ V ≅ W ∔ dots ∔ W $<eq:noether-deuring-repeated-sums>
  as $A$-modules, where $r$ summands occur on each side. Now express $V$ and $W$
  as direct sums of indecomposable $A$-modules. The Krull-#source(214)Schmidt
  theorem applied to @eq:noether-deuring-repeated-sums then shows that $V$ and
  $W$ have the same indecomposable summands, counted according to multiplicity.
  Therefore $V ≅ W$ as left $A$-modules, and the theorem is proved.
]

In module terminology, the above may be stated as

#theorem[
  Let $V, W$ be left $A$-modules where $A$ is a $K$-algebra, and let $L$ be an
  extension field of $K$. If $V^L ≅ W^L$ as $A^L$-modules, then $V ≅ W$ as
  $A$-modules.
]<th:noether-deuring-modules>

Turning next to question @case:scalar-extension-irreducibility-question, we
begin with

#definition[
  Let $A$ be a $K$-algebra, and $V$ an irreducible $A$-module. Call $V$
  _absolutely irreducible_ if $V^L$ is an irreducible $A^L$-module for every
  extension field $L$ of $K$. This terminology will also be used for matrix
  representations. An extension field $L$ of $K$ is called a _splitting field_
  for the $K$-algebra $A$ if every irreducible $A^L$-module is absolutely
  irreducible.
  #idx("Absolute irreducibility")
  #idx("Irreducible modules", "absolute irreducibility of")
  #idx("Splitting fields", "for an algebra")
]<def:absolute-irreducibility-splitting-field>

We have already seen in Chapter~@ch:representations-and-modules,
§@sec:representations-of-groups-and-algebras that an irreducible module need not
be absolutely irreducible, so that the answer to
@case:scalar-extension-irreducibility-question is negative. It is of importance,
therefore, to obtain a necessary and sufficient condition for absolute
irreducibility.

#theorem[
  An irreducible $A$-module $V$ is absolutely irreducible if and only if
  $ Hom_A lr((V, V)) ≅ K, $
  that is, if and only if the only $A$-endomorphisms of $V$ are left
  multiplications by elements of $K$.
]<th:absolute-irreducibility-endomorphisms>

#proof[
  The map $a mapsto a_L$ maps $A$ onto a subalgebra $B$ of $Hom_K lr((V, V))$.
  In §@sec:theorems-of-burnside-frobenius-and-schur we have shown that
  $ D = Hom_A lr((V, V)) = Hom_B lr((V, V)) $
  is a finite-dimensional division algebra over $K$, that
  $ B ≅ D_n, quad n = (V: D), $<eq:irreducible-action-matrix-ring>
  and that $V$ may be chosen as a minimal left ideal in the simple algebra $B$.
  Clearly $V$ is absolutely irreducible as an $A$-module if and only if $V$ is
  absolutely irreducible as a $B$-module.

  Suppose first that $Hom_A lr((V, V)) = K$. Then $D = K$ and $V$ is a minimal
  left ideal in $K_n$, so that $(V: K) = n$. If $L$ is any extension of $K$, we
  know that $V^L$ is a left ideal in $K_n^L$. However,
  $ K_n^L = K_n ⊗_K L ≅ L_n, $
  #source(215)and $(V^L: L) = (V: K) = n$, which shows that $V^L$ is a minimal
  left ideal in $K_n^L$. Thus $V^L$ is an irreducible $K_n^L$-module, which
  proves that $V$ is absolutely irreducible.

  Conversely, let $V$ be absolutely irreducible, and let $L$ be the algebraic
  closure of $K$. Then $V^L$ is a faithful irreducible $B^L$-module, as follows
  easily from the fact that $V$ is a faithful $B$-module. We conclude from
  Exercise~@exc:faithful-irreducible-module-simple-ring that $B^L$ is a simple
  ring and that $V^L$ is a minimal left ideal in $B^L$. But then
  @eq:split-semi-simple-algebra-components implies that
  $ B^L ≅ L_m, quad (V^L: L) = m $
  for some $m$, and consequently
  $ (B: K) = m^2, quad (V: K) = m. $
  Comparison with @eq:irreducible-action-matrix-ring yields
  $ m^2 = (B: K) = n^2 (D: K). $
  But also $(V: K) = (V: D)(D: K)$, that is, $m = n(D: K)$. Thus
  $(D: K)^2 = (D: K)$, and hence $D = K$, which completes the proof of the
  theorem.
]

As an immediate consequence of the above proof, we have

#idx(
  "Algebras",
  "over algebraically closed fields",
  target: [@cor:algebraic-closure-absolute-irreducibility],
)
#corollary[
  Let $V$ be an irreducible $A$-module, where $A$ is a $K$-algebra, and let $L$
  be the algebraic closure of $K$. If $V^L$ is irreducible, then $V$ is
  absolutely irreducible. In particular, for algebras over algebraically closed
  fields, every irreducible module is absolutely irreducible.
]<cor:algebraic-closure-absolute-irreducibility>

We have now settled questions @case:scalar-extension-irreducibility-question and
@case:scalar-extension-equivalence-question. We shall postpone until
Chapter~@ch:splitting-fields-and-separable-algebras the full answer to
@case:scalar-extension-semisimplicity-question and shall merely remark that it
is possible for $A^L$ to have a non-zero radical even when $A$ is a simple
algebra. (See Exercise~@exc:inseparable-scalar-extension-radical.)

To conclude this section, we shall obtain a further result for group algebras.
Let $G$ be a finite group; we call a field $K$ a _splitting field for $G$_ if
every irreducible $K G$-module is absolutely irreducible.#idx(
  "Splitting fields",
  "for a group",
) Surely any algebraically closed field is a splitting field for $G$, by virtue
of @cor:algebraic-closure-absolute-irreducibility. We now prove

#theorem[
  Given a finite group $G$, there exists an algebraic number field $K$ which is
  a splitting field for $G$.
]<th:group-algebra-number-splitting-field>

#proof[
  Let $L$ denote the algebraic closure of the rational field $Q$. Then $L G$ is
  an algebra over $L$ and is semi-simple by Maschke's theorem
  @th:maschke-modules; so, by @eq:split-semi-simple-algebra-components, we may
  write $L G$ as a direct sum of matrix algebras over $L$, say
  $ L G = L_(n_1) ∔ dots ∔ L_(n_r). $
  #source(216)Let
  $ {e_(i j)^((k)): 1 ≤ i, j ≤ n_k, 1 ≤ k ≤ r} $
  be a full set of matrix units in $L G$. These form an $L$-basis for $L G$ and
  multiply according to the rule
  $
    e_(i j)^((k)) e_(i' j')^((k')) = delta_(j i') delta_(k k')
    e_(i j')^((k)).
  $<eq:splitting-matrix-unit-products>
  For each $g in G$ we may write
  $
    g = sum_(i,j,k) alpha_(i j)^((k)) lr((g)) e_(i j)^((k)),
    quad alpha_(i j)^((k)) lr((g)) in L.
  $<eq:group-in-matrix-unit-basis>
  On the other hand, each matrix unit is in $L G$, so that also
  $
    e_(i j)^((k)) = sum_(g in G) beta_(i j k)^((g)) g,
    quad beta_(i j k)^((g)) in L.
  $<eq:matrix-units-in-group-basis>
  The coefficients
  $ {alpha_(i j)^((k)) lr((g)), beta_(i j k)^((g)): "all" i, j, k, g} $
  generate a finite extension $K$ of $Q$. From @eq:matrix-units-in-group-basis
  we see that each matrix unit lies in $K G$, and so, setting
  $ tilde(A) = "direct sum" sum_(i,j,k) K e_(i j)^((k)), $
  we see that $tilde(A)$ is a subalgebra of $K G$. But $tilde(A)$ contains each
  element of $G$ because of @eq:group-in-matrix-unit-basis, and hence
  $tilde(A) = K G$. Since $tilde(A)$ contains a full set of matrix units which
  form a $K$-basis for $tilde(A)$, we have
  $ K G = tilde(A) ≅ K_(n_1) ∔ dots ∔ K_(n_r). $
  By Theorem~@th:absolute-irreducibility-endomorphisms, every irreducible
  $tilde(A)$-module is absolutely irreducible, which proves that $K$ is a
  splitting field for $G$.
]

We may observe that the above proof also yields a more general result, namely

#claim[
  Let $A$ be a semi-simple algebra of finite dimension over a field $E$, let $F$
  be the algebraic closure of $E$, and suppose that $A^F$ is semi-simple. Then
  there exists a field $K$ such that $F supset K supset E$, $(K: E)$ is finite,
  and every irreducible $A^K$-module is absolutely irreducible.
]<prop:finite-splitting-extension>

The proof is left to the exercises.

We conclude with the basic result

#theorem[
  Any extension of a splitting field is a splitting field. More precisely, let
  $K$ be a splitting field for the finite-dimensional $K$-algebra $A$, and let
  $L$ be any extension field of $K$. Then $L$ is also a splitting #source(
    217,
  )field for the algebra $A$. Furthermore, if $V_1, dots, V_r$ are a full set of
  non-isomorphic irreducible $A$-modules, then $V_1^L, dots, V_r^L$ are a full
  set of non-isomorphic irreducible $A^L$-modules.
]<th:splitting-field-extension>

#proof[
  Since $K$ is a splitting field for $A$, we may write
  $ A slash rad A ≅ K_(n_1) ∔ dots ∔ K_(n_r), $
  and choose $V_i$ to be a minimal left ideal in $K_(n_i)$, $1 ≤ i ≤ r$. Then
  $ (A slash rad A)^L ≅ (sum K_(n_i))^L = sum K_(n_i)^L ≅ sum L_(n_i), $
  so that every irreducible $(A slash rad A)^L$-module is of the form $V_i^L$
  for some $i$.

  On the other hand, let $W$ be any irreducible $A^L$-module. Then
  $rad (A^L) dot W = 0$, and since
  $ (rad A)^L subset rad (A^L), $
  this shows that $W$ is an irreducible $A^L slash (rad A)^L$-module. However
  $ A^L slash (rad A)^L = (A slash rad A)^L, $
  and so $W = V_i^L$ for some $i$. But $V_i$ is absolutely irreducible, whence
  so is $W$. Thus each irreducible $A^L$-module is absolutely irreducible,
  whence $L$ is a splitting field for $A$. We have also established that
  $V_1^L, dots, V_r^L$ are a full set of irreducible $A^L$-modules, no two of
  which may be isomorphic [by @th:noether-deuring-modules]. This proves the
  theorem.
]

#corollary[
  Keeping the above notation, we have
  $ rad (A^L) = (rad A)^L. $
]<cor:splitting-radical-scalar-extension>

#proof[
  Since $rad (A^L)$ annihilates every irreducible $A^L$-module, it must
  annihilate $A^L slash (rad A)^L$. This implies that
  $ rad (A^L) subset (rad A)^L, $
  whence the result follows.
]

#corollary[
  Let $A$ be a finite-dimensional algebra over a field $K$, and let $E supset K$
  be a splitting field for $A$. Then any extension field $L$ containing $E$ is
  also a splitting field for $A$.
]<cor:splitting-field-tower>

#proof[
  By hypothesis $E$ is a splitting field for $A^E$, whence, by
  @th:splitting-field-extension, $L$ is also a splitting field for $A^E$; that
  is, every irreducible $(A^E)^L$-module is absolutely irreducible. Since
  $(A^E)^L ≅ A^L$, this shows that $L$ is a splitting field for $A$.
]

#source(218)
#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $F$ be the prime field with $p$ elements, $K = F(t)$ a simple
  transcendental extension of $F$, and let $L = K(theta)$ where
  $Irr(theta, K) = X^p - t$. Show that $L ⊗_K L$ is a commutative algebra over
  $K$ which has non-zero nilpotent elements, and hence is not semi-simple.
]<exc:inseparable-scalar-extension-radical>

#exercise[
  Let $S$ be an irreducible set of linear transformations on a vector space $V$
  over a field $K$. Show that $S$ is absolutely irreducible if and only if the
  only elements of $Hom_K lr((V, V))$ which commute with all elements of $S$ are
  the scalar multiplications $v mapsto alpha v$, $alpha in K$.
]<exc:absolute-irreducibility-scalar-commutant>

#exercise[
  Show that irreducible modules given in
  §@sec:irreducible-representations-of-the-symmetric-group are absolutely
  irreducible.
]<exc:symmetric-group-absolute-irreducibility>

#exercise[
  Give the details of the proof of @prop:finite-splitting-extension.
]<exc:finite-splitting-extension-details>

#exercise[
  Let $bold(T): A arrow K_d$ be a $K$-representation of a $K$-algebra $A$. Show
  that $bold(T)$ is absolutely irreducible if and only if
  $(bold(T)(A): K) = d^2$ where
  $ bold(T)(A) = {bold(T)(a): a in A}. $
]<exc:absolute-irreducible-image-dimension>

#exercise[
  Let $G$ be a finite abelian group of exponent $n$. Prove that $Q(root(n, 1))$
  is a splitting field for $G$.
]<exc:abelian-group-cyclotomic-splitting>

#exercise[
  Let $A$ be a finite-dimensional $K$-algebra, and let $V_1, dots, V_r$ be a
  full set of non-isomorphic irreducible $A$-modules. Set
  $D_i = Hom_A lr((V_i, V_i))$. Show that
  $ (A slash rad A: K) = sum_(i=1)^r (D_i: K)^(-1) (V_i: K)^2. $
  In particular, if $A$ is semi-simple, show that $K$ is a splitting field for
  $A$ if and only if
  $ (A: K) = sum_(i=1)^r (V_i: K)^2. $
]<exc:semi-simple-algebra-splitting-dimension>

#exercise[
  Let $G$ be a finite group, let $K subset L$ be fields for which
  $char K ∤ [G: 1]$, and let $W$ be an irreducible $L G$-module. Show that $W$
  is isomorphic to a direct summand of $V^L$ for some irreducible $K G$-module
  $V$. #hint[@exc:irreducibles-descend-as-summands][
    Since $L G$ is semi-simple, $W$ is a direct summand of $L G$. But
    $L G = (K G)^L$, and since $K G$ is a direct sum $sum V_i$ of irreducible
    $K G$-modules ${V_i}$, we have
    $ L G = sum_i V_i^L. $
    Each $V_i^L$ can in turn be written as a direct sum of irreducible
    $L G$-modules, and $W$ must be isomorphic to one of these summands for some
    $i$.
  ]<hint:irreducibles-descend-as-summands>
]<exc:irreducibles-descend-as-summands>

#exercise[
  Show that Wedderburn's theorem~@th:wedderburn-nilpotent-basis remains valid
  even without the hypothesis that $K$ be algebraically closed.
]<exc:nilpotent-basis-arbitrary-field>
