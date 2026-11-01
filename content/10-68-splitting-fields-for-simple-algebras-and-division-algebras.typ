#import "main-defs.typ": *
#import "statements.typ": *

== Splitting Fields for Simple Algebras and Division Algebras
<sec:splitting-fields-for-simple-algebras-and-division-algebras>

#idx(
  "Splitting fields",
  "for division algebras",
  target: [@sec:splitting-fields-for-simple-algebras-and-division-algebras],
)
#idx(
  "Splitting fields",
  "for simple algebras",
  target: [@sec:splitting-fields-for-simple-algebras-and-division-algebras],
)
The subject of this section is an extensive one, but we shall restrict ourselves
to those results which are needed in this book. For more comprehensive
discussions the reader may consult Jacobson [@bib:Jacobson1943], Artin, Nesbitt,
Thrall [@bib:Artin1944], and Bourbaki [@bib:Bourbaki1958].

Let $A$ be a simple algebra over a field $F$ such that $(A: F)$ is finite, and
let $K$ be the center of $A$. By Wedderburn's theorem, $A ≅ D_r$ where $D$ is a
division algebra over $F$. It follows easily that the center of $A$ is
isomorphic to the center of $D$, and is a finite extension field of $F$. Both
$D$ and $A$ may be viewed as algebras over $K$, and the next result shows why it
is convenient to study $A$ as an algebra over its center.
#idx("Wedderburn's theorem")

#theorem[
  Let $A$ be a simple algebra with center $K$, and let #source(466)$E$ be an
  extension field of $K$. Then $A^E$ (i.e., $A ⊗_K E$) is a simple algebra with
  center $E$.
]<th:central-simple-scalar-extension>

#proof[
  Let $B != 0$ be a two-sided ideal in $A^E$. We need prove only that $B$
  contains an element $a ⊗ e != 0$ for some $a in A$ and $e in E$. For then $B$
  contains $a ⊗ e E = a ⊗ E$ and hence contains $A a A ⊗ E = A(a ⊗ E)A$. But
  $A a A = A$ because $A$ is simple; hence $B$ contains $A ⊗ E$, and thus $A^E$
  is simple. Now suppose that $B$ does not contain any non-zero elements of the
  form $a ⊗ e$. Among all elements
  $ b = sum_(i=1)^s a_i ⊗ e_i in B, quad a_i in A, e_i in E, $
  with the $lr({e_i})$ linearly independent over $K$, choose a non-zero element
  $b$ for which $s$ is as small as possible. Then $s > 1$, and $a_1 != 0$.
  Keeping $e_1, dots, e_s$ fixed, consider the set $A_1$ of all elements
  $a'_1 in A$ such that
  $ a'_1 ⊗ e_1 + sum_2^s a'_i ⊗ e_i in B, $
  <eq:minimal-tensor-ideal-coefficients>
  for some elements $lr({a'_i}) in A$. Since $B$ contains the sum of any two
  elements of the form @eq:minimal-tensor-ideal-coefficients as well as
  $
    a(a'_1 ⊗ e_1) + a lr((sum_2^s a'_i ⊗ e_i))
    = a a'_1 ⊗ e_1 + sum_2^s a a'_i ⊗ e_i
  $
  and
  $
    (a'_1 ⊗ e_1)a + lr((sum_2^s a'_i ⊗ e_i))a
    = a'_1 a ⊗ e_1 + sum_2^s a'_i a ⊗ e_i
  $
  for all $a in A$, it follows that $A_1$ is an ideal in $A$ different from
  zero. The fact that $A$ is a simple algebra implies that $A_1 = A$; hence
  $ b^* = 1 ⊗ e_1 + sum_2^s a'_i ⊗ e_i in B $
  <eq:minimal-tensor-ideal-unit-coefficient>
  for some $lr({a'_i})$ in $A$. Then, for all $a in A$,
  $ b^* a - a b^* in B, $
  and it follows that
  $ sum_(i=2)^s (a'_i a - a a'_i) ⊗ e_i in B. $
  #source(467)Because of the way $s$ was chosen, this element is zero, and since
  the $lr({e_i})$ are linearly independent over $K$, we have
  $ a'_i a = a a'_i, quad i = 2, dots, s, a in A. $
  Therefore the $lr({a'_i})$ all belong to the center $K$ of $A$, and since we
  are taking tensor products with respect to $K$,
  @eq:minimal-tensor-ideal-unit-coefficient becomes
  $ 1 ⊗ lr((e_1 + sum a'_i e_i)) in B. $
  This contradicts the way $s$ was chosen, and the proof of the first statement
  is completed. A similar argument shows that the center of $A^E$ is $E$, and
  the theorem is proved.
]

From Definition~@def:absolute-irreducibility-splitting-field, we recall that if
$A$ is an algebra over $K$, an extension field $E$ of $K$ is a _splitting
field_#idx("Splitting fields", "for an algebra") for $A$ if every irreducible
$A^E$-module is absolutely irreducible where $A^E = A ⊗_K E$. The next result
gives a more useful characterization of splitting fields of simple algebras.

#theorem[
  Let $A$ be a simple algebra with center $K$. An extension field $E$ of $K$ is
  a splitting field for $A$ if and only if $A^E ≅ E_t$ for some positive integer
  $t$.
]<th:central-simple-splitting-matrix-algebra>

#proof[
  By the preceding theorem, we know that $A^E$ is a simple algebra over $E$, and
  hence by Wedderburn's theorem~@th:wedderburn-simple-ring, we have $A^E ≅ D_t$
  for some division algebra $D$ over $E$. If $V$ is an irreducible $A^E$-module,
  it follows from §~@sec:the-structure-of-simple-rings that
  $ Hom_(A^E) lr((V, V)) ≅ D. $
  Thus $E$ is a splitting field for $A$ if and only if $D ≅ E$, by
  @th:absolute-irreducibility-endomorphisms.
]

#corollary[
  Let $A$ be a simple algebra over its center $K$ such that $A ≅ D_t$, where $D$
  is a division algebra over $K$. Then an extension field $L$ of $K$ is a
  splitting field for $A$ if and only if $L$ is a splitting field for $D$.
]<cor:matrix-algebra-splitting-field>

#proof[
  First, let $D ⊗_K L ≅ L_r$; then
  $
    D_t ⊗_K L & ≅ (K_t ⊗_K D) ⊗_K L \
              & ≅ K_t ⊗_K (D ⊗_K L) ≅ K_t ⊗_K L_r \
              & ≅ L_(t r)
  $
  by the results in §~@sec:tensor-products (see Exercises
  @exc:tensor-matrices-over-algebra and @exc:tensor-endomorphism-products in
  particular.) It follows from
  Theorem~@th:central-simple-splitting-matrix-algebra that $L$ is a splitting
  field for $A$. Conversely, suppose $L$ is a splitting field for $D_t$. Then by
  Theorem~@th:central-simple-splitting-matrix-algebra,
  $ D_t ⊗_K L ≅ L_u $
  #source(468)for some $u$. On the other hand,
  Theorem~@th:central-simple-scalar-extension implies that $D ⊗_K L$ is a simple
  algebra; hence there is a division algebra $E$ over $L$ such that
  $ D ⊗_K L ≅ E_v, $
  for some $v$. Then
  $
    D_t ⊗_K L ≅ K_t ⊗_K (D ⊗_K L)
    ≅ K_t ⊗_K E_v ≅ E_(t v).
  $
  By the uniqueness part of the Wedderburn theorem
  [Theorem~@th:wedderburn-simple-ring], we have $E ≅ L$; hence $D ⊗_K L ≅ L_v$
  and $L$ is a splitting field for $D$.
]

Because of Corollary~@cor:matrix-algebra-splitting-field, the study of splitting
fields for a simple algebra $A$ with center $K$ is reduced to the construction
of splitting fields of the division algebra part of $A$. With this in mind, we
can settle the problem of existence of splitting fields of simple algebras by
means of the following basic theorem.

#theorem[
  Let $D$ be a division algebra with center $K$ such that $(D: K)$ is finite,
  and let $E$ be any maximal subfield of $D$. Then $E$ is a splitting field for
  $D$. Moreover
  $ (D: K) = (E: K)^2. $
]<th:maximal-subfield-splits-division-algebra>

#proof[
  Clearly $E supset K$; otherwise $E K$ is a subfield of $D$ properly containing
  $E$. We may view $D$ as a right $E$-module and as a left $D$-module. Thus $D$
  is a $(D, E)$-bimodule since
  $ (delta d)e = delta(d e), quad delta, d in D, e in E. $
  Let $delta_L$ denote the left multiplication by $delta in D$, and $e_R$ the
  right multiplication by $e in E$. Then we have
  $ delta_L e_R = e_R delta_L, quad e in E, delta in D. $
  Let $S = D_L dot E_R = lr(
    {
      sum delta_L^((i)) e_R^((i)):
      delta^((i)) in D, e^((i)) in E
    }
  )$. Then $S$ is a subring of $Hom_E lr((D, D))$ where $D$ is viewed as a right
  $E$-space. We remark also that the right dimension $(D: E)$ is finite.

  Now form $Hom_S lr((D, D))$. For any $phi in Hom_S lr((D, D))$, we have
  $delta_L phi = phi delta_L$, $delta in D$. Therefore $phi = x_R$ for some
  $x in D$, and the mapping
  $ phi arrow x_R $
  is an isomorphism of $Hom_S lr((D, D))$ onto a division subalgebra $Gamma_R$
  of $D_R$ such that $Gamma_R supset E_R$. Moreover $E_R$ is contained in the
  center of $Gamma_R$ since $S supset E_R$. If $r_R in Gamma_R$, then $E_R[r_R]$
  is a subfield of $D_R$ containing $E_R$, and, since $E_R$ is a maximal
  subfield of $D_R$, we have $Gamma_R = E_R$. We have now shown that
  $Hom_S lr((D, D)) = E_R$. We observe also that, because $D$ is a division
  algebra, the only $S$-submodules of #source(469)$D$ are $(0)$ and $D$, since
  $S supset D_L$. By the results in §§~@sec:the-structure-of-simple-rings and
  @sec:theorems-of-burnside-frobenius-and-schur, we have
  $ S = D_L E_R = Hom_(E_R) lr((D, D)) ≅ E_d $
  where $d$ is the right dimension of $D$ over $E$.

  On the other hand,
  $ sum delta^((i)) ⊗ e^((i)) arrow sum delta_L^((i)) e_R^((i)) $
  is a homomorphism of $D ⊗_K E$ onto $D_L E_R$. Since $D ⊗_K E$ is a simple
  algebra by Theorem~@th:central-simple-scalar-extension, we have
  $ D ⊗_K E ≅ D_L E_R ≅ E_d, $
  which proves that $E$ is a splitting field for $D$. Comparing dimensions, we
  have
  $ (D: K)(E: K) = d^2(E: K); $
  consequently,
  $ (D: K) = d^2 $
  where $d = (D: E)$. We have also $d^2 = (D: E)(E: K)$, and it follows that
  $d = (E: K)$. This completes the proof of the theorem.
]

We emphasize that the previous theorem asserts that $sqrt((D: K))$ is the
dimension of any maximal subfield of $D$. The next theorem shows that the
maximal subfields are the splitting fields of least dimension over $K$.

#theorem[
  Let $D$ be a division algebra with center $K$, and let $E$ be any finite
  algebraic extension of $K$ which is a splitting field for $D$ (note that $E$
  is not assumed to be a subfield of $D$). Then
  $ sqrt((D: K)) divides (E: K). $
]<th:division-index-divides-splitting-degree>

#proof[
  By Theorem~@th:central-simple-splitting-matrix-algebra we have
  $ D ⊗_K E ≅ E_r $
  <eq:division-algebra-splitting-matrix>
  for some positive integer $r$. Any minimal left ideal of $D ⊗_K E$ is a left
  $D$-module, and is consequently a direct sum of a certain number $h$ of copies
  of $D$. Since $D ⊗_K E$ is a direct sum of $r$ minimal left ideals, we see
  that $D ⊗_K E$ is a direct sum of $r h$ copies of $D$. On the other hand,
  $D ⊗_K E$ is a free left $D$-module with a basis of $(E: K)$-elements.
  Therefore $(E: K) = r h$.

  Taking dimensions over $K$ in @eq:division-algebra-splitting-matrix, we have
  also $(D: K) = r^2$. Combining these results we have
  $ sqrt((D: K)) divides (E: K), $
  #source(470)and the theorem is proved.
]

The number $d = sqrt((D: K))$ will be called the _index_ of $D$.
#idx("Index of $D$", "definition of")

We conclude this section with a proof due to Witt [@bib:Witt1931] of
Wedderburn's theorem that every finite skewfield is a field.

#theorem[
  Every finite skewfield $D$ satisfies the commutative law for multiplication.
  #idx("Wedderburn's theorem", target: [@th:finite-division-ring-commutative])
  #idx(
    "Commutative law for finite skewfields",
    target: [@th:finite-division-ring-commutative],
  )
]<th:finite-division-ring-commutative>

#proof[
  Let $K$ be the center of $D$. The skewfield $D$ is a finite dimensional vector
  space over the finite field $K$. Now $K$ contains $q$ elements, where $q$ is a
  prime power, and therefore $D$ contains $q^n$ elements where $n = (D: K)$. We
  are trying to prove that $n = 1$. Suppose instead that $n > 1$; we shall
  derive a contradiction.

  Let $K^*$ and $D^*$ denote the multiplicative groups of $K$ and $D$,
  respectively. Then $K^*$ is the center of $D^*$, and we have
  $[D^*: 1] = q^n - 1$ and $[K^*: 1] = q - 1$. The class equation for $D^*$ [see
  @eq:class-equation] has the form
  $
    q^n-1=q-1+sum_(C(x)≠D^*)[D^*:C(x)],^#footnote(numbering: _ => "†")[
      $C(x)$ is the centralizer of $x in D^*$.
    ]
  $
  the sum being taken over some elements $lr({x})$ in $D^*$. Let $x in D^*$ be
  such that $C(x) != D^*$; then $C(x)$ is the multiplicative group $C^*$ of a
  subskewfield $C$ of $D$, and clearly $C supset K$. Therefore
  $ [D^*: C(x)] = [D^*: C^*] = (q^n - 1)/(c - 1) $
  where $q^n$ is the number of elements in $D$ and $c$ the number of elements in
  $C$. If $d = (C: K)$, $C$ contains $q^d$ elements; furthermore
  $(D: K) = (D: C)d$, and $d < n$ since $C(x) != D^*$. The class equation then
  becomes
  $ q^n - 1 = q - 1 + sum_d (q^n - 1)/(q^d - 1) $
  <eq:finite-division-ring-class-equation>
  where the sum is taken over certain proper divisors $d$ of $n$, and possibly
  there is more than one summand for a given $d$. We may write
  $
    q^n - 1 = product_(m divides n) Phi_m lr((q)), quad
    q^d - 1 = product_(m divides d) Phi_m lr((q))
  $
  where $Phi_m lr((X))$ is the cyclotomic polynomial of order $m$. From
  @eq:finite-division-ring-class-equation, it follows at once that
  $Phi_n lr((q)) divides (q - 1)$. But #source(471)$
    Phi_n lr((q)) = product_i (q - zeta_i)
  $
  <eq:cyclotomic-primitive-root-product>
  where the $lr({zeta_i})$ are the $phi(n)$ primitive $n$th roots of $1$. We now
  show that
  $ abs(Phi_n lr((q))) > q - 1. $
  The result is obvious for $n = 2$ since $Phi_2 lr((q)) = q + 1$. When $n > 2$,
  there are at least two factors in @eq:cyclotomic-primitive-root-product, and
  we have for each factor
  $ abs(q - zeta_i) > q - 1 $
  (since no $zeta_i = 1$), whence
  $ abs(Phi_n lr((q))) > (q - 1)^(phi(n)) >= q - 1. $
  This contradicts our earlier result that $Phi_n lr((q)) divides (q - 1)$, and
  the theorem is proved.
]
