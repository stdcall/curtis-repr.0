#import "main-defs.typ": *
#import "statements.typ": *

== Frobenius and Quasi-Frobenius Algebras
<sec:frobenius-and-quasi-frobenius-algebras>

#idx(
  "Quasi-Frobenius algebras",
  target: [@sec:frobenius-and-quasi-frobenius-algebras],
)

Every finite-dimensional algebra $A$ has two natural representations. The _#idx(
  "First regular representation",
)first regular representation_ of $A$ is the representation afforded by the left
regular module $lmodule(A, A)$. The _#idx("Second regular representation")second
regular representation_ is the representation afforded by the $K$-dual $(A_A)^*$
of the right regular module $A_A$. Frobenius was the first to study algebras for
which these representations are equivalent.

#definition[
  A finite-dimensional algebra $A$ over $K$ is called a _Frobenius algebra_ if
  the left $A$-modules $lmodule(A, A)$ and $(A_A)^*$ are isomorphic. An algebra
  $A$ is called a _quasi-Frobenius algebra_ if the modules $lmodule(A, A)$ and
  $(A_A)^*$ have the same distinct indecomposable components, although possibly
  with different multiplicities.
  #idx(
    "Frobenius algebras",
    "definition of",
    target: [@def:frobenius-quasi-frobenius-algebra],
  )
  #idx(
    "Quasi-Frobenius algebras",
    "definition of",
    target: [@def:frobenius-quasi-frobenius-algebra],
  )
]<def:frobenius-quasi-frobenius-algebra>

The reader interested primarily in modular representations of groups will need
from this section only the equivalence of statements
@case:frobenius-algebra-regular-dual, @case:frobenius-algebra-associative-form,
and @case:frobenius-algebra-kernel-functional of Theorem
@th:frobenius-algebra-characterizations, and
@lem:semisimple-left-right-ideal-dimensions–@th:frobenius-perfect-multiplicity,
which can be read at this point without any preliminary discussion.

Quasi-Frobenius rings have already been defined in
Chapter~@ch:non-semi-simple-rings [see Definition @def:quasi-frobenius-ring],
and our first task is to show that this #source(426)definition is consistent
with @def:frobenius-quasi-frobenius-algebra.

#theorem[
  The following statements concerning a finite dimensional algebra $A$ are
  equivalent:
  #case-list(
    numbering: "(i)",
    [#case[
      $A$ is a quasi-Frobenius algebra in the sense of Definition
      @def:frobenius-quasi-frobenius-algebra.
    ]<case:quasi-frobenius-algebra-regular-dual>],
    [#case[
      For every left ideal $L$ and right ideal $R$ in $A$, we have
      $ l(r(L)) = L, quad r(l(R)) = R $
      [that is, $A$ is quasi-Frobenius in the sense of Definition
      @def:quasi-frobenius-ring].
    ]<case:quasi-frobenius-algebra-annihilators>],
    [#case[
      $lmodule(A, A)$ is injective.
    ]<case:quasi-frobenius-algebra-injective-regular>],
  )
]<th:quasi-frobenius-algebra-characterizations>

#proof[
  The equivalence of @case:quasi-frobenius-algebra-annihilators and
  @case:quasi-frobenius-algebra-injective-regular has already been proved in
  Theorem @th:quasi-frobenius-equivalences. We shall prove here only that
  @case:quasi-frobenius-algebra-regular-dual and
  @case:quasi-frobenius-algebra-injective-regular are equivalent.

  Assuming @case:quasi-frobenius-algebra-regular-dual, it follows that the
  indecomposable components of $lmodule(A, A)$ are isomorphic to $K$-duals of
  principal indecomposable right $A$-modules. By Lemma
  @lem:dual-idempotent-right-ideal-injective and Theorem
  @th:injective-direct-sum-summands, we conclude that $lmodule(A, A)$ is
  injective.

  Conversely, suppose $lmodule(A, A)$ is injective. By the Krull-Schmidt theorem
  and Theorem @th:nagao-nakayama-injective-modules, it follows that every
  indecomposable component of $lmodule(A, A)$ is isomorphic to the $K$-dual of a
  principal indecomposable right $A$ module. It remains to prove that for every
  principal indecomposable right $A$-module $V$, its $K$-dual $V^*$ is
  isomorphic to a component of $lmodule(A, A)$. This will follow if we can prove
  that the number of non-isomorphic indecomposable components of $lmodule(A, A)$
  and $(A_A)^*$ are the same, and for this it is sufficient to prove that
  $lmodule(A, A)$ and $A_A$ have the same number of non-isomorphic
  indecomposable components. The number of non-isomorphic indecomposable
  components of $lmodule(A, A)$ is, by Corollary
  @cor:principal-indecomposable-irreducible-correspondence and Theorem
  @th:irreducible-modules-radical-quotient, equal to the number of irreducible
  left modules of the semi-simple algebra $A/N$, where $N = rad A$. Similarly,
  the number of non-isomorphic indecomposable components of $A_A$ is equal to
  the number of irreducible right modules of $A/N$. From Theorem
  @th:semi-simple-ring-simple-component-decomposition, the number of irreducible
  left modules of $A/N$ is equal to the number of simple components of $A/N$;
  and this, in turn, is equal to the number of irreducible right modules. This
  completes the proof of the theorem.
]

The next theorem establishes the equivalence of several important and useful
characterizations of Frobenius algebras.

#theorem[
  The following statements about a finite-dimensional algebra $A$ are
  equivalent:
  #case-list(
    numbering: "(i)",
    [#case[
      $A$ is a Frobenius algebra.
    ]<case:frobenius-algebra-regular-dual>],
    [#case[
      #source(427)
      There exists a non-degenerate bilinear form $f: A times A -> K$ which is
      associative in the sense that
      $ f(a b,c) = f(a,b c), quad a,b,c in A. $
    ]<case:frobenius-algebra-associative-form>],
    [#case[
      There exists a linear function $lambda in A^*$ whose kernel $lambda^perp$
      contains no left or right ideals different from zero.
    ]<case:frobenius-algebra-kernel-functional>],
    [#case[
      For all left ideals $L$ and right ideals $R$ in $A$ we have
      $
        l(r(L)) = L, "and" (r(L):K) + (L:K) = (A:K)\; \
        r(l(R)) = R, "and" (l(R):K) + (R:K) = (A:K).
      $
    ]<case:frobenius-algebra-annihilator-dimensions>],
  )
  #idx(
    "Non-degenerate bilinear form, associative",
    target: [@th:frobenius-algebra-characterizations],
  )
]<th:frobenius-algebra-characterizations>
#idx(
  "Associative non-degenerate bilinear form",
  target: [@case:frobenius-algebra-associative-form],
)

#proof[
  Condition @case:frobenius-algebra-regular-dual implies
  @case:frobenius-algebra-associative-form. We are given $lmodule(A, A) ≅ A_A^*$
  as left $A$-modules. Let $theta: lmodule(A, A) -> A_A^*$ be the given
  $A$-isomorphism. Then $theta(a b) = a theta(b)$ for all $a,b in A$. This
  formula means that for all $x in A$, we have
  $ theta(a b)x = (a theta(b))x = theta(b)x a, $
  <eq:frobenius-dual-regular-linearity>
  We define a bilinear function $f: A times A -> K$ by setting
  $ f(x,y) = theta(y)x. $
  Then $f$ is non-degenerate because $theta$ is a $K$-isomorphism; in fact,
  $f(A,y) = 0$ implies $theta(y) = 0$, hence $y = 0$, and it is easily checked
  that we must also have $f(x,A) = 0$ implying $x = 0$ (see
  Exercise~@exc:bilinear-one-sided-nondegeneracy). The associative property of
  $f$,
  $ f(x y,z) = f(x,y z), quad x,y,z in A, $
  is clear from @eq:frobenius-dual-regular-linearity, and we have proved that
  @case:frobenius-algebra-regular-dual implies
  @case:frobenius-algebra-associative-form. Conversely, suppose
  @case:frobenius-algebra-associative-form holds, and let $f$ be the given
  associative non-degenerate bilinear form on $A$. Define
  $theta: lmodule(A, A) -> A_A^*$ by setting
  $ theta(y)x = f(x,y), quad x,y in A. $
  Then $theta$ is a $K$-isomorphism because $f$ is non-degenerate, and is an
  $A$-isomorphism because $f$ is associative. Thus
  @case:frobenius-algebra-regular-dual and
  @case:frobenius-algebra-associative-form are equivalent.

  Now we prove that @case:frobenius-algebra-associative-form implies
  @case:frobenius-algebra-kernel-functional. Given the bilinear function
  $f(x,y)$, we define a linear function $lambda$ by
  $ lambda(x) = f(x,1), quad x in A. $
  Then $lambda(x A) = 0$ implies $f(x A,1) = f(x,A) = 0$, and because $f$ is
  non-degenerate, $x = 0$. Similarly, $lambda(A x) = 0$ implies $x = 0$, and it
  follows that the kernel of $lambda$ contains no left or right ideals different
  from zero.

  #source(428)
  Conversely, given a linear function $lambda$ as in
  @case:frobenius-algebra-kernel-functional, we define
  $ f(x,y) = lambda(x y) $
  and verify at once that $f$ satisfies
  @case:frobenius-algebra-associative-form. At this point, we have proved the
  equivalence of @case:frobenius-algebra-regular-dual,
  @case:frobenius-algebra-associative-form, and
  @case:frobenius-algebra-kernel-functional.

  Next we prove that @case:frobenius-algebra-associative-form implies
  @case:frobenius-algebra-annihilator-dimensions. Let $L$ be a left ideal in
  $A$; we then assert that
  $ r(L) = {x in A: f(L,x) = 0}. $
  If $u in r(L)$, then $f(L,u) = f(L u,1) = 0$, whereas $f(L,x) = 0$ implies
  $f(A L,x) = f(A,L x) = 0$, and $L x = 0$. Thus we have shown $r(L) = L^perp$;
  similarly we have $l(R) = R^perp$. The assertions made in
  @case:frobenius-algebra-annihilator-dimensions are now immediate from the
  standard properties of annihilators of subspaces in pairs of vector spaces
  which are dual with respect to a non-degenerate bilinear form. (See for
  example Jacobson [@bib:Jacobson1952].)

  Finally we establish the most difficult implication: Condition
  @case:frobenius-algebra-annihilator-dimensions implies
  @case:frobenius-algebra-regular-dual. From the relations $l(r(L)) = L$ and
  $r(l(R)) = R$ for all left ideals $L$ and right ideals $R$, we know that $A$
  is a quasi-Frobenius algebra. By Theorem
  @th:quasi-frobenius-algebra-characterizations, the distinct indecomposable
  components of $lmodule(A, A)$ and $A_A^*$ are the same. Let
  ${A e_1,dots,A e_r}$ be a full set of non-isomorphic principal indecomposable
  left modules; by @cor:left-right-indecomposable-idempotent-ideals and the
  proof of @th:quasi-frobenius-algebra-characterizations, ${e_1 A,dots,e_r A}$
  is a full set of non-isomorphic principal indecomposable right $A$-modules.
  For each $k$, $1 <= k <= r$, $(e_k A)^*$ is isomorphic to exactly one module
  $A e_(pi(k))$, $1 <= pi(k) <= r$. The mapping $k arrow.r pi(k)$ is a
  permutation of ${1,2,dots,r}$. For each $k$, $1 <= k <= r$, let $f(k)$ denote
  the number of summands isomorphic to $A e_k$ in a direct decomposition of
  $lmodule(A, A)$ into indecomposable submodules. Our objective is to prove that
  $lmodule(A, A) ≅ A_A^*$, and this will be accomplished if we can prove that
  $ f(k) = f(pi(k)), quad 1 <= k <= r. $
  <eq:frobenius-permutation-multiplicity>

  Now let $N = rad A$. By Theorem @th:quasi-frobenius-socle-indecomposables,
  $l(N) = r(N)$; we shall denote the completely reducible left and right
  $A$-module $l(N)$ $(=r(N))$ by $S$. Throughout the proof, we shall set
  $ overline(a) = a + N $
  to denote the image of $a in A$ under the natural map of $A$ onto the
  semi-simple algebra $A/N = overline(A)$. By Theorem
  @th:principal-indecomposable-simple-top, $overline(A) overline(e)_i$ is an
  irreducible $overline(A)$-module, and the multiplicity $f(k)$ of $A e_k$ in
  $lmodule(A, A)$ is equal #source(429)to the multiplicity of
  $overline(A) overline(e)_k$ in $lmodule(overline(A), overline(A))$. By the
  results of §@sec:the-structure-of-simple-rings, we see therefore that $f(k)$
  is equal to the right dimension of $overline(A) overline(e)_k$ over the
  division algebra $overline(e)_k overline(A) overline(e)_k$. An analogous
  argument shows that $f(k)$ is also equal to the left dimension of
  $overline(e)_k overline(A)$ over $overline(e)_k overline(A) overline(e)_k$.

  Now we turn to the properties of the permutation $k arrow.r pi(k)$. We prove
  first that, for each $k$, $1 <= k <= r$, we have
  $ overline(A) overline(e)_k ≅ S e_(pi(k)) $
  <eq:frobenius-simple-top-socle-permutation>
  as left $A$-modules. We begin by noting that Theorem
  @th:quasi-frobenius-socle-indecomposables (applied to right modules) asserts
  that $e_k S$ is the unique minimal subideal of $e_k A$; consequently,
  $(e_k S)^perp$ is the unique maximal subideal of $(e_k A)^* ≅ A e_(pi(k))$. By
  Theorem @th:composition-factor-primitive-idempotent-test,
  $ e_(pi(k)) (e_k A)^* subset.not (e_k S)^perp. $
  Therefore for some non-zero $phi$ in $(e_k A)^*$, we have
  $ (e_(pi(k)) phi)(e_k S) = phi(e_k S e_(pi(k))) != 0. $
  It follows that
  $ e_k S e_(pi(k)) != 0, $
  <eq:frobenius-socle-corner-nonzero>
  which implies by Theorem @th:composition-factor-primitive-idempotent-test that
  @eq:frobenius-simple-top-socle-permutation is valid. The relation
  @eq:frobenius-socle-corner-nonzero also implies that
  $ overline(e)_(pi(k)) overline(A) ≅ e_k S $
  <eq:frobenius-right-top-socle-permutation>
  as right $A$-modules.

  Now let $D$ be the division algebra $overline(e)_k overline(A) overline(e)_k$,
  and let $D' = overline(e)_(pi(k)) overline(A) overline(e)_(pi(k))$. Then
  @eq:frobenius-simple-top-socle-permutation and
  @eq:frobenius-right-top-socle-permutation imply that
  $ e_k S e_(pi(k)) ≅ D quad "and" quad e_k S e_(pi(k)) ≅ D' $
  as $K$-spaces. Therefore
  $
    (overline(e)_k overline(A) overline(e)_k:K)
    = (overline(e)_(pi(k)) overline(A) overline(e)_(pi(k)):K).
  $
  <eq:frobenius-permuted-division-dimensions>

  So far we have not used the information in
  @case:frobenius-algebra-annihilator-dimensions concerning the dimensions of
  the annihilators. From these relations we have (see the first part of the
  proof of @th:quasi-frobenius-equivalences)
  $
    (e_k S:K) & = (A:K) - (l(e_k S):K) \
              & = (A:K) - (N e_k + A(1-e_k):K) \
              & = (overline(A) overline(e)_k:K).
  $
  <eq:frobenius-left-top-socle-dimension>
  On the other hand, @eq:frobenius-right-top-socle-permutation implies
  #source(430)
  $ (e_k S:K) = (overline(e)_(pi(k)) overline(A):K). $
  <eq:frobenius-right-top-socle-dimension>
  From what has been proved, we have
  $
    (overline(A) overline(e)_k:K)
    = (overline(A) overline(e)_k:D)_r (D:K)
    = f(k)(overline(e)_k overline(A) overline(e)_k:K),
  $
  whereas
  $
    (overline(e)_(pi(k)) overline(A):K)
    = (overline(e)_(pi(k)) overline(A):D')_l (D':K)
    = f(pi(k))(overline(e)_(pi(k)) overline(A) overline(e)_(pi(k)):K).
  $
  Using @eq:frobenius-right-top-socle-dimension,
  @eq:frobenius-left-top-socle-dimension, and
  @eq:frobenius-permuted-division-dimensions, we obtain
  $ f(k) = f(pi(k)), $
  and Theorem @th:frobenius-algebra-characterizations is completely proved.
]

An example of a quasi-Frobenius algebra which is not a Frobenius algebra has
been given by Nakayama [@bib:Nakayama1939, I].

We proceed now to derive some #idx(
  "Multiplicity relations for Frobenius algebras",
)multiplicity relations for Frobenius algebras. We shall use the results in the
last part of §@sec:principal-indecomposable-modules, and as in
§@sec:principal-indecomposable-modules, we first treat the case in which the
base field is a splitting field. We require a preliminary lemma.

#lemma[
  Let $overline(A)$ be a semi-simple algebra over an arbitrary field $K$, and
  let $overline(e)$ be a primitive idempotent in $overline(A)$. Then
  $(overline(A) overline(e):K) = (overline(e) overline(A):K)$.
]<lem:semisimple-left-right-ideal-dimensions>

#proof[
  Let $overline(A) overline(e)$ belong to a simple component $overline(B)$ of
  $overline(A)$. Then $overline(B)$ is a direct sum of a certain number $d$ of
  copies of $overline(A) overline(e)$. From the structure of $overline(B)$ (see
  §@sec:the-structure-of-simple-rings), we know that $overline(B)$ is also the
  direct sum of $d$ copies of $overline(e) overline(A)$. Therefore
  $d(overline(A) overline(e):K) = d(overline(e) overline(A):K)$, and the lemma
  is proved.
]

We shall say that an indecomposable $A$-module $V$ appears $u$ times as a
component of a module $M$ if in a decomposition of $M$ as a direct sum of
indecomposable modules, exactly $u$ of the components are isomorphic to $V$.

#theorem[
  Let $A$ be a Frobenius algebra over a field $K$, and suppose $K$ is a
  splitting field for $A$. Let $e$ be a primitive idempotent in $A$, and
  $N = rad A$. Then the number of times that $(A e)/(N e)$ appears as a
  composition factor of $lmodule(A, A)$ is exactly $u = (A e:K)$, whereas the
  number of times $A e$ appears as a component of $lmodule(A, A)$ is
  $d = ((A e)/(N e):K)$.
]<th:frobenius-split-multiplicity>
#idx(
  "Frobenius algebras",
  "multiplicity relations for",
  target: [@th:frobenius-split-multiplicity],
)

#proof[
  By Theorem @th:split-composition-factor-idempotent-multiplicity, the number of
  composition factors of $lmodule(A, A)$ which are isomorphic to $(A e)/(N e)$
  is equal to $(e A:K)$. Let $f$ be an associative non-degenerate bilinear form
  on $A$. Suppose $x in A e$ has the property that $f(x,e A) = 0$. Then we have
  $f(x e,A) = f(x,A) = 0$, #source(431)and $x = 0$. Similarly, $f(A e,y) = 0$
  implies $y = 0$ for all $y in e A$. We have proved that $A e$ and $e A$ are
  dual vector spaces with respect to $f$, and it follows that
  $(A e:K) = (e A:K)$. This completes the proof of the first statement.

  For the second statement, let
  $ A = A e_1 ⊕ dots ⊕ A e_n $
  <eq:frobenius-principal-indecomposable-decomposition>
  be a decomposition of $A$ into principal indecomposable modules. Letting
  $overline(x)$ denote the image of $x in A$ under the natural mapping of
  $A -> overline(A) = A/N$, we have corresponding to
  @eq:frobenius-principal-indecomposable-decomposition the decomposition
  $
    overline(A) = overline(A) overline(e)_1 ⊕ dots
    ⊕ overline(A) overline(e)_n,
  $
  <eq:frobenius-semisimple-quotient-decomposition>
  where the ${overline(A) overline(e)_i}$ are minimal left ideals in
  $overline(A)$. By Theorem @th:principal-indecomposable-simple-top,
  $overline(A) overline(e)_i ≅ overline(A) overline(e)_j$ if and only if
  $A e_i ≅ A e_j$. Since $K$ is a splitting field for $A$, the number of times
  $overline(A) overline(e)_i$ appears in $lmodule(overline(A), overline(A))$ is
  $(overline(e)_i overline(A):K)$, by
  @th:split-composition-factor-idempotent-multiplicity; by Lemma
  @lem:semisimple-left-right-ideal-dimensions, we have
  $
    (overline(e)_i overline(A):K)
    = (overline(A) overline(e)_i:K) = ((A e_i)/(N e_i):K).
  $
  Combining our remarks, we have proved that $A e_i$ appears exactly
  $((A e_i)/(N e_i):K)$ times as a component of $lmodule(A, A)$, and the theorem
  is proved.
]

Finally, we state the general multiplicity theorem for Frobenius algebras over
perfect fields.

#theorem[
  Let $A$ be a Frobenius algebra over a perfect field $K$, and let $e$ be a
  primitive idempotent in $A$. Let
  $
    c = (Hom_A lr(((A e)/(N e),(A e)/(N e))):K),
    d = ((A e)/(N e):K), "and" u = (A e:K).
  $
  Then $(A e)/(N e)$ appears exactly $u/c$ times as a composition factor of
  $lmodule(A, A)$, and $A e$ appears $d/c$ times as a component of
  $lmodule(A, A)$.
  #idx(
    "Multiplicity theorem for Frobenius algebras over perfect fields",
    target: [@th:frobenius-perfect-multiplicity],
  )
]<th:frobenius-perfect-multiplicity>
#idx(
  "Frobenius algebras",
  "multiplicity relations for",
  target: [@th:frobenius-perfect-multiplicity],
)
#idx(
  "Frobenius algebras over perfect fields",
  "general multiplicity theorem for",
  target: [@th:frobenius-perfect-multiplicity],
)

The proof is the same as that of Theorem @th:frobenius-split-multiplicity,
except that Theorem @th:perfect-field-composition-factor-multiplicity has to be
used in place of Theorem @th:split-composition-factor-idempotent-multiplicity.
The reader may complete the proof of Theorem @th:frobenius-perfect-multiplicity
as an exercise.

Further results on Frobenius algebras, including a generalization of the #idx(
  "Orthogonality relations for Frobenius algebras",
)#idx(
  "Frobenius algebras",
  "generalization of the orthogonality relations",
)orthogonality relations given in §@sec:orthogonality-relations, may be found in
Nesbitt and Thrall [@bib:Nesbitt1946], Brauer [@bib:Brauer1945a], Osima
[@bib:Osima1952b], [@bib:Osima1953a], and Nakayama [@bib:Nakayama1939, I].

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Prove that, if $f$ is a bilinear form on a vector space $V$ such that
  $f(V,y) = 0$ implies $y = 0$, then also $f(x,V) = 0$ implies $x = 0$.
]<exc:bilinear-one-sided-nondegeneracy>

#exercise[
  Let $A$ be a finite-dimensional algebra, and let $a_R: x arrow.r x a$ denote
  right multiplication by the element $a$. Let $a_R^*$ be the linear
  transformation of $A^*$ given by
  #source(432)
  $ (a_R^* phi)(x) = phi(a_R x), quad x in A, phi in A^*. $
  Prove that $a arrow.r a_R^*$ is the second regular representation of $A$.
]<exc:second-regular-representation-transpose>

#exercise[
  Prove that every semi-simple algebra over a field is a Frobenius algebra.
  #hint[@exc:semisimple-algebra-frobenius][
    Use @case:frobenius-algebra-annihilator-dimensions of Theorem
    @th:frobenius-algebra-characterizations, and Lemma
    @lem:semisimple-left-right-ideal-dimensions.
  ]<hint:semisimple-algebra-frobenius>
]<exc:semisimple-algebra-frobenius>

#exercise[
  (Jacobson.) Let $A$ and $B$ be Frobenius algebras over $K$, and let $phi$ and
  $psi$ be linear functions on $A$ and $B$ whose kernels contain no right or
  left ideals different from zero. Show that there exists a linear function
  $lambda$ on $A ⊗_K B$ such that
  $ lambda(a ⊗ b) = phi(a) psi(b), quad a in A, b in B. $
  Prove that the kernel of $lambda$ contains no right or left ideals different
  from zero, and that $A ⊗_K B$ is a Frobenius algebra.
]<exc:tensor-product-frobenius-algebras>
