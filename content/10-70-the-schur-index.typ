#import "main-defs.typ": *
#import "statements.typ": *

== The Schur Index <sec:the-schur-index>

#idx("Schur index", target: [@sec:the-schur-index])
We shall apply the results of the last two sections to study the behavior of an
irreducible representation of a finite group under #source(476)extension of the
base field.

Throughout this section, $k$ denotes always a _perfect field_, that is, a field
such that every extension field $E$ for which $(E: k)$ is finite, is separable
over $k$. In particular, $k$ is perfect if (a) $k$ has characteristic zero or
(b) $k$ is a finite field.

Let $G$ be a finite group. By a $k$-_representation_ of $G$, we mean a
representation of $G$ afforded by a left $k G$-module. In other words, a
$k$-representation $bold(T)$ of $G$ is a homomorphism $bold(T): G arrow "GL"(M)$
where $M$ is a vector space over $k$. We shall use the notation
$"env" (bold(T))$ to denote the _enveloping algebra_ of $bold(T)$, that is, the
smallest subalgebra of $Hom_k lr((M, M))$ containing the linear transformations
$lr({bold(T)(g), g in G})$. Then $"env" (bold(T))$ consists of all linear
combinations $sum_g alpha_g bold(T)(g)$, $alpha_g in k$. Similarly, for a matrix
representation $bold(T)$, $"env" (bold(T))$ denotes the algebra of matrices
consisting of all sums $sum alpha_g bold(T)(g)$, $alpha_g in k$.
#idx("Enveloping algebra")

As we have seen in Chapter~@ch:semi-simple-rings-and-group-algebras,
$"env" (bold(T))$ can be studied also in terms of $k G$-modules. Let $M$ be a
left $k G$-module, and for each $a in k G$, let $a_L$ denote the linear
transformation
$ a_L: m arrow a m, quad m in M. $
Then
$ A = (k G)_L = lr({a_L: a in k G}) $
is an algebra over $k$ such that $M$ is a faithful left $A$-module. If $bold(T)$
is the representation afforded by $M$, then $"env" (bold(T)) = (k G)_L$. The
$k G$-submodules of $M$ are identical with the $(k G)_L$-submodules of $M$. In
particular, if $M$ is a completely reducible $k G$-module, then $M$ is a
completely reducible $(k G)_L$-module, and in this case $(k G)_L$ is a
semi-simple algebra.

Now let $M$ be a left $k G$-module, and let $E$ be an extension field of $k$.
Then we set
$ M^E = M ⊗_k E, quad A^E = A ⊗_k E. $
We note that $M^E$ is a left $E G$-module, and it is easily proved that
$ (E G)_L ≅ A^E = (k G)_L^E, $<eq:enveloping-algebra-scalar-extension>
Because of @eq:enveloping-algebra-scalar-extension, we shall usually identify
$(E G)_L$ with $(k G)_L^E$, and regard $(k G)_L$ as a $k$-subalgebra of
$(E G)_L$.

#definition[
  Let $bold(U): G arrow "GL"(n, K)$ be a matrix representation of $G$. We say
  that $bold(U)$ is _realizable in a subfield_ $k$ of $K$ if there exists a
  matrix representation $bold(T): G arrow "GL"(n, k)$ such that $bold(U)$ and
  $bold(T)$ are $K$-equivalent representations. In module terminology, let
  #source(477)$bold(U)$ be afforded by a $K G$-module $M$. Then $bold(U)$ is
  realizable in $k$ if and only if there exists a $k G$-module $N$ such that
  $M ≅ N^K$ as left $K G$-modules.
  #idx(
    "Realizable in a subfield",
    target: [@def:representation-realizable-subfield],
  )
]<def:representation-realizable-subfield>

We can characterize splitting fields in terms of the concept of realizability as
follows:

#theorem[
  Let $K^*$ denote an algebraically closed field. A subfield $k$ of $K^*$ is a
  splitting field for $G$ if and only if every irreducible $K^*$-representation
  is realizable in $k$.
]<th:splitting-field-irreducible-realizability>

#proof[
  First let $k$ be a splitting field for $G$, and let $lr({V_1, dots, V_r})$ be
  a full set of non-isomorphic irreducible $k G$-modules. By
  Theorem~@th:splitting-field-extension, $lr({V_1^(K^*), dots, V_r^(K^*)})$ is a
  full set of non-isomorphic irreducible $K^* G$-modules, and we have proved
  that every irreducible $K^*$-representation is realizable in $k$.

  Conversely, suppose $lr({V_1, dots, V_r})$ are irreducible $k G$-modules such
  that $lr({V_1^(K^*), dots, V_r^(K^*)})$ are a full set of non-isomorphic
  irreducible $K^* G$-modules. Then no two of the $lr({V_i})$ are
  $k G$-isomorphic, and by
  Corollary~@cor:algebraic-closure-absolute-irreducibility, the $lr({V_i})$ are
  all absolutely irreducible. Let
  $ S = k G slash rad k G = B_1 ⊕ dots ⊕ B_s $
  be the two-sided decomposition of the semi-simple algebra $S$. By the argument
  in the proof of Theorem~@th:perfect-field-finite-splitting-extension,
  $S^(K^*)$ is semi-simple, and we have
  $ S^(K^*) ≅ K^* G slash rad K^* G ≅ B_1^(K^*) ⊕ dots ⊕ B_s^(K^*) $
  where the $lr({B_i^(K^*)})$ are two-sided ideals in $S^(K^*)$. Since $S^(K^*)$
  has exactly $r$ non-isomorphic irreducible modules, the results of
  §~@sec:semi-simple-rings-and-completely-reducible-modules imply that $s <= r$,
  and hence the number of irreducible $S$-modules is exactly $r$. Therefore
  $lr({V_1, dots, V_r})$ form a full set of non-isomorphic irreducible
  $S$-modules, and all are absolutely irreducible. This proves that $k$ is a
  splitting field for $G$, and the proof of the theorem is completed.
]

Suppose now that $E$ is an arbitrary extension field of $k$, and let $bold(U)$
be an $E$-representation of $G$. Let $zeta$ be the character of $bold(U)$; then
by definition,
$ zeta(g) = tr bold(U)(g), quad g in G. $
We shall denote by $k(zeta)$ the extension field of $k$ generated by the
elements $lr({zeta(g), g in G})$. Then $k(zeta)$ is a finite algebraic extension
field of $k$, since each $zeta(g)$ is a sum of roots of unity. Moreover,
$k(zeta) = k$ if $bold(U)$ is realizable in $k$. Now we come to the main idea of
this section.

#definition[
  #source(478)Let $K^*$ be the algebraic closure of $k$, let $bold(U)$ be an
  irreducible $K^*$-representation of $G$, and let $zeta$ be the character of
  $bold(U)$. The _Schur index of_ $bold(U)$ _with respect to_ $k$ is defined by
  $ m_k lr((bold(U))) = min (F: k(zeta)) $
  where the minimum is taken over all extension fields $F$ of $k(zeta)$ such
  that $bold(U)$ is realizable in $F$. We shall also write
  $m_k lr((zeta)) = m_k lr((bold(U)))$, so that we may speak of the _Schur
  index_ of the $K^*$-_character_ $zeta$.
  #idx(
    "Schur index of $U$ with respect to $k$",
    "definition of",
    target: [@def:representation-schur-index],
  )
]<def:representation-schur-index>

First, we note that, if $bold(U)$ is realizable in $F$, then automatically
$F supset k(zeta)$. The Schur index is thus either a non-negative integer or
$+infinity$, which measures how close $bold(U)$ comes to being realizable in
$k(zeta)$. Our first main result asserts that $m_k lr((bold(U)))$ is always
finite, and gives one of the two main characterizations of $m_k lr((bold(U)))$
which we shall obtain.

Before proceeding with this theorem, we prove some lemmas. In the first lemma
and subsequently in this section, we shall denote by $m bold(U)$ the direct sum
of $m$ copies of a given representation $bold(U)$ of $G$.

It is also appropriate at this time to explain that in this section the results
of Chapter~@ch:semi-simple-rings-and-group-algebras and the first part of this
chapter will be applied to enveloping algebras of representations of $G$ rather
than to the group algebras themselves. The reason for this is that the theory of
the Schur index involves only simple and semi-simple algebras, even though we
consider representations in a field $k$ such that the group algebra $k G$ is not
semi-simple.

#lemma[
  Let $bold(T)$ be an irreducible $K$-representation of $G$ for some field $K$,
  and let $A = "env" (bold(T))$. We have
  #case-list(
    numbering: "(i)",
    [#case[
      $A ≅ D_n$, for some $n$ and some division algebra $D$ whose center
      contains $K$.
    ]<case:irreducible-envelope-simple>],
    [#case[
      If the center of $D$ coincides with $K$ and if $D$ has index
      $m = sqrt((D: K))$, then for any splitting field $F$ for $D$ we have
      $ A ⊗_K F ≅ F_(m n). $
    ]<case:central-envelope-splitting-size>],
    [#case[
      Keeping the hypothesis of @case:central-envelope-splitting-size, let
      $bold(U)$ be an irreducible $F$-representation of $G$ afforded by a
      minimal left ideal in $A ⊗_K F$. Then $bold(U)$ is absolutely irreducible,
      and we have
      $ bold(T)^F ∼ m bold(U), $
      (equivalence of $F$-representations), which shows that $m bold(U)$ is
      realizable in $K$. Moreover, for $m'$ a positive integer, $m' bold(U)$ is
      realizable in $K$ if and only if $m divides m'$.
    ]<case:central-envelope-realizable-multiples>],
  )
]<lem:central-envelope-splitting-multiplicity>

#proof[
  #source(479)The algebra $A$ has a faithful irreducible representation; hence
  $A$ is a simple algebra over $K$, and the first assertion follows from
  Theorem~@th:wedderburn-simple-ring.

  For the second assertion, let $F$ be a splitting field for $D$; this means
  that $F supset K$, and $F ⊗_K D$ is a full matrix algebra over $F$. By
  @cor:matrix-algebra-splitting-field, we may therefore write
  $ A ⊗_K F ≅ F_t $
  for some positive integer $t$. But
  $ (A ⊗_K F: F) = (A: K) = (D_n: K) = n^2(D: K) = n^2 m^2, $
  whereas
  $ (F_t: F) = t^2. $
  This shows that $t = m n$, and establishes the second assertion.

  Finally, let $bold(U)$ be the irreducible $F$-representation afforded by a
  minimal left ideal in $A ⊗_K F$. Since $A ⊗_K F$ is a full matrix algebra over
  $F$, it follows that $bold(U)$ is absolutely irreducible. Furthermore,
  $bold(U)$ is the only irreducible $F$-representation of $A ⊗_K F$. Since
  $bold(T)^F$ is an $F$-representation of $A ⊗_K F$, we have
  $bold(T)^F ∼ s bold(U)$ for some positive integer $s$. We wish to show that
  $s = m$. The representation $bold(T)$ is afforded by a minimal left ideal $I$
  in $A$, and since $A ≅ D_n$, we see that $A$ is isomorphic to the direct sum
  of $n$ copies of $I$. Hence $A^F = A ⊗_K F$ is a direct sum of $n$ copies of
  $I ⊗_K F$. On the other hand, the isomorphism $A^F ≅ F_(m n)$ shows that $A^F$
  is a direct sum of $m n$ minimal left ideals. Therefore $I ⊗_K F$ is a direct
  sum of $m$ minimal left ideals of $A^F$; that is, $bold(T)^F ∼ m bold(U)$.

  Clearly, if $m divides m'$, then $m' bold(U)$ is realizable in $K$. Suppose
  conversely that $m' bold(U)$ is realizable in $K$. Then
  $m' bold(U) ∼ bold(W)^F$ for some $K$-representation $bold(W)$ of $G$. Since
  $bold(T)(a) = 0$ implies $bold(U)(a) = 0$ and hence $bold(W)(a) = 0$ for all
  $a in K G$, $bold(W)$ is a representation of $A = "env" (bold(T))$, hence
  $bold(W)$ is $K$-equivalent to $r bold(T)$ for some $r$. Then
  $ m' bold(U) ∼ r bold(T)^F ∼ r m bold(U), $
  and $m' = r m$. This completes the proof of the lemma.
]

In the rest of this section, $(D)_n$ will denote a full matrix algebra over $D$,
whereas $D_i$ refers to the $i$th skewfield in a set of skewfields under
consideration.

In the next two lemmas, let $lr({M_1, dots, M_r})$ denote a full set of
non-isomorphic irreducible $K^* G$-modules where $K^*$ is the algebraic closure
of the field $k$. For each $i$, $1 <= i <= r$, let $M_i$ afford the
representation $bold(U)_i$ with character $zeta_i$. Let $z_i = (M_i: K^*)$, and
let $K_i = k(zeta_i)$ #source(480)for $1 <= i <= r$. Since $bold(U)_i$ is
absolutely irreducible, we have $"env" (bold(U)_i) = (K^*)_(z_i)$. Let
$ A_i = sum_(g in G) K_i bold(U)_i lr((g)), $
<eq:character-field-envelope>
Then $A_i$ is a $K_i$-subalgebra of $"env" (bold(U)_i)$. We prove that if
$z_i != 0$ in $K$, then $A_i$ is simple, and
$ "env" (bold(U)_i) = A_i ⊗_(K_i) K^*. $
<eq:character-field-envelope-scalar-extension>
Since $A_i K^* = "env" (bold(U)_i)$, $A_i$ is semi-simple. By
@lem:character-field-envelope-center below, $A_i$ is central simple. By
@th:central-simple-scalar-extension $A_i ⊗_(K_i) K^*$ is simple, and since
$"env" (bold(U)_i) = A_i K^*$ is a homomorphic image of $A_i ⊗_(K_i) K^*$, we
have @eq:character-field-envelope-scalar-extension. Finally
$ A_i ≅ (D_i)_(n_i) $
where $D_i$ is a division algebra over $k$ whose center contains $K_i$.

#lemma[
  If either $"char" k = 0$ or $"char" k ∤ z_i$, the center of $A_i$ is identical
  with $K_i I^((z_i))$.
]<lem:character-field-envelope-center>

#proof[
  Let $gamma$ belong to the center of $A_i$. Since
  $A_i K^* = "env" (bold(U)_i)$, $gamma$ belongs also to the center of
  $"env" (bold(U)_i)$. Therefore from @eq:character-field-envelope, we have
  $ gamma = sum_(g in G) xi_g bold(U)_i lr((g)) = xi I^((z_i)) $
  <eq:character-field-central-scalar>
  for some $xi_g in K_i$ and $xi in K^*$, since the center of
  $"env" (bold(U)_i)$ is $K^* I^((z_i))$. Taking traces in
  @eq:character-field-central-scalar, we obtain
  $ sum_(g in G) xi_g zeta_i lr((g)) = xi dot z_i. $
  Therefore, since $z_i != 0$ in $K_i$ by hypothesis, we have $xi in K_i$, and
  @eq:character-field-central-scalar asserts $gamma in K_i I^((z_i))$. This
  completes the proof of the lemma.
]

#corollary[
  Let $z_i != 0$ in $k$. Then
  $ z_i = m_i n_i $
  where $m_i = sqrt((D_i: K_i))$ and $A_i = (D_i)_(n_i)$.
]<cor:schur-index-degree-factorization>

#proof[
  We have by @eq:character-field-envelope-scalar-extension,
  $ A_i ⊗_(K_i) K^* = "env" (bold(U)_i) = (K^*)_(z_i). $
  On the other hand, $K^*$ is a splitting field for $D_i$, and
  $(D_i: K_i) = m_i^2$. Since $K_i$ is the center of $D_i$ by
  Lemma~@lem:character-field-envelope-center, we have
  $ A_i ⊗_(K_i) K^* ≅ (D_i)_(n_i) ⊗_(K_i) K^* ≅ (K^*)_(m_i n_i), $
  by Lemma~@lem:central-envelope-splitting-multiplicity, and the corollary is
  proved.
]

#lemma[
  #source(481)Let $z_i != 0$ in $k$, and let $E$ be a finite algebraic extension
  field of $k$. Then $bold(U)_i$ is realizable in $E$ if and only if $E$ is a
  splitting field for $D_i$.
]<lem:realizability-division-algebra-splitting>

#proof[
  We may assume that $K^* supset E supset K_i$. By
  Lemma~@lem:character-field-envelope-center and
  Theorem~@th:central-simple-scalar-extension, the algebra
  $ B_i = A_i ⊗_(K_i) E $
  is a simple algebra with center $E$. Therefore there exists a division algebra
  $L_i$ with center $E$ such that for some $s$,
  $ B_i ≅ (L_i)_s ≅ L_i ⊗_E (E)_s. $
  Let $e_i = sqrt((L_i: E))$. Since $B_i ⊗_E K^* ≅ A_i ⊗_(K_i) K^*$, we see that
  $bold(U)_i$ is afforded by a minimal left ideal in $B_i ⊗_E K^*$. Hence by
  @lem:central-envelope-splitting-multiplicity, $e_i bold(U)_i$ is realizable in
  $E$, and $e_i$ is minimal with this property. Then $bold(U)_i$ is realizable
  in $E$ if and only if $L_i = E$, that is, if and only if
  $A_i ⊗_(K_i) E ≅ (E)_s$. The result now follows from
  @cor:matrix-algebra-splitting-field.
]

Now we come to our first main result.

#theorem[
  Let $bold(U)_i$ be an irreducible $K^*$-representation of $G$ with character
  $zeta_i$, and assume that $z_i != 0$ in $K^*$.
  #case-list(
    numbering: "(i)",
    [#case[
      There exists a finite algebraic extension field $F_i$ of $k$ in which
      $bold(U)_i$ is realizable such that
      $ (F_i: k(zeta_i)) = m_k lr((bold(U)_i)). $
    ]<case:schur-index-attained>],
    [#case[
      For any finite algebraic extension $F$ of $k$ in which $bold(U)_i$ is
      realizable, we have
      $ m_k lr((bold(U)_i)) divides (F: k(zeta_i)). $
    ]<case:schur-index-divides-realization-degree>],
    [#case[
      $m_k lr((bold(U)_i))$ is the minimal value of $m$ such that $m bold(U)_i$
      is realizable in $K_i = k(zeta_i)$.
    ]<case:schur-index-realizable-multiple>],
    [#case[
      $m_k lr((bold(U)_i)) divides deg bold(U)_i$.
    ]<case:schur-index-divides-character-degree>],
  )
]<th:schur-index-realization-characterizations>

#proof[
  The first two statements of the theorem are immediate consequences of
  Lemma~@lem:realizability-division-algebra-splitting and the theory of
  splitting fields of division algebras [see in particular Theorems
  @th:maximal-subfield-splits-division-algebra and
  @th:division-index-divides-splitting-degree].

  For the third and fourth statements, we use
  Lemma~@lem:character-field-envelope-center to deduce that the center of
  $A_i = sum_g K_i bold(U)_i lr((g))$ is identical with $K_i$. If
  $m_i = sqrt((D_i: K_i))$, we know by
  Lemma~@lem:realizability-division-algebra-splitting and Theorems
  @th:maximal-subfield-splits-division-algebra and
  @th:division-index-divides-splitting-degree that
  $ m_i = sqrt((D_i: K_i)) = m_k lr((bold(U)_i)). $
  <eq:schur-index-division-algebra-index>
  By Lemma~@lem:central-envelope-splitting-multiplicity, we have statement
  @case:schur-index-realizable-multiple, whereas
  Corollary~@cor:schur-index-degree-factorization #source(482)combined with
  @eq:schur-index-division-algebra-index proves
  @case:schur-index-divides-character-degree. This completes the proof of the
  theorem.
]

The actual computation of the Schur index is usually a formidable task. We shall
give an example to show how the preceding theorem can be used to find the Schur
index in a simple case.

#illustration(numbered: false)[
  Let $G$ be the quaternion group of order $8$, consisting of the quaternions
  $lr({±1, ±i, ±j, ±k})$ satisfying the usual multiplication rules. By the
  results of §~@sec:applications-representations-of-metacyclic-groups, we can
  verify easily that $G$ has four one-dimensional linear characters in the
  complex field, and a unique two-dimensional irreducible complex character
  $chi$ such that
  $ chi(1) = -chi(-1) = 2, quad chi(i) = chi(j) = chi(k) = 0 $
  where $1, -1, i, j, k$ are representatives of the distinct conjugate classes
  of $G$. By @case:schur-index-divides-character-degree of
  Theorem~@th:schur-index-realization-characterizations, $m_Q lr((chi))$ is $1$
  or $2$, and we shall show that it is $2$. Suppose instead that
  $m_Q lr((chi)) = 1$. Then the two-dimensional irreducible matrix
  representation $bold(U)$ with character $chi$ is realizable in $Q$. For a
  suitable basis, we may assume that
  $
    bold(U)(1) = I^((2)), quad bold(U)(-1) = -I^((2)), quad
    bold(U)(i) = mat(0, 1; -1, 0).
  $
  From $i j = -j i$ we have
  $ bold(U)(j) = mat(a, b; b, -a); $
  then $j^2 = -1$ implies that $a^2 + b^2 = -1$, which is impossible for
  rational numbers $a$ and $b$. Therefore $bold(U)$ is not realizable in $Q$,
  and $m_Q lr((chi)) = 2$, as we wished to prove.
  #idx(
    "Schur index",
    "computation of",
    target: [@exm:quaternion-rational-schur-index],
  )
]<exm:quaternion-rational-schur-index>

Theorem~@th:schur-index-realization-characterizations approaches the Schur index
by “looking down” from an irreducible $K^*$-representation to view the fields in
which it is realizable. The next result gives another characterization of the
Schur index obtained by “looking up” to see the way an irreducible
$k$-representation splits into absolutely irreducible components under extension
of the base field.

We begin by noting that, by Theorems @th:group-algebra-number-splitting-field
and @th:perfect-field-finite-splitting-extension, we can find a finite algebraic
extension field $E$ of $k$ which is a splitting field for $G$, and that, by
@th:splitting-field-extension, we may assume that $E$ is a normal separable
extension of $k$. Let $G_(E slash k)$ be the Galois group of $E$ over $k$; then
an element $lambda in E$ is in $k$ if and only if $lambda^sigma = lambda$ for
all $sigma in G_(E slash k)$.

Now let $lr({bold(U)_1, dots, bold(U)_r})$ denote a full set of non-isomorphic
irreducible $E$-representations of $G$. Then the $lr({bold(U)_i})$ are
absolutely irreducible, and we define $zeta_i$, $K_i = k(zeta_i)$, $z_i$, $A_i$,
$D_i$, etc., as in the discussion #source(483)preceding
Lemma~@lem:character-field-envelope-center. The automorphisms
$sigma in G_(E slash k)$ permute the $lr({bold(U)_i})$ in the following way: For
each $g in G$, let $bold(U)_i^sigma lr((g))$ denote the matrix obtained by
letting $sigma$ act on all the coefficients of $bold(U)_i lr((g))$. Then it is
clear that $bold(U)_i^sigma$ is an absolutely irreducible matrix representation
of $G$, and it is therefore equivalent to one of the representations
$bold(U)_j$, $1 <= j <= r$. If $zeta_i$ is the character of $bold(U)_i$, then
$zeta_i^sigma$ is the character of $bold(U)_i^sigma$, and, since the
$lr({bold(U)_i})$ are absolutely irreducible,
Theorem~@th:absolutely-irreducible-character-determines-module implies that
$bold(U)_i$ and $bold(U)_i^sigma$ are equivalent if and only if
$zeta_i = zeta_i^sigma$. The representation $bold(U)_i^sigma$,
$sigma in G_(E slash k)$, is called a _conjugate representation_ of $bold(U)_i$.
#idx("Conjugate representation")

Our main objective is to study the decomposition of a representation
$bold(T)^E$, where $bold(T)$ is an irreducible $k$-representation of $G$. Let
$M$ be an irreducible $k G$-module which affords the representation $bold(T)$,
and let $A = (k G)_L$. Then $A$ is a simple subalgebra of $Hom_k lr((M, M))$.
Since $E$ is separable over $k$,
Corollary~@cor:separable-extension-group-module-reducibility implies that $M^E$
is a completely reducible $E G$-module. Then as we have shown, $A^E = (E G)_L$,
and $A^E$ is a semi-simple subalgebra of $Hom_E lr((M^E, M^E))$. Finally we note
that the matrix representation $bold(T)^E$ is afforded by the module $M^E$.

Let $lr({epsilon_1, dots, epsilon_t})$ be the central primitive idempotents in
$A^E$. Then
$ A^E = epsilon_1 A^E ⊕ dots ⊕ epsilon_t A^E $
where each $epsilon_i A^E$ is a simple component of $A^E$. Corresponding to this
decomposition of $A^E$, we have
$ M^E = epsilon_1 M^E ⊕ dots ⊕ epsilon_t M^E. $
Each submodule $epsilon_i M^E$ contains only irreducible submodules belonging to
the component $epsilon_i A^E$ of $A^E$. Therefore we may express each
$epsilon_i M^E$, $1 <= i <= t$, as a direct sum
$ epsilon_i M^E = M_(i 1) ⊕ dots ⊕ M_(i,d(i)) $
where the $M_(i j)$, $j = 1, 2, dots, d(i)$, are absolutely irreducible
isomorphic $E G$-modules. We may assume the $lr({bold(U)_i})$ so ordered that
$bold(U)_i$ is the representation of $G$ afforded by any module
$M_(i j) subset epsilon_i M^E$, $1 <= j <= d(i)$. If $bold(T)$ is a matrix
representation afforded by $M$, we have
$ bold(T)^E ∼ d(1) bold(U)_1 ∔ dots ∔ d(t) bold(U)_t. $
<eq:irreducible-scalar-extension-components>

Our second main result on the Schur index can be stated as follows.

#theorem[
  Let $bold(T)$ be an irreducible $k$-representation of $G$, and let $E$ be a
  splitting field for $G$ which is a finite normal extension #source(484)of $k$.
  Then $bold(T)^E$ is completely reducible, and the components $lr({bold(U)_i})$
  of $bold(T)^E$ [see @eq:irreducible-scalar-extension-components] are
  conjugates of each other. The number of different conjugates in
  @eq:irreducible-scalar-extension-components is exactly $(k(zeta_1): k)$ where
  $zeta_1$ is the character of $bold(U)_1$. Finally, if $k$ has characteristic
  zero, we have $d(1) = dots = d(t) = m_k lr((bold(U)_1))$ in
  @eq:irreducible-scalar-extension-components.
]<th:schur-index-galois-components>

#proof[
  Let $sigma in G_(E slash k)$. Then by the results of §~@sec:tensor-products,
  $
    S_sigma: sum e_j ⊗ m_j arrow sum e_j^sigma ⊗ m_j,
    quad e_j in E, m_j in M,
  $
  is a $k$-automorphism of $M^E$, and
  $
    sum e_j ⊗ a_j arrow sigma lr((sum e_j ⊗ a_j)) arrow
    sum e_j^sigma ⊗ a_j, quad e_j in E, a_j in A,
  $
  is an automorphism of the algebra $A^E$. Some basic properties of these
  mappings are as follows.

  #claim[
    If $u in A^E$, and if $sigma(u) = u$ for all $sigma in G_(E slash k)$, then
    $u in A$.
  ]<prop:galois-fixed-scalar-algebra>

  $
    sigma(u) S_sigma x = S_sigma lr((u x)), quad
    u in A^E, sigma in G_(E slash k), x in M^E.
  $
  <eq:galois-semilinear-action>

  #claim[
    If $V$ is an irreducible $E G$-submodule of $M^E$ which affords the
    representation $bold(U)_i$, then $S_sigma V$ affords the representation
    $bold(U)_i^sigma$.
  ]<prop:galois-semilinear-conjugate-module>

  The proofs of the results from @prop:galois-fixed-scalar-algebra through
  @prop:galois-semilinear-conjugate-module are left as exercises.

  Now we are ready to prove the theorem. For any $sigma in G_(E slash k)$,
  $sigma(epsilon_1)$ is again a central primitive idempotent of $A^E$ and
  therefore coincides with some $epsilon_j$ for $1 <= j <= t$. If
  $epsilon_1, epsilon_2, dots, epsilon_s$ are the different conjugates
  $sigma(epsilon_1)$ of $epsilon_1$, then
  $ f = epsilon_1 + dots + epsilon_s $
  has the property that $sigma(f) = f$ for all $sigma in G_(E slash k)$.
  Therefore by @prop:galois-fixed-scalar-algebra, $f$ is a central idempotent in
  $A$, and since $A$ is simple, we have $f = 1$. Therefore $s = t$, and all the
  $lr({epsilon_i})$ in $A^E$ are conjugates of $epsilon_1$.

  Next let $M_(i 1)$ be an irreducible $E G$-submodule of $epsilon_i M^E$. Then
  for any $sigma in G_(E slash k)$, we have by
  @eq:galois-semilinear-action
  $
    S_sigma M_(i 1) = S_sigma epsilon_i M_(i 1)
    = sigma(epsilon_i) S_sigma M_(i 1).
  $
  If $bold(U)_i$ is the representation afforded by $M_(i 1)$, it follows by
  @prop:galois-semilinear-conjugate-module that $S_sigma M_(i 1)$ affords the
  representation $bold(U)_i^sigma$, and the above relation shows that
  $S_sigma M_(i 1) subset sigma(epsilon_i) M^E$. In other words, if $bold(U)_j$
  is the representation of $G$ associated with $sigma(epsilon_i)$, we have shown
  that $bold(U)_j$ is equivalent to $bold(U)_i^sigma$. Since all
  $lr({epsilon_i})$ are conjugates of $epsilon_1$, these remarks show that if
  $epsilon_i = sigma(epsilon_1)$, then $bold(U)_i ∼ bold(U)_1^sigma$, and all
  the $lr({bold(U)_i})$ appearing in @eq:irreducible-scalar-extension-components
  are conjugate representations.

  We have shown that $epsilon_i = sigma(epsilon_1)$ implies
  $bold(U)_i ∼ bold(U)_1^sigma$, and hence #source(485)$zeta_i = zeta_1^sigma$.
  Conversely, suppose $zeta_i = zeta_1^sigma$ for some $i$, $1 <= i <= t$. Then
  by Theorem~@th:absolutely-irreducible-character-determines-module, we have
  $bold(U)_i ∼ bold(U)_1^sigma$, and we wish to prove that
  $epsilon_i = epsilon_1^sigma$. If $bold(U)_1$ is afforded by the module
  $M_(1 1)$, then $bold(U)_1^sigma$ is afforded by the module $S_sigma M_(1 1)$,
  and since $bold(U)_1^sigma ∼ bold(U)_i$, we have
  $epsilon_i S_sigma M_(1 1) != 0$. Therefore, by @eq:galois-semilinear-action
  $
    epsilon_i S_sigma M_(1 1) = epsilon_i S_sigma epsilon_1 M_(1 1)
    = epsilon_i sigma(epsilon_1) S_sigma M_(1 1) != 0,
  $
  and $epsilon_i sigma(epsilon_1) != 0$. This shows that
  $epsilon_i = sigma(epsilon_1)$, and we have proved

  #claim[
    For any $sigma in G_(E slash k)$, $epsilon_i = sigma(epsilon_1)$ if and only
    if $zeta_i = zeta_1^sigma$.
  ]<prop:galois-idempotent-character-correspondence>

  Now let $H$ be the subgroup of $G_(E slash k)$ consisting of all
  $sigma in G_(E slash k)$ such that $sigma(epsilon_1) = epsilon_1$. Then the
  number of distinct conjugates $t$ in
  @eq:irreducible-scalar-extension-components is the index $[G_(E slash k): H]$.
  By @prop:galois-idempotent-character-correspondence, $sigma in H$ if and only
  if $sigma$ leaves fixed every element of $k(zeta_1)$. Therefore, by Galois
  theory, the number of conjugates of $bold(U)_1$ in
  @eq:irreducible-scalar-extension-components is
  $ [G_(E slash k): H] = (k(zeta_1): k), $
  and the first two assertions of the theorem are proved.

  Finally, let $k$ be a field of characteristic zero, and let $K_i = k(zeta_i)$,
  $1 <= i <= t$. Then for each $i$, $1 <= i <= t$, $A^(K_i)$ is a semi-simple
  subalgebra of $A^E$. Let $sigma_1 = 1, sigma_2, dots, sigma_t$ be distinct
  left coset representatives of $H$ in $G_(E slash k)$; then we may assume that
  $epsilon_i = sigma_i lr((epsilon_1))$, $1 <= i <= t$, and hence by
  @prop:galois-idempotent-character-correspondence, we have
  $K_i = sigma_i lr((K_1))$, $1 <= i <= t$. Since $sigma(epsilon_1) = epsilon_1$
  for all $sigma in H$, $epsilon_1 in A^(K_1)$, and hence
  $epsilon_i = sigma_i lr((epsilon_1)) in A^(K_i)$, $1 <= i <= t$, and the
  automorphism $sigma_i$ carries $epsilon_1 A^(K_1)$ onto $epsilon_i A^(K_i)$.
  Let $f_1$ be a primitive idempotent in $epsilon_1 A^(K_1)$. Then
  $f_i = sigma_i lr((f_1))$ is a primitive idempotent in $epsilon_i A^(K_i)$.
  Let $f = sum_(i=1)^t f_i$. Then $sigma(f) = f$ for all
  $sigma in G_(E slash k)$ and $f in A$. Moreover the fact that
  $f_i epsilon_i = f_i$, where $epsilon_i$ is a central idempotent in $A^E$,
  implies that $f$ is an idempotent in $A$. If $f = f' + f''$, where $f'$ and
  $f''$ are orthogonal idempotents in $A$, then $f' = sum epsilon_i f'$,
  $f'' = sum epsilon_i f''$, and $epsilon_i f' = sigma_i lr((epsilon_1 f'))$,
  $epsilon_i f'' = sigma_i lr((epsilon_1 f''))$, $1 <= i <= t$. The fact that
  $f_1 = epsilon_1 f = epsilon_1 f' + epsilon_1 f''$ implies that either
  $epsilon_1 f'$ or $epsilon_1 f''$ coincides with $f_1$, since $f_1$ is a
  primitive idempotent in $epsilon_1 A^(K_1)$. Suppose $epsilon_1 f' = f_1$;
  then $epsilon_i f' = sigma_i f_1 = f_i$, and
  $f' = sum epsilon_i f' = sum f_i = f$. We have proved that $f = sum f_i$ is a
  primitive idempotent in $A$. Then $A f$ is a minimal left ideal in $A$ and
  affords the representation $bold(T)$. Moreover,
  $ A^E f = (A^(K_1) f_1)^E ⊕ dots ⊕ (A^(K_t) f_t)^E. $
  <eq:galois-primitive-ideal-scalar-extension>
  The argument of Lemma~@lem:character-field-envelope-center can be applied to
  show that $K_i epsilon_i$ is the center of $epsilon_i A^(K_i)$, $1 <= i <= t$,
  since $k$ has characteristic zero. Then
  Lemma~@lem:central-envelope-splitting-multiplicity implies that
  $(A^(K_i) f_i)^E$ affords the representation $m_k lr((bold(U)_i)) bold(U)_i$
  #source(486)for $1 <= i <= t$. Since $A^E f$ affords the representation
  $bold(T)^E$, we obtain from @eq:galois-primitive-ideal-scalar-extension the
  result that
  $
    bold(T)^E ∼ m_k lr((bold(U)_1)) bold(U)_1 ∔ dots
    ∔ m_k lr((bold(U)_t)) bold(U)_t,
  $
  and, comparing this with @eq:irreducible-scalar-extension-components, we have
  $m_k lr((bold(U)_i)) = d(i)$, $1 <= i <= t$. Finally, we note that the Schur
  indices of conjugate representations are equal, by the third statement of
  Theorem~@th:schur-index-realization-characterizations. This completes the
  proof of Theorem~@th:schur-index-galois-components.
]

We shall conclude this section with some important applications of Theorems
@th:schur-index-realization-characterizations and
@th:schur-index-galois-components. The first is the following corollary of
Theorem~@th:schur-index-galois-components, which has already been stated in
§~@sec:applications [see @prop:schur-index-composition-multiplicity], and is one
of the key results used in our proof that $Q(root(m, 1))$ is a splitting field
for $G$ if $m$ is the exponent of $G$.

#corollary[
  Let $F$ be a subfield of the complex field $K$, and let $M$ be an irreducible
  $K G$-module which affords the absolutely irreducible representation
  $bold(U)$. Then for any $F G$-module $W$, the multiplicity with which $M$
  occurs as a composition factor of $W^K$ is a multiple of $m_F lr((bold(U)))$.
]<cor:schur-index-composition-factor-multiplicity>

#proof[
  Let $W = W_1 ⊕ dots ⊕ W_s$ where the $lr({W_i})$ are irreducible
  $F G$-modules. Then
  $ W^K = W_1^K ⊕ dots ⊕ W_s^K. $
  Then $bold(U)$ is realizable in the splitting field $E$ of
  Theorem~@th:schur-index-galois-components, and by
  Theorem~@th:schur-index-galois-components, the multiplicity with which $M$
  occurs in each $W_i^K$ is a multiple of $m_F lr((bold(U)))$. This completes
  the proof of the corollary.
]

Because an important part of Theorem~@th:schur-index-galois-components is valid
for fields of characteristic $p > 0$, we are now able to prove a splitting field
theorem for characteristic $p$.

#lemma[
  Let $k$ be a finite field such that $k = k(zeta)$ for all characters $zeta$ of
  irreducible $K^*$-representations of $G$ where $K^*$ is the algebraic closure
  of $k$. Let $bold(T)$ be an irreducible $k$-representation of $G$. Then the
  center of the enveloping algebra $A$ of $bold(T)$ consists exactly of the
  elements $gamma dot I$, $gamma in k$.
]<lem:finite-character-field-envelope-center>

#proof[
  By the first part of Theorem~@th:schur-index-galois-components, we can find a
  suitable splitting field $E$ of $G$ such that
  $ bold(T)^E ∼ m_1 bold(U)_1 ∔ dots ∔ m_t bold(U)_t $
  where $bold(U)_1, dots, bold(U)_t$ are irreducible $E$-representations of $G$
  and are precisely the distinct conjugates of $bold(U)_1$. If $c$ belongs to
  the center #source(487)of $A$, we have by Schur's Lemma
  $
    c = m_1 gamma_1 bold(U)_1 lr((1)) ∔ dots ∔ m_t gamma_t bold(U)_t lr((1)),
    quad gamma_i in E,
  $
  where $gamma_1, dots, gamma_t$ are conjugates of $gamma_1$. Since $k$ contains
  the field $k(zeta_1)$, Theorem~@th:schur-index-galois-components implies that
  $t = 1$; hence $gamma_1$ coincides with all its conjugates and is an element
  of $k$. Then
  $
    c = gamma_1(m_1 bold(U)_1 lr((1)) ∔ dots ∔ m_t bold(U)_t lr((1)))
    = gamma_1 I, quad gamma_1 in k,
  $
  and the lemma is proved.
]

#theorem[
  Let $k$ be a finite field containing $k(zeta)$ for all irreducible
  $K^*$-characters $zeta$ of $G$. Then every irreducible $k$-representation
  $bold(T)$ of $G$ is absolutely irreducible.
]<th:finite-character-field-splitting>

#proof[
  Let $M$ be a left $k G$-module which affords $bold(T)$, and let $A = (k G)_L$.
  Since $k$ is a finite field, it follows that
  $ D = Hom_A lr((M, M)) $
  is a division algebra over $k$ containing a finite number of elements. By
  Wedderburn's Theorem~@th:finite-division-ring-commutative, $D$ is commutative.
  By the results of §~@sec:the-structure-of-simple-rings we have
  $ A = Hom_D lr((M, M)), $
  and it follows that $D$ is contained in the center of $A$. By
  Lemma~@lem:finite-character-field-envelope-center, we have $D = k dot I$; and
  hence by Theorem~@th:absolute-irreducibility-endomorphisms, $bold(T)$ is
  absolutely irreducible. This proves the theorem.
  #idx("Wedderburn's theorem")
  #idx("Schur's lemma")
]

#corollary[
  Let $m$ be the exponent of $G$, and let $k$ be the prime field of $p$ elements
  for some prime $p$. Then $k(root(m, 1))$ is a splitting field for $G$.
  #idx(
    "Splitting field theorem for characteristic $p$",
    "proof of",
    target: [@cor:prime-field-cyclotomic-splitting],
  )
]<cor:prime-field-cyclotomic-splitting>

#proof[
  For any absolutely irreducible $K^*$-character $zeta$ of $G$, we have
  $k(zeta) subset k(root(m, 1))$. Therefore, by
  Theorem~@th:finite-character-field-splitting, $k(root(m, 1))$ is a splitting
  field for $G$, and the corollary is proved.
]

Our final result in this section is an application by Solomon [@bib:Solomon1958;
@bib:Solomon1961] of the Witt-Berman induction theorem of
§~@sec:the-generalized-induction-theorem to prove a result of Brauer which shows
that the problem of computing Schur indices for a group $G$ may be reduced to
computing the Schur indices of certain solvable subgroups of $G$. We begin by
recalling some definitions and notations.
#idx("Witt-Bermann induction theorem")

Throughout the remainder of this section, $K$ denotes a subfield of the complex
field $Omega$. As in §~@sec:the-generalized-induction-theorem, let $epsilon$
denote a primitive $m$th root of $1$ for some positive integer $m$, and let
$I_m lr((K))$ denote the Galois group of the finite normal extension
$K(epsilon)$ over $K$. A subgroup $H$ #source(488)of $G$ is said to be a
$K$-_elementary subgroup at the prime_ $p$ if $H$ is a semi-direct product
$ H = [a] P $
where $[a]$ is a cyclic normal subgroup of $H$ of order $m$, $P$ a $p$-group for
a prime $p ∤ m$, and for each $x in P$ we have
$ x a x^(-1) = a^i $
where $epsilon arrow epsilon^i$ is an element of the Galois group $I_m lr((K))$.

We recall that a $K$-_character_ of $G$ is a character afforded by a left
$K G$-module. We say that a character $chi$ of $G$ _lies in_ $K$ if
$chi(g) in K$ for all $g in G$. Evidently every $K$-character of $G$ lies in
$K$, but the converse is not necessarily true, as our example of the quaternion
group given earlier in this section shows.

For two $Omega$-characters $chi$ and $psi$ of a group $H$, we let $(chi, psi)$
denote the inner product of $chi$ and $psi$ as defined in
Exercise~@exc:coordinate-function-expansion and in
§~@sec:introduction-induced-characters. If $chi$ is an irreducible character,
then $(chi, psi)$ is equal to the multiplicity of $chi$ in $psi$, i.e., the
number of times $chi$ appears when $psi$ is expressed as a sum of irreducible
characters.

#lemma[
  Let $chi$ be an irreducible $Omega$-character of $G$. Let $n$ be the exponent
  of $G$, $epsilon$ a primitive $n$th root of $1$, and $F$ a field such that
  $ K(chi) subset F subset K(epsilon), $
  where $(K(epsilon): F)$ is a power of $p$ for some prime $p$. Then there
  exists a subgroup $H$ of $G$ which is $F$-elementary at a prime $q$ (possibly
  $q != p$), and an irreducible $Omega$-character $xi$ of $H$ lying in $F$ such
  that
  $ p ∤ (chi bar H, xi). $
]<lem:elementary-subgroup-prime-to-p-multiplicity>

#proof[
  Let $p^e ∥ [G: 1]$, and write $[G: 1] = t_p p^e$. By the Witt-Berman induction
  theorem~@th:witt-berman-induced-characters, we have
  $ t_p = t_p zeta^((1)) = sum a_i phi_i^G, quad a_i in Z, $
  where $zeta^((1))$ is the $1$-character of $G$ and the $lr({phi_i})$ are
  $F$-characters of $F$-elementary subgroups $lr({H_i})$ of $G$ at various
  primes $lr({q_i})$. By Theorem~@th:induction-tensor-product, we have
  $ t_p chi = sum a_i phi_i^G chi = sum a_i (phi_i (chi bar H_i))^G. $
  <eq:elementary-induction-character-product>

  For a field $E$ such that $F subset E subset Omega$, we say that an
  isomorphism $sigma: E arrow Omega$ is an $F$-_isomorphism_ of $E$ into $Omega$
  if $sigma = 1$ on $F$. If $(E: F)$ is finite, then from Galois theory, we know
  that the number of $F$-isomorphisms of $E arrow Omega$ is finite and is equal
  to $(E: F)$ (see Zariski-#source(489)Samuel [@bib:Zariski1958], p. 77). Now
  let $xi$ be an irreducible $Omega$-character of one of the subgroups $H_i$
  appearing in @eq:elementary-induction-character-product. We define the
  $F$-_trace_ of $xi$ by
  $ op("sp")_F lr((xi)) = sum xi^sigma $
  where the $xi^sigma$ are conjugate characters of $xi$ determined by the
  distinct $F$-isomorphisms $sigma$ of $F(xi) arrow Omega$. The character $xi$
  lies in $F$ if and only if $op("sp")_F lr((xi)) = xi$. Let $mu$ be any
  character of $H_i$ lying in $F$. Then $mu$ is a $Z$-linear combination of
  irreducible $Omega$-characters of $H_i$, and, from $op("sp")_F lr((mu)) = mu$,
  we deduce that $mu$ is a sum of $F$-traces $op("sp")_F lr((xi))$ of
  irreducible $Omega$-characters $xi$ of $H_i$.
  #idx("$F$-trace")

  Returning to @eq:elementary-induction-character-product, we note that since
  $chi$ lies in $F$ by hypothesis, each $phi_i (chi bar H_i)$ lies in $F$; hence
  $ t_p chi = sum b_i (op("sp")_F lr((xi_i)))^G, quad b_i in Z, $
  <eq:elementary-induction-field-traces>
  where the $lr({xi_i})$ are irreducible $Omega$-characters of the
  $F$-elementary subgroups $H_i$ appearing in
  @eq:elementary-induction-character-product. Since $chi$ lies in $F$, we have
  $ (chi bar H_i, xi_i^sigma) = (chi bar H_i, xi_i) $
  for each $F$-isomorphism $sigma: F(xi_i) arrow Omega$. Therefore
  $ (chi bar H_i, op("sp")_F lr((xi_i))) = (F(xi_i): F)(chi bar H_i, xi_i) $
  where $(F(xi_i): F)$ is the number of distinct $F$-isomorphisms of $F(xi_i)$
  into $Omega$. By @eq:elementary-induction-field-traces, $chi$ has multiplicity
  $t_p$ in $sum b_i (op("sp")_F lr((xi_i)))^G$. Applying the Frobenius
  reciprocity theorem~@th:frobenius-character-reciprocity to
  @eq:elementary-induction-field-traces, we have
  $
    t_p & = (chi, sum b_i (op("sp")_F lr((xi_i)))^G)
          = sum b_i (chi bar H_i, op("sp")_F lr((xi_i))) \
        & = sum b_i (F(xi_i): F)(chi bar H_i, xi_i).
  $
  Since $p ∤ t_p$, we deduce that for some $i_0$,
  $ p ∤ (F(xi_(i_0)): F)(chi bar H_(i_0), xi_(i_0)). $
  Since
  $
    F subset F(xi_i) subset K(epsilon), quad
    (K(epsilon): F) = "power of" p,
  $
  we have $F(xi_(i_0)) = F$. We have shown that $xi_(i_0)$ is an irreducible
  $Omega$-character of an $F$-elementary subgroup $H_(i_0)$ lying in $F$ and
  that $p ∤ (chi bar H_(i_0), xi_(i_0))$. This completes the proof of the lemma.
]

In the next theorem, $m_K lr((chi))$ denotes the Schur index of an irreducible
$Omega$-character $chi$. For an integer $m > 0$ and a prime $p$, we shall call
the $p$-_part_ of $m$ the prime power $p^a$ such that $p^a ∥ m$.

#theorem(title: [Brauer [@bib:Brauer1951]])[
  Let $G$ be a finite group, $K$ an algebraic number field, $chi$ an irreducible
  $Omega$-character of $G$, and suppose #source(490)that $K = K(chi)$. Let $p$
  be a prime such that $p divides m_K lr((chi))$. Then there exists an algebraic
  number field $F$ containing $K$, a subgroup $H$ of $G$ which is $F$-elementary
  at $p$, and an irreducible $Omega$-character $xi$ of $H$ lying in $F$ such
  that $m_K lr((xi))$ is the $p$-part of $m_K lr((chi))$.
]<th:brauer-schur-index-elementary-reduction>

#proof[
  We remark that the assumption $K = K(chi)$ is a natural one since
  $m_K lr((chi)) = m_(K(chi)) lr((chi))$.

  We note also that, if $H$ is an $F$-elementary subgroup of $G$ at a prime $q$,
  and if $xi$ is an irreducible $Omega$-character of $H$, then by Ito's theorem
  [Corollary~@cor:ito-abelian-normal-degree-divisibility], the degree of $xi$ is
  a power of $q$. By @cor:schur-index-degree-factorization and
  @case:schur-index-divides-character-degree of
  Theorem~@th:schur-index-realization-characterizations, we see that
  $m_K lr((xi)) divides deg xi$, so that $m_K lr((xi))$ is a power of $q$.

  Let $epsilon$ be a primitive $n$th root of $1$, where $n$ is the exponent of
  $G$. Since the Galois group $I_n lr((K))$ of $K(epsilon)$ over $K$ is abelian,
  it has a unique $p$-Sylow subgroup, and hence there exists a uniquely
  determined field $F$ such that
  $ K = K(chi) subset F subset K(epsilon) $
  with $(K(epsilon): F)$ equal to the $p$-part of $(K(epsilon): K)$. By
  Lemma~@lem:elementary-subgroup-prime-to-p-multiplicity, there exists an
  $F$-elementary subgroup $H$ of $G$ at a prime $q$ (where possibly $q != p$)
  and an irreducible $Omega$-character $xi$ of $H$ lying in $F$ such that
  $p ∤ (chi bar H, xi)$.

  Now we set
  $ theta = m_K lr((chi)) chi = m_K lr((chi)) op("sp")_K lr((chi)). $
  From Theorems @th:schur-index-realization-characterizations and
  @th:schur-index-galois-components (see also
  Exercise~@exc:schur-index-character-converse), it follows that $theta$ is an
  irreducible $K$-character of $G$. By
  Corollary~@cor:schur-index-composition-factor-multiplicity, $theta bar H$
  contains $xi$ with multiplicity a multiple of $m_K lr((xi))$. Therefore we
  have
  $ m_K lr((xi)) divides m_K lr((chi))(chi bar H, xi) $
  <eq:subgroup-schur-index-divisibility>
  where $m_K lr((xi))$ is a power of $q$ and $p ∤ (chi bar H, xi)$.

  Now we investigate the character $xi$ more closely. Since $xi$ lies in $F$,
  Theorem~@th:schur-index-realization-characterizations implies that
  $m_F lr((xi)) xi$ is an $F$-character of $H$. It also follows from
  @th:schur-index-realization-characterizations that
  $m_F lr((xi)) divides m_K lr((xi))$, and hence $m_K lr((xi)) xi$ is an
  $F$-character of $H$. Hence $m_K lr((xi)) xi^G$ is an $F$-character of $G$. By
  Corollary~@cor:schur-index-composition-factor-multiplicity and the Frobenius
  reciprocity theorem, we have
  $
    (m_K lr((xi)) xi^G, chi) = m_K lr((xi))(xi^G, chi)
    = m_K lr((xi))(xi, chi bar H) ≡ 0 quad (mod m_F lr((chi))).
  $
  <eq:induced-schur-index-congruence>
  By Theorem~@th:schur-index-realization-characterizations, the
  $Omega$-representation which affords $chi$ is realizable in a field
  $E supset F$ such that $(E: F) = m_F lr((chi))$. From
  @eq:induced-schur-index-congruence we then have
  $ (E: F) divides m_K lr((xi))(xi, chi bar H) $
  #source(491)and hence
  $ (E: K) divides m_K lr((xi))(xi, chi bar H)(F: K). $
  But by Theorem~@th:schur-index-realization-characterizations,
  $m_K lr((chi)) divides (E: K)$, and since $(xi, chi bar H)(F: K) ≢ 0$
  $(mod p)$, we conclude that the $p$-part of $m_K lr((chi))$ divides
  $m_K lr((xi))$. Since $m_K lr((xi))$ is a power of $q$ and
  $p divides m_K lr((chi))$, this shows that $q = p$. Returning to
  @eq:subgroup-schur-index-divisibility, we now deduce that
  $m_K lr((xi)) divides m_K lr((chi))$ since $p ∤ (chi bar H, xi)$. We have
  established that $m_K lr((xi))$ is the $p$-part of $m_K lr((chi))$, and the
  proof of Theorem~@th:brauer-schur-index-elementary-reduction is completed.
]

As we have pointed out, Theorem~@th:brauer-schur-index-elementary-reduction
reduces the problem of finding the Schur indices for $G$ to the corresponding
problem for certain solvable subgroups of $G$, namely the $F$-elementary
subgroups. From the proof of the theorem, it is clear that the field $F$ can be
constructed independently of the particular irreducible $Omega$-character $chi$
we are studying at the time.

The complete theory of Schur indices for $F$-elementary groups does not seem to
have been given. For a nilpotent group $G$, Roquette [@bib:Roquette1958] has
proved that the Schur index $m_K lr((chi))$ of an irreducible $Omega$-character
$chi$ of $G$ is $1$ if $2 ∤ [G: 1]$, and is either $1$ or $2$ if
$2 divides [G: 1]$. The example given earlier in this section shows that the
case $m_K lr((chi)) = 2$ can actually occur.

Further results on the Schur index may be found in Schur's paper
[@bib:Schur1906]. A related investigation concerned with the characters of $G$
lying in the real field has been carried out in an interesting series of papers
by Frobenius and Schur [@bib:Frobenius1906a], Frame [@bib:Frame1941], and Mackey
[@bib:Mackey1953], and Fong [@bib:Fong1963a].

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Prove that if $bold(U)$ is an irreducible representation of $G$ in the complex
  field, then $m_k lr((bold(U))) divides [G: 1]$ for any subfield $k$ of the
  complex field. #hint[@exc:schur-index-divides-group-order][
    Use @case:schur-index-divides-character-degree of
    Theorem~@th:schur-index-realization-characterizations.
  ]<hint:schur-index-divides-group-order>
]<exc:schur-index-divides-group-order>

#exercise[
  (Schur.) Let $E$ be a splitting field for $G$ which is a finite normal
  extension of the rational field $Q$, and let $lr({chi_1, dots, chi_r})$ be the
  irreducible $E$-characters of $G$. Let $K$ be a subfield of $E$. We have
  already shown in Theorem~@th:schur-index-galois-components that if $theta$ is
  an irreducible $K$-character, then
  $theta = m_K lr((chi_i))(chi_i + chi_i^sigma + dots)$ where the
  $lr({chi_i^sigma})$ are the distinct conjugates of $chi_i$. Prove conversely
  that, if $lr({chi_j, chi_j^sigma, dots})$ are the distinct conjugates of any
  irreducible $E$-character $chi_j$, then
  $zeta = m_K lr((chi_j))(chi_j + chi_j^sigma + dots)$ is an irreducible
  $K$-character of $G$. Thus the knowledge of the $lr({chi_i})$, together with
  their Schur indices over $K$, is sufficient to construct all the irreducible
  $K$-characters of $G$.
]<exc:schur-index-character-converse>
