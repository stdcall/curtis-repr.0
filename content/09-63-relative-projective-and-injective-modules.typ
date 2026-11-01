#import "main-defs.typ": *
#import "statements.typ": *

== Relative Projective and Injective Modules
<sec:relative-projective-and-injective-modules>

In this section we derive a generalization of Gaschütz's theorem #source(
  439,
)@th:gaschutz-projective-injective which characterized projective and injective
modules over group algebras. These results will be applied in the next two
sections to study indecomposable modules over group algebras.

Throughout this section $K$ denotes an arbitrary field, $G$ a finite group, and
$H$ a subgroup of $G$.

#definition[
  A left $K G$-module $M$ is said to be _$(G,H)$-projective_ (or _projective
  relative to $H$_) if every exact sequence of $K G$-modules
  $ 0 -> R -> S -> M -> 0 $
  for which the associated sequence of $K H$-modules
  $ 0 -> R_H -> S_H -> M_H -> 0 $
  splits, is also a split exact sequence of $K G$-modules. The $K G$-module $M$
  is called _$(G,H)$-injective_ if every exact sequence of $K G$-modules
  $ 0 -> M -> R -> S -> 0, $
  for which
  $ 0 -> M_H -> R_H -> S_H -> 0 $
  is a split exact sequence of $K H$-modules, is also a split exact sequence of
  $K G$-modules.
  #idx(
    "Projective relative to $H$",
    target: [@def:relative-projective-injective-group-module],
  )
  #idx(
    "$(G,H)$-injective",
    target: [@def:relative-projective-injective-group-module],
  )
  #idx(
    "Injective modules",
    "relative",
    target: [@def:relative-projective-injective-group-module],
  )
]<def:relative-projective-injective-group-module>

In less mysterious language, a $K G$-module $M$ is $(G,H)$-projective if
whenever $M$ is a homomorphic image of a $K G$-module $S$ such that the kernel
of the homomorphism is a $K H$-component of $S_H$, then the kernel is a
$K G$-component of $S$. Similarly, $M$ is $(G,H)$-injective if whenever $M$ is a
submodule of a $K G$-module $R$ such that $M_H$ is a $K H$-component of $R_H$,
then $M$ is a $K G$-component of $R$.

If $H = {1}$, the $(G,H)$-projective and $(G,H)$-injective modules are simply
the previously defined projective and injective $K G$-modules.

The next two theorems are straightforward generalizations of Gaschütz's theorem,
except that some more sophisticated properties of induced modules
(§@sec:tensor-products) are required.

#theorem[
  The following statements concerning a left $K G$-module $M$ are equivalent:
  #case-list(
    numbering: "(i)",
    [#case[$M$ is $(G,H)$-injective,]<case:relative-group-injective>],
    [#case[
      $M$ is isomorphic to a $K G$-component of $(M_H)^G = K G ⊗_(K H) M$,
    ]<case:relative-injective-induced-summand>],
    [#case[
      For any set of left coset representatives ${g_1,dots,g_s}$ of $H$ in $G$,
      there exists an element $gamma in Hom_(K H) (M,M)$ such that
      $ sum_(i=1)^s g_i gamma g_i^(-1) = 1. $
    ]<case:relative-injective-average-identity>],
  )
  #idx(
    "Gaschütz's theorem",
    "generalization of",
    target: [@th:relative-injective-characterizations],
  )
]<th:relative-injective-characterizations>

#proof[
  #source(440)
  Statement @case:relative-group-injective implies
  @case:relative-injective-induced-summand. By @eq:induced-module-direct-sum,
  every element of $(M_H)^G$ can be expressed uniquely in the form
  $ sum_(i=1)^s g_i ⊗ m_i, quad m_i in M, $
  <eq:relative-induced-module-coordinates>
  and we may assume that $g_1 in H$. Define a mapping $phi: M -> (M_H)^G$ by
  $ phi(m) = sum_(i=1)^s g_i ⊗ g_i^(-1) m, quad m in M. $
  Then $phi$ is clearly a $K$-homomorphism of $M$ into $(M_H)^G$. If
  $phi(m) = 0$ we have by the uniqueness of the expressions
  @eq:relative-induced-module-coordinates,
  $ g_1 ⊗ g_1^(-1) m = g_1 g_1^(-1) ⊗ m = 1 ⊗ m = 0 $
  since $g_1 in H$, and we obtain $m = 0$. Finally, we prove that $phi$ is a
  $K G$-isomorphism. Let $g in G$; then for each $i$, $1 <= i <= s$, there is a
  unique $j$, $1 <= j <= s$, such that for some $h_(i j) in H$,
  $ g^(-1) g_i = g_j h_(i j). $
  Therefore
  $ g_i^(-1) g = h_(i j)^(-1) g_j^(-1), $
  and from these equations it is clear that
  $ g^(-1) phi(g m) = phi(m), quad m in M, $
  which shows that $phi$ is a $K G$-isomorphism of $M$ onto a submodule $phi(M)$
  of $(M_H)^G$. The set $M_1$ of all elements $sum g_i ⊗ m_i in (M_H)^G$ such
  that $m_1 = 0$ forms a $K H$-submodule of $(M_H)^G$. Let us show that
  $ (M_H)^G = phi(M) ⊕ M_1 $
  <eq:relative-induced-restricted-splitting>
  as $K H$-modules. We have
  $
    sum g_i ⊗ m_i = phi(g_1 m_1)
    + lr([(sum g_i ⊗ m_i) - phi(g_1 m_1)]),
  $
  and
  $ sum g_i ⊗ m_i - phi(g_1 m_1) in M_1. $
  It is clear that $phi(M) inter M_1 = 0$. Thus
  @eq:relative-induced-restricted-splitting holds, and since we have assumed
  that $M$ is $(G,H)$-injective, @eq:relative-induced-restricted-splitting
  implies that $phi(M)$ is a $K G$-component of $(M_H)^G$, and we have proved
  @case:relative-injective-induced-summand.

  Statement @case:relative-injective-induced-summand implies
  @case:relative-injective-average-identity. As in the proof of Gaschütz's
  theorem, we begin with the observation that the mapping
  $ gamma^*: sum g_i ⊗ m_i arrow.r g_1 ⊗ m_1 $
  #source(441)
  is a $K H$-endomorphism of $(M_H)^G$ such that
  $ sum_(i=1)^s g_i gamma^* g_i^(-1) = 1. $
  The hypothesis @case:relative-injective-induced-summand implies that there is
  a $K G$-endomorphism $epsilon$ of $(M_H)^G$ such that $epsilon^2 = epsilon$
  and $epsilon[(M_H)^G]$ is $K G$-isomorphic to $M$. Then
  $epsilon gamma^* epsilon$ is a $K H$-endomorphism of $epsilon[(M_H)^G]$ such
  that for all $m in epsilon[(M_H)^G]$ we have
  $
    sum_(i=1)^s g_i epsilon gamma^* epsilon g_i^(-1) m
    = epsilon lr((sum_(i=1)^s g_i gamma^* g_i^(-1))) epsilon m = m.
  $
  Because $epsilon[(M_H)^G] ≅ M$, it follows that there exists a
  $K H$-endomorphism $gamma$ of $M$ such that $sum g_i gamma g_i^(-1) = 1$, as
  required.

  Statement @case:relative-injective-average-identity implies
  @case:relative-group-injective. We must prove that whenever $M$ is a submodule
  of a $K G$-module $R$ such that $M_H$ is a component of $R_H$, then $M$ is a
  component of $R$. Let $epsilon$ be a $K H$-endomorphism of $R$ such that
  $epsilon R = M$ and $epsilon^2 = epsilon$. Then it is easily verified that
  because of @case:relative-injective-average-identity,
  $ epsilon' = sum_(i=1)^s g_i gamma epsilon g_i^(-1) $
  is a $K G$-endomorphism of $R$ such that $epsilon' m = m$ for all $m in M$ and
  $epsilon' R subset M$. Therefore $R$ is the direct sum of its $K G$-submodules
  $epsilon' R = M$ and $(1-epsilon')R$. This completes the proof of Theorem
  @th:relative-injective-characterizations.
]

The next result is in a way dual to the previous theorem, and we shall not give
so detailed a proof.

#theorem[
  The following statements concerning a left $K G$-module are equivalent:
  #case-list(
    numbering: "(i)",
    [#case[$M$ is $(G,H)$-projective,]<case:relative-group-projective>],
    [#case[
      $M$ is isomorphic to a $K G$-component of $(M_H)^G$,
    ]<case:relative-projective-induced-summand>],
    [#case[
      There exists a $K H$-endomorphism $gamma$ of $M$ such that
      $sum g_i gamma g_i^(-1) = 1$, where the ${g_i}$ are representatives of the
      distinct left cosets of $H$ in $G$.
    ]<case:relative-projective-average-identity>],
  )
  #idx(
    "Gaschütz's theorem",
    "generalization of",
    target: [@th:relative-projective-characterizations],
  )
]<th:relative-projective-characterizations>

#proof[
  Statement @case:relative-group-projective implies
  @case:relative-projective-induced-summand. First, we verify that
  $ psi: sum g_i ⊗ m_i arrow.r sum g_i m_i, quad m_i in M, $
  is a $K G$-homomorphism of $(M_H)^G$ onto $M$ whose kernel
  $ M'' = {sum g_i ⊗ u_i: sum g_i u_i = 0} $
  is a $K H$-direct summand of $(M_H)^G$. Because $M$ is $(G,H)$-projective, it
  #source(442)follows that $M''$ is a $K G$-direct summand of $(M_H)^G$, and the
  $K G$-submodule complementary to $M''$ is isomorphic to $M$, proving that
  @case:relative-group-projective implies
  @case:relative-projective-induced-summand.

  Statement @case:relative-projective-induced-summand implies
  @case:relative-projective-average-identity as in the previous theorem.

  Finally, let us assume @case:relative-projective-average-identity. We have to
  prove that if $R$ is a $K G$-module and $eta$ a $K G$-homomorphism of $R$ onto
  $M$ whose kernel $R''$ is a $K H$-direct summand of $R_H$, then $R''$ is a
  $K G$-direct summand of $R$. Let $lambda$ be a $K H$-homomorphism of $M$ into
  $R$ such that $eta lambda = 1$, and set $mu = sum g_i lambda gamma g_i^(-1)$.
  Then $mu$ is a $K G$-homomorphism of $M$ into $R$ such that $eta mu = 1$. It
  follows that $R''$ is a $K G$-direct summand of $R$. This completes the proof
  of Theorem @th:relative-projective-characterizations.
]

The application of these results to the study of indecomposable $K G$-modules is
based on the following two results:

#theorem[
  Let $H$ be a subgroup of $G$, and $K$ an arbitrary field. Let $L$ be any
  $K H$-module. Then $L$ is isomorphic to a $K H$-component of $(L^G)_H$.
]<th:induction-restriction-original-summand>

#proof[
  Let ${g_1 = 1,g_2,dots,g_s}$ be a set of representatives of the left cosets of
  $H$ in $G$. Then the mapping
  $ l arrow.r g_1 ⊗ l = 1 ⊗ l $
  is a $K H$-isomorphism of $L$ onto the $K H$-submodule $1 ⊗ L$ of $(L^G)_H$.
  Moreover, it is clear that $L^* = sum_(i=2)^s g_i ⊗ L$ is a $K H$-submodule of
  $(L^G)_H$ complementary to $1 ⊗ L$, and Theorem
  @th:induction-restriction-original-summand is proved.
]

#theorem[
  Let $K$ be a field of characteristic $p > 0$, and let $P$ be a fixed $p$-Sylow
  subgroup of $G$. Then every left $K G$-module $M$ is $(G,P)$-injective.
]<th:sylow-relative-injectivity>

#proof[
  Let ${g_1,dots,g_s}$ be a set of representatives of the left cosets of $P$ in
  $G$. The index $s = [G:P]$ is prime to $p$; hence $s dot 1 != 0$ in $K$, and
  if we set $gamma = s^(-1) bold(1)_M$ where $bold(1)_M$ is the identity mapping
  on $M$, then $sum g_i gamma g_i^(-1) = bold(1)_M$. By Theorem
  @th:relative-injective-characterizations, $M$ is $(G,P)$-injective.
]

#corollary[
  Let $K$ be a field of characteristic $p > 0$, and let $P$ be a fixed $p$-Sylow
  subgroup of $G$. Then any $K G$-module $M$ is isomorphic to a $K G$-component
  of an induced module $L^G$ for a suitably chosen $K P$-module $L$.
]<cor:sylow-induced-module-summand>

#proof[
  By Theorem @th:sylow-relative-injectivity, $M$ is $(G,P)$-injective. By
  Theorem @th:relative-injective-characterizations, $M$ is isomorphic to a
  component of $(M_P)^G$, and the corollary is established.
]
