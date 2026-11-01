#import "main-defs.typ": *
#import "statements.typ": *

== The Vertex and Source of an Indecomposable Module
<sec:the-vertex-and-source-of-an-indecomposable-module>

#idx(
  "Vertex and source of an indecomposable module",
  target: [@sec:the-vertex-and-source-of-an-indecomposable-module],
)
#idx(
  "Source and vertex of an indecomposable module",
  target: [@sec:the-vertex-and-source-of-an-indecomposable-module],
)
#idx(
  "Indecomposable modules",
  "vertex and source of",
  target: [@sec:the-vertex-and-source-of-an-indecomposable-module],
)

We shall continue our study of indecomposable $K G$-modules, where $K$ is a
field of characteristic $p$ dividing $[G:1]$. The main results in this section,
due to Green [@bib:Green1959a], show that to each indecomposable $K G$-module
$M$ corresponds a $p$-subgroup $B$ of $G$, called the _vertex_ of $M$, and an
indecomposable $K B$-module $L$, called the _source_ of $M$, such that $M$ is a
component of $L^G$.

We begin with a few more remarks about induced modules. Let $H$ be a subgroup of
$G$, and $L$ a left $K H$-module. For any $x in G$, $x ⊗ L$ is a $K$-subspace of
the induced module $L^G = K G ⊗_(K H) L$. The subspace $x ⊗ L$ is in fact a left
$K(x H x^(-1))$-module since for all $h in H$, $l in L$,
$ (x h x^(-1)) x ⊗ l = x h ⊗ l = x ⊗ h l in x ⊗ L. $
Thus, in particular, $x in N(H)$ implies that $x ⊗ L$ is a $K H$-module. When we
write $x ⊗ L$, it will be understood that we are referring to $x ⊗ L$ as a
$K(x H x^(-1))$-submodule of $L^G$.

#lemma[
  For all $x in G$, $(x ⊗ L)^G ≅ L^G$ as left $K G$-modules.
]<lem:conjugate-module-induction-isomorphism>

#proof[
  (See Exercise~@exc:conjugate-subgroup-induced-character.) Let ${x_1,dots,x_n}$
  be a set of left coset representatives of $H$ in $G$. Then
  ${x_1 x^(-1),dots,x_n x^(-1)}$ is a set of left coset representatives of
  $x H x^(-1)$ in $G$, and the mapping
  $ theta: sum x_i ⊗ l_i arrow.r sum x_i x^(-1) ⊗ (x ⊗ l_i) $
  is a one-to-one mapping of $L^G$ onto $(x ⊗ L)^G$. It is easily checked that
  $theta$ is a $K G$-isomorphism. In fact, $g x_i = x_j h_(j i)$,
  $h_(j i) in H$, implies that $g x_i x^(-1) = x_j x^(-1)(x h_(j i) x^(-1))$,
  and from this we obtain easily
  #source(448)
  $
    theta lr((g lr((sum x_i ⊗ l_i))))
    = g theta lr((sum x_i ⊗ l_i)).
  $
]

#lemma[
  A left $K G$-module $M$ is $(G,H)$-projective if and only if there exists a
  left $K H$-module $L$ such that $M$ is a component of $L^G$.
]<lem:relative-projective-induced-module-summand>

#proof[
  If $M$ is $(G,H)$-projective, then by Theorem
  @th:relative-projective-characterizations, $M$ is a component of $(M_H)^G$.
  Conversely, suppose $M$ is a component of $L^G$ for some $K H$-module $L$.
  Then for a set of left coset representatives ${x_1,dots,x_n}$ of $H$ in $G$
  with $x_1 = 1$, the mapping $gamma^*: sum x_i ⊗ l_i arrow.r 1 ⊗ l_1$ satisfies
  the condition
  $ sum_(i=1)^n x_i gamma^* x_i^(-1) = 1. $
  Because $M$ is a component of $L^G$, there exists a $K G$-projection $epsilon$
  of $L^G$ upon $M$. Then, as in the proof of Theorem
  @th:relative-injective-characterizations, $epsilon gamma^* epsilon$ is a
  $K H$-endomorphism of $M$ such that
  $sum x_i epsilon gamma^* epsilon x_i^(-1) = 1$, proving that $M$ is
  $(G,H)$-projective [by Theorem @th:relative-projective-characterizations].
]

#definition[
  We shall use the notation
  $ H_1 scripts(=)_c H_2 $
  to indicate that the subgroups $H_1$ and $H_2$ are conjugate in $G$, and
  $ H_1 scripts(subset)_c H_2 $
  to mean that $x H_1 x^(-1) subset H_2$ for some $x in G$.
]<def:subgroup-conjugate-containment-notation>

#lemma[
  If $M$ is a $(G,H)$-projective $K G$-module, it is $(G,R)$ projective for
  every subgroup $R$ such that $H scripts(subset)_c R$.
]<lem:relative-projectivity-conjugate-containment>

#proof[
  By hypothesis, there exists a $K H$-module $L$ such that $M$ is a component of
  $L^G$, and an element $x$ such that $x H x^(-1) subset R$. Then $(x ⊗ L)^R$ is
  a $K R$-module, and
  $ ((x ⊗ L)^R)^G ≅ (x ⊗ L)^G ≅ L^G $
  by Lemma @lem:conjugate-module-induction-isomorphism. By Lemma
  @lem:relative-projective-induced-module-summand, $M$ is $(G,R)$-projective.
]

#lemma[
  Let $L$ be a left $K H$-module and $M$ a $K G$-component of $L^G$. If $L$ is
  $(H,H_0)$-projective for a subgroup $H_0$ of $H$, then $M$ is
  $(G,H_0)$-projective.
]<lem:relative-projectivity-induction-transitivity>

#proof[
  By Lemma @lem:relative-projective-induced-module-summand, there exists a
  $K H_0$-module $L_0$ such that $L_0^H ≅ L ∔ L'$ for some $K H$-module $L'$.
  Then
  $ (L_0^H)^G ≅ L_0^G ≅ L^G ∔ L'^G. $
  #source(449)
  Since $M$ is a component of $L^G$, it is also a component of $L_0^G$, and the
  lemma is proved.
]

For convenience we shall restate the subgroup theorem [Theorem
@th:mackey-subgroup] in the following form:

#claim[
  Let $B$ and $H$ be subgroups of $G$ and $L$ a left $K B$-module. Let
  $D_1 = H a_1 B,dots,D_t = H a_t B$ be the distinct $(H,B)$-double cosets of
  $G$. Then
  $ (L^G)_H = sum_(i=1)^t ⊕ Z(D_i), $
  <eq:subgroup-theorem-conjugate-module-decomposition>
  where $Z(D_i) = ((a_i ⊗ L)_(H_i^*))^H$, and $H_i^* = a_i B a_i^(-1) inter H$,
  $1 <= i <= t$.
]<prop:subgroup-theorem-conjugate-modules>

#lemma[
  Let $M$ be a left $K G$-module, let $B,H$ be subgroups of $G$, and let $L$ be
  a left $K B$-module such that $M$ is a component of $L^G$. Let
  $ M_H = V_1 ⊕ dots ⊕ V_s $
  where the ${V_i}$ are indecomposable $K H$-modules. Then for each $i$,
  $1 <= i <= s$, there exists an $x_i in G$ such that
  #case-list(
    numbering: "(i)",
    [#case[
      $V_i$ is $(H,H_i^*)$-projective where $H_i^* = x_i B x_i^(-1) inter H$,
      and
    ]<case:restricted-summand-relative-projectivity>],
    [#case[
      $V_i$ is a component of $L_i^H$ where $L_i = (x_i ⊗ L)_(H_i^*)$.
    ]<case:restricted-summand-conjugate-induction>],
  )
]<lem:restricted-induced-summand-projectivity>

#proof[
  The proof is immediate by the subgroup theorem. Indeed, since $M$ is a
  component of $L^G$, $M_H$ is a component of $(L^G)_H$, and by the subgroup
  theorem @prop:subgroup-theorem-conjugate-modules and the Krull-Schmidt
  theorem, each $V_i$ is a component of some $Z(D_i)$ in
  @eq:subgroup-theorem-conjugate-module-decomposition. This proves
  @case:restricted-summand-conjugate-induction, and
  @case:restricted-summand-relative-projectivity now follows from Lemma
  @lem:relative-projective-induced-module-summand.
]

#statement("Remark", "prop", italic: true)[
  Let $M$ be a left $K G$-module. Let $V(M)$ be the set of all subgroups $H$ of
  $G$ such that $M$ is $(G,H)$-projective. Then $V(M)$ contains a minimal member
  $B$ with respect to the quasi-ordering $scripts(subset)_c$. Thus, if
  $C in V(M)$ and $C scripts(subset)_c B$, then $C scripts(=)_c B$. If
  $H in V(M)$ and $R scripts(supset)_c H$, then by Lemma
  @lem:relative-projectivity-conjugate-containment, $M$ is $(G,R)$-projective
  and $R in V(M)$.
]<prop:relative-projectivity-minimal-subgroup>

#lemma[
  Let $M$ be an indecomposable $K G$-module. Let $B$ be a minimal member of
  $V(M)$ as in remark @prop:relative-projectivity-minimal-subgroup, let $L$ be a
  left $K B$-module such that $M$ is a component of $L^G$, and let $H$ be any
  subgroup in $V(M)$. Let
  $ M_H = V_1 ⊕ dots ⊕ V_s $
  where the ${V_i}$ are indecomposable $K H$-modules. Then for at least one
  $V_i$, $M$ is a component of $V_i^G$. For any such $V_i$, there exists an
  $x_i in G$ such that
  #source(450)
  $ x_i B x_i^(-1) subset H, $
  and $V_i$ is a component of $(x_i ⊗ L)^H$.
]<lem:minimal-projective-subgroup-restriction>

#proof[
  Since $M$ is $(G,H)$-projective, $M$ is a component of $(M_H)^G$ and hence of
  some $V_i^G$. By Lemma @lem:restricted-induced-summand-projectivity, $V_i$ is
  $(H,H_i^*)$-projective where $H_i^* scripts(subset)_c B$. Since $B$ is
  minimal, we have $H_i^* scripts(=)_c B$, and $H_i^* = x_i B x_i^(-1) subset H$
  for some $x_i in G$. By Lemma @lem:restricted-induced-summand-projectivity
  again, $V_i$ is a component of $(x_i ⊗ L)^H$.
]

Now we come to our first main result.

#theorem[
  Let $M$ be an indecomposable $K G$-module. Then there exists a subgroup
  $B subset G$ such that
  #case-list(
    numbering: "(i)",
    [#case[$M$ is $(G,B)$-projective, and]<case:vertex-relative-projectivity>],
    [#case[
      if $M$ is $(G,H)$-projective, then $B scripts(subset)_c H$.
    ]<case:vertex-conjugate-minimality>],
  )
  The subgroup $B$ is uniquely determined up to conjugacy.
]<th:vertex-existence-conjugacy>

#proof[
  The existence and properties of $B$ are immediate consequences of remark
  @prop:relative-projectivity-minimal-subgroup and Lemma
  @lem:minimal-projective-subgroup-restriction. The uniqueness of $B$ follows
  from statement @case:vertex-conjugate-minimality above.
]

#definition[
  Let $M$ be an indecomposable $K G$-module. The subgroup $B$ of $G$ which
  satisfies conditions @case:vertex-relative-projectivity and
  @case:vertex-conjugate-minimality of that theorem is called a _vertex_ of $M$.
  By Theorems @th:sylow-relative-injectivity and @th:vertex-existence-conjugacy,
  a vertex is always a $p$-subgroup of $G$.
]<def:indecomposable-module-vertex>

#definition[
  Let $M$ be an indecomposable $K G$-module, and let $B$ be a vertex of $M$. An
  indecomposable $K B$-module $L$ is called a _$B$-source_ of $M$ if $M$ is a
  component of $L^G$.
  #idx(
    "$B$-source",
    "definition of",
    target: [@def:indecomposable-module-source],
  )
]<def:indecomposable-module-source>

We note that if $M$ is indecomposable with vertex $B$ and $B$-source $L$, then
for any $x in G$, $x B x^(-1)$ is a vertex of $M$, and $x ⊗ L$ is a
$x B x^(-1)$-source of $M$, since $(x ⊗ L)^G ≅ L^G$ by Lemma
@lem:conjugate-module-induction-isomorphism.

#theorem[
  Let $B$ be a vertex of the indecomposable left $K G$-module $M$, and let $L$
  and $L'$ be two $B$-sources for $M$. Then there exists $x in N(B)$ such that
  $L' ≅ x ⊗ L$ as left $K B$-modules.
]<th:module-source-normalizer-conjugacy>

#proof[
  Letting $B = H$ in Lemma @lem:minimal-projective-subgroup-restriction, we can
  find $V_i$ such that $M$ is a component of $V_i^G$, and for this $i$,
  $x_i B x_i^(-1) subset B$. Then $x_i in N(B)$, and $V_i$ is a component of the
  $K B$-module $(x_i ⊗ L)^B = x_i ⊗ L$, so that $V_i = x_i ⊗ L$ since $L$ is
  indecomposable. Now replace $L$ by $L'$, and obtain $x_j in N(B)$ such that
  $x_i ⊗ L ≅ x_j ⊗ L'$. Then $x_j^(-1) x_i in N(B)$, and we have
  $ L' ≅ 1 ⊗ L' ≅ x_j^(-1) x_i ⊗ L $
  as we wished to prove.
]

#source(451)
#theorem[
  Let $M$ be an indecomposable $K G$-module with vertex $B$, and $H$ a subgroup
  of $G$ such that $M$ is $(G,H)$-projective. Let
  $ M_H = V_1 ⊕ dots ⊕ V_s $
  where the ${V_i}$ are indecomposable $K H$-modules, and for each $i$,
  $1 <= i <= s$, let $B_i$ be a vertex of $V_i$. Then
  #case-list(
    numbering: "(i)",
    [#case[$B_i scripts(subset)_c B$ for $1 <= i <= s$\;]
      <case:restricted-module-vertex-containment>],
    [#case[
      there exists a $V_i$ such that $M$ is a component of $V_i^G$, and for this
      $i$, we have
    ]<case:restricted-module-inducing-summand>],
    [#case[$B_i scripts(=)_c B$.]<case:restricted-module-vertex-equality>],
  )
]<th:vertices-of-restricted-summands>

#proof[
  We apply Lemma @lem:minimal-projective-subgroup-restriction to prove the first
  statement. Let $L$ be a $B$-source of $M$. Then by Lemma
  @lem:restricted-induced-summand-projectivity, each $V_i$ is
  $(H,H_i^*)$-projective, and we have
  $ B_i scripts(subset)_c H_i^* scripts(subset)_c B $
  since $H_i^* = x_i B x_i^(-1) inter H$.

  Now we apply Lemma @lem:minimal-projective-subgroup-restriction to obtain
  statement @case:restricted-module-inducing-summand. Indeed, if $M$ is a
  component of $V_i^G$ and $V_i$ is $(H,B_i)$-projective, then by Lemma
  @lem:relative-projectivity-induction-transitivity, $M$ is
  $(G,B_i)$-projective. Since $B$ is a vertex of $M$, we have
  $B scripts(subset)_c B_i$, and by the first part of the proof we have
  $B scripts(=)_c B_i$.
]

We can apply this rather intricate machinery to obtain a very sharp and
interesting result concerning the principal indecomposable modules of $K G$.

#theorem[
  Let $K$ be a field of characteristic $p > 0$, and let $M$ be a principal
  indecomposable $K G$-module. Let $P$ be an arbitrary $p$-Sylow subgroup of
  $G$. Then $M_P$ is isomorphic to a direct sum of $K P$-modules all isomorphic
  to the left regular module $lmodule(K P, K P)$.
]<th:principal-indecomposable-sylow-restriction-free>

#proof[
  Since $M$ is a component of $K G ≅ K G ⊗_K K 1$, we see that $M$ is a
  $(G,{1})$-projective module and has the vertex ${1}$. Let
  $ M_P = V_1 ⊕ dots ⊕ V_s $
  where the $V_i$ are indecomposable $K P$-modules, and let $B_i$ be a vertex of
  $V_i$ for $1 <= i <= s$. By Theorem @th:vertices-of-restricted-summands,
  $B_i scripts(subset)_c {1}$; hence $B_i = {1}$ for $1 <= i <= s$. Therefore,
  each $V_i$ is a component of the left regular module $K P$. Since $P$ is a
  $p$-group, it follows from
  Exercise~@exc:p-group-algebra-principal-indecomposable that the left regular
  module of $K P$ is indecomposable. Therefore, each $V_i ≅ K P$ as left
  $K P$-modules, and Theorem @th:principal-indecomposable-sylow-restriction-free
  is proved.
]

#corollary(title: [Dickson [@bib:Dickson1907]])[
  Let $[G:1] = p^a q$ where $p$ is a #source(452)prime and $p divides.not q$.
  Let $K$ be a field of characteristic $p$, and let $M$ be a principal
  indecomposable $K G$-module. Then
  $ p^a divides (M:K). $
  #idx(
    "Dickson corollary",
    target: [@cor:principal-indecomposable-sylow-divisor],
  )
]<cor:principal-indecomposable-sylow-divisor>
