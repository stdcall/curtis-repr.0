#import "main-defs.typ": *
#import "statements.typ": *

== Projective and Injective Modules for a Frobenius Algebra
<sec:projective-and-injective-modules-for-a-frobenius-algebra>

#idx(
  "Projective module",
  "for a Frobenius algebra",
  target: [@sec:projective-and-injective-modules-for-a-frobenius-algebra],
)
#idx(
  "Injective modules",
  "for a Frobenius algebra",
  target: [@sec:projective-and-injective-modules-for-a-frobenius-algebra],
)

Maschke's idea of “averaging” over a finite group, used to prove Theorem
@th:maschke, has supported a tower of successive generalizations in the last ten
years. The first was contained in Gaschütz's paper [@bib:Gaschutz1952b], in
which the relation between Maschke's idea and the concepts of projective and
injective modules was first pointed out for group algebras. Then came Ikeda's
work [@bib:Ikeda1953] in which the same thing was shown for Frobenius algebras.
The connection with relatively projective and injective modules was exploited by
Higman [@bib:Higman1954a] and Kasch [@bib:Kasch1954]. Still more general
formulations of the idea were given by Higman [@bib:Higman1955a], and finally
the theory was absorbed in the #idx("Relative homological algebra")relative
homological algebra of Hochschild [@bib:Hochschild1956] and Higman
[@bib:Higman1957]. Because many of these developments find a place in this
chapter, it seems worthwhile to begin at the beginning and present in this
section the original results of Gaschütz and Ikeda. These will serve to motivate
many of the theorems which appear later in the chapter.

#theorem[
  Let $A = K G$ be the group algebra of a finite group $G$ over a field $K$.
  Then $A$ is a Frobenius algebra.
]<th:group-algebra-frobenius>

#proof[
  Define a linear function $lambda$ on $A$ by setting
  $ lambda lr((sum_(g in G) a_g g)) = a_1, $
  <eq:group-algebra-identity-coefficient-functional>
  where $1$ is the unity element of $G$. Now suppose that for some $a in A$,
  $lambda(A a) = 0$. Then in particular, $lambda(g^(-1) a) = 0$ for each
  $g in G$. Since @eq:group-algebra-identity-coefficient-functional implies that
  $lambda(g^(-1) a)$ is the coefficient of $g$ in $a$ we conclude that $a = 0$.
  Similarly, $lambda(a A) = 0$ implies $a = 0$, and by
  @case:frobenius-algebra-kernel-functional of Theorem
  @th:frobenius-algebra-characterizations, it follows that $A$ is a Frobenius
  algebra.
]

#source(433)
#theorem[
  Let $A = K G$ be the group algebra of a finite group $G$ over an arbitrary
  field $K$, and let $M$ be an arbitrary left $A$-module. Then the following
  statements concerning $M$ are equivalent:
  #case-list(
    numbering: "(i)",
    [#case[$M$ is projective,]<case:gaschutz-projective>],
    [#case[$M$ is injective,]<case:gaschutz-injective>],
    [#case[
      There exists a linear transformation $X in Hom_K (M,M)$ such that
      $ sum_(g in G) g^(-1) X g m = m $
      for all $m in M$, or, more briefly,
      $ sum_(g in G) g^(-1) X g = 1. $
    ]<case:gaschutz-average-identity>],
  )
  #idx("Gaschütz's theorem", target: [@th:gaschutz-projective-injective])
]<th:gaschutz-projective-injective>

#proof[
  By Theorem @th:group-algebra-frobenius, $A$ is a Frobenius algebra, and hence
  is a quasi-Frobenius ring by @case:frobenius-algebra-annihilator-dimensions of
  Theorem @th:frobenius-algebra-characterizations. Therefore
  @case:gaschutz-projective and @case:gaschutz-injective are equivalent by
  Theorem @th:quasi-frobenius-projective-injective. We shall prove only the
  equivalence of @case:gaschutz-injective and @case:gaschutz-average-identity.
  [It is also easy to give a direct proof, independent of
  §@sec:quasi-frobenius-rings, of the equivalence of @case:gaschutz-projective
  and @case:gaschutz-average-identity.]

  First, suppose $M$ is an injective left $A$-module. We form the tensor product
  space $A ⊗_K M$, and observe that this space is a left $A$-module in which we
  have
  $ a(b ⊗ m) = a b ⊗ m, quad a,b in A, m in M. $
  Let $theta: M -> A ⊗_K M$ be the $K$-homomorphism defined by
  $ theta(m) = sum_(g in G) g^(-1) ⊗ g m. $
  Since the elements ${g^(-1):g in G}$ are a $K$-basis of $A$, $theta(m) = 0$
  implies $g^(-1) ⊗ g m = 0$ for all $g$, and in particular, $1 ⊗ 1 m = 0$. Thus
  $theta(m) = 0$ implies $m = 0$, and so $theta$ is a $K$-isomorphism. For each
  $h in G$ we have
  $ theta(h m) = sum_(g in G) g^(-1) ⊗ g h m, $
  whereas
  $ h theta(m) = sum_(g in G) h g^(-1) ⊗ g m. $
  Comparing these expressions, we see that $theta$ is a $K G$-isomorphism of $M$
  into $A ⊗_K M$. Because $M$ is injective, Definition
  @def:finite-algebra-projective-injective implies that $theta(M)$ is a
  component of $A ⊗_K M$, and we have
  #source(434)
  $ A ⊗_K M = theta(M) ⊕ N $
  <eq:gaschutz-tensor-injective-decomposition>
  for some other $A$-submodule $N$ of $A ⊗_K M$.

  From §@sec:tensor-products we know that every element of $A ⊗_K M$ can be
  expressed uniquely in the form $sum g ⊗ m_g$, $m_g in M$. The mapping
  $ gamma: sum g ⊗ m_g arrow.r 1 ⊗ m_1 $
  is a $K$-endomorphism of $A ⊗_K M$, and we now verify that
  $ sum_(g in G) g^(-1) gamma g u = u $
  <eq:gaschutz-tensor-average-identity>
  for all $u in A ⊗_K M$. In fact, for all $h in G$, $m in M$,
  $
    lr((sum_(g in G) g^(-1) gamma g))(h ⊗ m)
    = sum_(g in G) g^(-1) gamma(g h ⊗ m) = h ⊗ m,
  $
  which proves @eq:gaschutz-tensor-average-identity. Now let $epsilon$ be the
  projection of $A ⊗_K M$ onto $theta(M)$ determined by
  @eq:gaschutz-tensor-injective-decomposition, and let $X_1$ be the
  $K$-endomorphism of $theta(M)$ given by $epsilon gamma epsilon$. Then from
  @eq:gaschutz-tensor-average-identity we have, for all $u in theta(M)$,
  $
    sum_(g in G) g^(-1) X_1 g u
    &= sum_(g in G) g^(-1) epsilon gamma epsilon g u \
    &= epsilon lr((sum_(g in G) g^(-1) gamma g)) epsilon u = u,
  $
  <eq:gaschutz-injective-summand-average>
  since $epsilon g = g epsilon$, $g in G$, and $epsilon u = u$ for all
  $u in theta(M)$. Finally, let
  $ X = theta^(-1) X_1 theta\; $
  then $X in Hom_K (M,M)$, and from @eq:gaschutz-injective-summand-average we
  have
  $ sum_(g in G) g^(-1) X g = 1. $
  This completes the proof that @case:gaschutz-injective implies
  @case:gaschutz-average-identity.

  Conversely, let $X$ be a linear transformation of $M$ such that
  @case:gaschutz-average-identity holds. We have to prove that if $M$ is a
  submodule of an $A$-module $N$, then $M$ is a component of $N$. Because $N$ is
  a vector space over $K$, we have
  $ N = M ⊕ M' $
  for some $K$-subspace $M'$ of $N$. Let $pi in Hom_K (N,N)$ be the
  corresponding projection of $N$ upon $M$. Define $pi' in Hom_K (N,N)$ by the
  formula
  $ pi' n = sum_(g in G) g^(-1) X pi g n, quad n in N. $
  Then for all $h in G$, $n in N$, we have
  #source(435)
  $ pi' h n = sum g^(-1) X pi g h n = h pi' n, $
  and it follows that $pi' in Hom_A (N,N)$. For $m in M$, we have $pi m = m$,
  and hence by @case:gaschutz-average-identity,
  $ pi' m = sum g^(-1) X pi g m = sum g^(-1) X g m = m. $
  For $n in N$ we have $pi' n in M$. Therefore $pi'$ is a projection of $N$ upon
  $M$ which belongs to $Hom_A (N,N)$, and we conclude that $M$ is a component of
  $N$. This completes the proof of the theorem [see the proof of @th:maschke].
]

We point out that Maschke's theorem @th:maschke is included as a special case of
Gaschütz's theorem.

#corollary(title: [Maschke], numbered: false)[
  Let $M$ be a left $K G$-module, where $G$ is a finite group and $K$ a field
  such that $char K divides.not [G:1]$. Then $M$ is a completely reducible
  $K G$-module.
]<cor:maschke-via-gaschutz>

#proof[
  Let $N$ be a $K G$-submodule of $M$. We shall prove that $N$ is a component of
  $M$, and for this it is sufficient to show that $N$ is an injective
  $K G$-module. Let $bold(1)_N$ be the identity transformation on $N$. Since
  $[G:1] != 0$ in $K$, we have
  $ sum_(g in G) g^(-1) ([G:1]^(-1) bold(1)_N) g = bold(1)_N. $
  By Theorem @th:gaschutz-projective-injective, $N$ is injective, and the
  corollary is proved.
]

We shall now give Ikeda's generalization of the preceding result to Frobenius
algebras. Let $A$ be a Frobenius algebra over $K$, and let $f: A times A -> K$
be a non-degenerate associative bilinear form on $A$ (see
@th:frobenius-algebra-characterizations). For each fixed $b in A$, the mapping
$x arrow.r f(x,b)$, $x in A$, is an element $phi_b$ of the $K$-dual $A^*$ of
$A$. Because $f$ is non-degenerate, the mapping $b arrow.r phi_b$ is a
$K$-isomorphism of $A$ into $A^*$, and, since $(A:K) = (A^*:K)$ we see that
$b arrow.r phi_b$ is a $K$-isomorphism of $A$ onto $A^*$. Let ${a_1,dots,a_n}$
be a $K$-basis of $A$. Because $A ≅ A^*$, there exist elements ${b_1,dots,b_n}$
in $A$ such that
$ f(a_i,b_j) = delta_(i j), quad 1 <= i,j <= n. $
<eq:frobenius-dual-bases>
A pair of bases ${a_i}$ and ${b_i}$ of $A$ satisfying @eq:frobenius-dual-bases
are called _dual bases_ of $A$ with respect to $f$. Note that dual bases of a
Frobenius algebra must be named in the correct order, since $f(a,b) != f(b,a)$
in general.
#idx("Dual bases", target: [@eq:frobenius-dual-bases])
#idx("Frobenius algebras", "dual bases of", target: [@eq:frobenius-dual-bases])

#source(436)
We have already proved [Theorem @th:frobenius-algebra-characterizations] that
$A$ is a Frobenius algebra if and only if $A$ has a non-degenerate associative
bilinear form and that every group algebra $K G$ is a Frobenius algebra [Theorem
@th:group-algebra-frobenius]. Let $A = K G$, and let $lambda$ be the function on
$A -> K$ defined by @eq:group-algebra-identity-coefficient-functional. Then
$ f(a,b) = lambda(a b) $
defines a non-degenerate associative bilinear form on $A$. Moreover, if
${g_1,dots,g_n}$ is the basis of $K G$ consisting of the elements of $G$, then
${g_1^(-1),dots,g_n^(-1)}$ is the dual basis to ${g_i}$ with respect to $f$. The
key to the Gaschütz theorem, in this terminology, is that for any left
$K G$-module $M$ and any $X in Hom_K (M,M)$, $sum_(i=1)^n g_i X g_i^(-1)$
belongs to $Hom_(K G) (M,M)$. The next lemma shows that the same result holds
for dual bases of an arbitrary Frobenius algebra.

#lemma[
  Let $A$ be a Frobenius algebra with associative bilinear form $f$, and let
  ${a_i}$ and ${b_i}$ be a pair of dual bases of $A$ with respect to $f$. Let
  $M$ be a left $A$-module, and let $X in Hom_K (M,M)$. Then
  $ sum_(i=1)^n b_i X a_i in Hom_A (M,M). $
  #idx(
    "Non-degenerate bilinear form, associative",
    target: [@lem:casimir-averaging-module-homomorphism],
  )
]<lem:casimir-averaging-module-homomorphism>

#proof[
  For each $a in A$, let
  $
    a_i a = sum_(j=1)^n lambda_(i j) lr((a)) a_j,
    quad lambda_(i j) lr((a)) in K, 1 <= i <= n.
  $
  <eq:frobenius-dual-basis-right-coefficients>
  We shall prove that
  $ a b_i = sum_(j=1)^n b_j lambda_(j i) lr((a)), quad 1 <= i <= n $
  <eq:frobenius-dual-basis-left-coefficients>
  where, to make the notation clear, we shall write the scalars to the right as
  well as to the left of the elements of $A$. In fact, we can certainly express
  $a b_i$ as a linear combination $sum b_j xi_(j i)$ of the basis elements
  $b_i$. Now, using the fact
  $ f(a_i a,b_j) = f(a_i,a b_j) $
  together with the assumed property
  $ f(a_i,b_j) = delta_(i j), $
  we obtain
  $ lambda_(i j) lr((a)) = xi_(i j) $
  as required. Letting $X in Hom_K (M,M)$ and using
  @eq:frobenius-dual-basis-right-coefficients and
  @eq:frobenius-dual-basis-left-coefficients, #source(437)we obtain
  $
    a lr((sum_(i=1)^n b_i X a_i))
    = sum_(i=1)^n sum_(j=1)^n b_j lambda_(j i) lr((a)) X a_i,
    quad a in A,
  $
  and
  $
    lr((sum_(i=1)^n b_i X a_i)) a
    = sum_(i=1)^n sum_(j=1)^n b_i X lambda_(i j) lr((a)) a_j,
    quad a in A.
  $
  Since the two double summations are equal, Lemma
  @lem:casimir-averaging-module-homomorphism is proved.
]

We may now state Ikeda's generalization of Gaschütz's theorem. The proof will be
given in outline only; most of the omitted computations are based on the
formulas @eq:frobenius-dual-basis-right-coefficients and
@eq:frobenius-dual-basis-left-coefficients.

#theorem[
  Let $A$ be a Frobenius algebra over a field $K$, and let ${a_i}$ and ${b_i}$
  be a pair of dual bases of $A$. Then the following statements concerning a
  left $A$-module $M$ are equivalent:
  #case-list(
    numbering: "(i)",
    [#case[$M$ is projective,]<case:ikeda-projective>],
    [#case[$M$ is injective,]<case:ikeda-injective>],
    [#case[
      For some $K$-linear transformation $X$ of $M$,
      $ sum_(i=1)^n b_i X a_i = bold(1)_M $
      <eq:ikeda-averaging-identity>
      where $bold(1)_M$ denotes the identity transformation on $M$.
    ]<case:ikeda-average-identity>],
  )
  #idx(
    "Ikeda's generalization of Gaschütz's theorem",
    target: [@th:ikeda-projective-injective],
  )
  #idx(
    "Gaschütz's theorem",
    "Ikeda's generalization of",
    target: [@th:ikeda-projective-injective],
  )
]<th:ikeda-projective-injective>

#proof[
  The proof of Theorem @th:gaschutz-projective-injective can be applied almost
  verbatim. As in Theorem @th:gaschutz-projective-injective, it is sufficient to
  prove, for example, that @case:ikeda-injective and
  @case:ikeda-average-identity are equivalent.

  Assume @case:ikeda-injective, and form the tensor product space $A ⊗_K M$,
  viewed as a left $A$-module. Every element of $A ⊗_K M$ can be expressed
  uniquely in the form $sum b_i ⊗ x_i$, $x_i in M$. Because of the relations
  @eq:frobenius-dual-basis-right-coefficients and
  @eq:frobenius-dual-basis-left-coefficients, it follows that the mapping
  $ eta: m arrow.r sum b_i ⊗ a_i m, quad m in M, $
  is an $A$-isomorphism of $M$ into $A ⊗_K M$. Since $M$ is injective, $eta(M)$
  is a component of $A ⊗_K M$, and there exists an $A$-endomorphism $epsilon$ of
  $A ⊗_K M$ which projects $A ⊗_K M$ onto $eta(M)$.

  The unity element $1 in A$ can be expressed in the form $1 = sum xi_i a_i$,
  $xi_i in K$. Define a $K$-endomorphism $gamma$ of $A ⊗_K M$ by setting
  $ gamma lr((sum b_i ⊗ m_i)) = sum 1 ⊗ xi_i m_i, quad m_i in M. $
  We shall prove that
  $ sum b_i gamma a_i = 1. $
  <eq:ikeda-tensor-average-identity>

  #source(438)
  For any $m in M$ we have by the relations
  @eq:frobenius-dual-basis-right-coefficients and
  @eq:frobenius-dual-basis-left-coefficients,
  $
    sum_i b_i gamma a_i lr((b_j ⊗ m))
    &= sum_i b_i gamma lr((sum_k b_k lambda_(k j) lr((a_i)) ⊗ m)) \
    &= sum_i b_i lr((sum_k 1 ⊗ xi_k lambda_(k j) lr((a_i)) m)) \
    &= sum_i b_i ⊗ lr((sum_k xi_k lambda_(k j) lr((a_i)) m)).
  $
  Because $f(a_i,b_j) = delta_(i j)$, we have, from
  @eq:frobenius-dual-basis-right-coefficients,
  $ lambda_(k j) lr((a_i)) = f(a_k a_i,b_j). $
  Therefore,
  $
    sum_k xi_k lambda_(k j) lr((a_i)) & = sum_k xi_k f(a_k a_i,b_j) \
                                      & = f lr((lr((sum_k xi_k a_k)) a_i,b_j))
                                        = f(a_i,b_j) = delta_(i j),
  $
  and we have
  $ lr((sum b_i gamma a_i))(b_j ⊗ m) = b_j ⊗ m. $
  This proves the relation @eq:ikeda-tensor-average-identity. Then, as in the
  proof of Gaschütz's theorem,
  $ X = eta^(-1) epsilon gamma epsilon eta $
  is a $K$-endomorphism of $M$ which satisfies @eq:ikeda-averaging-identity.

  Conversely, let $X in Hom_K (M,M)$ satisfy @eq:ikeda-averaging-identity.
  Suppose that $M$ is a submodule of $N$, and let $pi in Hom_K (N,N)$ be a
  projection of $N$ upon $M$. Define $pi' in Hom_K (N,N)$ by
  $ pi' = sum b_i X pi a_i. $
  By Lemma @lem:casimir-averaging-module-homomorphism, $pi' in Hom_A (N,N)$, and
  it is easily checked that $pi'$ projects $N$ upon $M$. It follows that $M$ is
  a component of $N$, and we have proved that @case:ikeda-average-identity
  implies @case:ikeda-injective. This completes the proof of the theorem.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Give an example of a Frobenius algebra which is not the group algebra of a
  finite group.
]<exc:frobenius-algebra-not-group-algebra>

#exercise[
  Let $M$ be a projective $K G$-module, where $K G$ is the group algebra of a
  finite group, and let $U$ be an arbitrary $K G$-module. Prove that $M ⊗_K U$
  is a projective $K G$-module. [Here $g(m ⊗ u) = g m ⊗ g u$, $m in M$,
  $u in U$, $g in G$.]
]<exc:projective-group-module-tensor-product>
