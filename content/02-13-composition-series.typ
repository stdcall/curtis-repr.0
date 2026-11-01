#import "main-defs.typ": *
#import "statements.typ": *

== Composition Series <sec:composition-series>

#idx("Composition series", target: [@sec:composition-series])
#idx("Series", "composition", target: [@sec:composition-series])
In the next three sections, we investigate more thoroughly the classification of
modules begun for $K G$-modules in §
@sec:representations-of-groups-and-algebras. We shall call a submodule of an
$R$-module $M$ _trivial_ if it coincides with either $M$ or $(0)$; otherwise it
is _non-trivial_. A submodule $N$ of $M$ is properly contained in $M$ if
$N != M$; in this case $N$ is called a _proper submodule_ of $M$.

#definition[
  A left $R$-module $M != (0)$ is called _irreducible_#idx(
    "Irreducible modules",
  ) if $M$ contains no non-trivial submodules, whereas a module which #source(
    89,
  )contains a non-trivial submodule is called _reducible_.#idx(
    "Reducible module",
  ) A _maximal submodule_#idx("Maximal submodule") $N$ of $M$ is a maximal
  element in the set of proper submodules of $M$, ordered by inclusion. Thus a
  submodule $N$ of $M$ is maximal if and only if

  #enum(numbering: "(i)", [$N != M$ and], [for each submodule $N'$ such that
    $N subset N' subset M$, either $N'=N$ or $N'=M$.])

  On the other hand, $N$ is a _minimal submodule_#idx(
    "Minimal submodule",
    target: [@def:maximal-minimal-submodules],
  ) of $M$ if $N$ is a non-zero submodule such that for each submodule $N'$ of
  $M$, the inclusion $N supset N' supset (0)$ implies that either $N'=N$ or
  $N'=(0)$. In other words, a minimal submodule of $M$ is the same thing as an
  irreducible submodule of $M$.
]<def:maximal-minimal-submodules>

For any submodule $N$ of $M$, @prop:module-correspondence implies that
$M slash N$ is irreducible if and only if $N$ is a maximal submodule of $M$.

#definition[
  A descending chain

  $ M=M_1 supset M_2 supset dots.c supset M_k supset M_(k+1)=(0) $
  <eq:composition-series-chain>

  of submodules is called a _composition series_#idx(
    "Composition series",
    "definition of",
  ) of $M$ if all the factor modules $M_i slash M_(i+1)$ are irreducible. These
  factor modules $M_i slash M_(i+1)$ are called the _factors_#idx(
    "Composition factors",
  ) of the composition series. Two composition series are said to be
  _equivalent_#idx("Composition series", "equivalent")#idx(
    "Equivalent composition series",
  ) if they have the same number of factors and if the factors can be paired off
  in such a way that corresponding factors are $R$-isomorphic. The number of
  factors $k$ is called _length_#idx("Composition series", "length")#idx(
    "Length of the composition series",
    target: [@def:composition-series],
  ) of the composition series.
]<def:composition-series>

Our first task is to give a criterion for the existence of composition series.

#theorem[
  An $R$-module $M$ has a composition series if and only if $M$ satisfies both
  the A.C.C. and the D.C.C. for submodules.
]<th:composition-series-chain-conditions>

#proof[
  First, suppose both the A.C.C. and D.C.C. are satisfied. Applying
  @th:noetherian-equivalences to the set of submodules different from $M$, we
  see that there exists a maximal submodule $M_1 subset M$. Either $M_1=(0)$, or
  $M_1$ contains a maximal submodule $M_2$. Continuing in this way, we obtain
  either a composition series or an infinite strictly decreasing chain of
  submodules. The latter possibility is ruled out, and we conclude that a
  composition series exists.

  Conversely, suppose $M$ has a composition series of length $k$

  $ M=M_1 supset M_2 supset dots.c supset M_(k+1)=(0). $

  We shall prove by induction on $k$ that for any properly descending chain of
  submodules of $M$:

  $ N_1 supset N_2 supset dots.c supset N_t, $

  we have $t<=k+1$. From this statement it follows that $M$ satisfies
  #source(90)
  both chain conditions. The result is clear if $k=1$. We assume $k>1$ and
  consider three cases.

  #case-list(
    numbering: n => [#smallcaps[Case] #n.],
    [#case[$N_1=M$, $N_2 subset M_2$. Since $M_2$ has a composition series of
      length $k-1$, we have by our induction hypothesis $t-1<=(k-1)+1$, or
      $t<=k+1$ as required.] <case:composition-chain-contained>],
    [#case[$N_1=M$, $N_2 ⊈ M_2$. Again we apply the induction hypothesis to
      conclude that the submodules of $M_2$ satisfy both chain conditions.
      Therefore any submodule of $M_2$ has a composition series, by the first
      part of the proof. In particular, $M_2 inter N_2$ has a composition series

      $ (M_2 inter N_2) supset L_2 supset dots.c supset L_(s+1)=(0), $

      and

      $ M_2 supset (M_2 inter N_2) supset L_2 supset dots.c supset L_(s+1)=(0) $

      is a strictly decreasing chain of $s+2$ submodules of $M_2$. Then
      $s+2<=k$. Moreover, by @prop:module-second-isomorphism, we have

      $ (M_2+N_2) slash M_2 ≅ N_2 slash (M_2 inter N_2). $

      Then $M_2+N_2=M$ since $M_2$ is maximal in $M$ and $N_2$ is not contained
      in $M_2$. The module on the left side is irreducible, and hence
      $N_2 slash (M_2 inter N_2)$ is also irreducible. Therefore

      $ N_2 supset (M_2 inter N_2) supset L_2 supset dots.c supset L_(s+1)=(0) $

      is a composition series of $N_2$ of length $s+1<=k-1$. By the induction
      hypothesis, any strictly descending chain of submodules of $N_2$ contains
      at most $s+2$ terms. In particular,

      $ t-1<=s+2<=k, $

      and $t<=k+1$ as required.] <case:composition-chain-not-contained>],
    [#case[$N_1 != M$. Then $M supset N_1 supset N_2 supset dots.c supset N_t$
      is a chain falling under one of the previous cases, and we have
      $t+1<=k+1$. This completes the proof of the
      theorem.] <case:composition-chain-proper-start>],
  )
]

#corollary[
  If $M$ is an $R$-module which has a composition series, then any two
  composition series of $M$ have the same length.
]<cor:composition-series-length>

#corollary[
  Let $M$ be an $R$-module having a composition series of length $k$. Then any
  strictly descending chain $M supset N_2 supset dots.c supset N_t$ of
  submodules of $M$ can be made into a composition series by inserting new
  submodules at strategic places in the chain.
]<cor:composition-series-refinement>

#source(91)
Our next result is a still sharper uniqueness result for modules with
composition series.

#idx("Jordan–Hölder theorem", target: [@th:module-jordan-holder])
#theorem(title: [Jordan-Hölder])[
  If an $R$-module $M$ possesses a composition series, any two composition
  series of $M$ are equivalent.
]<th:module-jordan-holder>

#proof[
  Let $M$ have two composition series:

  $
    M=M_1 supset M_2 supset dots.c supset M_(k+1)=(0), \
    M=N_1 supset N_2 supset dots.c supset N_(k+1)=(0).
  $<eq:jordan-holder-two-series>

  They necessarily have the same length by @cor:composition-series-length. Using
  induction on $k$, we may assume that any two composition series of length less
  than $k$ of the same $R$-module are equivalent.

  If $M_2=N_2$, the result follows immediately from the induction hypothesis.
  Thus we may suppose that $M_2 != N_2$. Then $M_2+N_2=M$ because $M_2$ is
  maximal in $M$. By @prop:module-second-isomorphism, we have

  $
    M_1 slash M_2 ≅ N_2 slash (M_2 inter N_2),
    quad N_1 slash N_2 ≅ M_2 slash (M_2 inter N_2),
  $
  <eq:jordan-holder-cross-factors>

  and $M_2 inter N_2$ is a maximal submodule of both $N_2$ and $M_2$. Let

  $ (M_2 inter N_2) supset L_2 supset dots.c supset L_(t+1)=(0) $

  be a composition series for $M_2 inter N_2$. Then

  $
    M=M_1 supset M_2 supset (M_2 inter N_2) supset L_2
    supset dots.c supset L_(t+1)=(0)
  $

  and

  $
    M=N_1 supset N_2 supset (M_2 inter N_2) supset L_2
    supset dots.c supset L_(t+1)=(0)
  $

  both are composition series of $M$. Because of
  @eq:jordan-holder-cross-factors, we see that these two series are equivalent.
  By the induction hypothesis, the first is equivalent to the first series of
  @eq:jordan-holder-two-series, whereas the second is equivalent to the second
  series of @eq:jordan-holder-two-series. Therefore the two composition series
  of @eq:jordan-holder-two-series are equivalent to each other, and the
  Jordan-Hölder theorem is proved.
]

We conclude this section with some remarks on matrix representations. Let $M$ be
a left $K G$-module where $K G$ is the group algebra of a finite group $G$ over
a field $K$. We assume that $M$ is a finite-dimensional vector space over $K$,
and hence $M$ satisfies both chain conditions for $K G$-submodules. These
submodules, incidentally, are identical with the $G$-subspaces introduced in §
@sec:representations-of-groups-and-algebras. By Theorem
@th:composition-series-chain-conditions, $M$ has a composition series

$ M=M_k supset M_(k-1) supset dots.c supset M_1 supset M_0=(0) $
<eq:matrix-composition-series>

#source(92)
of $K G$-submodules. By the argument used to obtain the formula
@eq:reducible-block-matrix, we see that, by choosing a basis for $M$ so that the
first block of basis vectors form a basis for $M_1$, the second a basis for
$M_2$ modulo $M_1$, etc., $M$ affords a matrix representation $bold(T)$ of $G$
such that

$
  bold(T)(g)=mat(
    bold(T)_1 lr((g)), "", "", *;
    "", bold(T)_2 lr((g)), "", "";
    "", "", dots.down, "";
    bold(0), "", "", bold(T)_k lr((g))
  )
$<eq:composition-series-block-matrix>

where each $bold(T)_i$ is an irreducible matrix representation of $G$ afforded
by the composition factor $M_i slash M_(i-1)$. The matrices $bold(T)(g)$ have
zeros below the blocks on the main diagonal but may have non-zero entries above
the diagonal blocks. Finally, we can assert that if $bold(U)(g)$ is any matrix
representation afforded by $M$, there exists a fixed $bold(S) in GL(d, K)$,
$d=(M:K)$, such that

$ bold(S)bold(U)(g)bold(S)^(-1)=bold(T)(g), quad g in G. $

where $bold(T)(g)$ is given by @eq:composition-series-block-matrix. The point of
the Jordan-Hölder theorem is that the irreducible matrix representations of $G$
associated with some other composition series of $M$ are equivalent to the
${bold(T)_i}$ taken in some order.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Give an example of a reducible module which contains no minimal submodules.
]<exc:reducible-without-minimal-submodule>

#exercise[
  If $M$ is an irreducible $R$-module, then for each non-zero $m in M$ we have
  $M=R m$.
]<exc:irreducible-module-cyclic>

#exercise[
  If $M$ is an $R$-module which may be reducible, and if $m$ is a non-zero
  element of $M$, is the submodule $R m$ necessarily irreducible?
]<exc:cyclic-submodule-irreducibility>

#exercise[
  If $M$ is a finite-dimensional vector space over the field $K$, find a
  composition series for the $K$-module $M$. What are the composition factors?
]<exc:vector-space-composition-series>

#exercise[
  Let $N$ be a submodule of the $R$-module $M$. Show how to obtain a composition
  series for $M$ from composition series for $N$ and $M slash N$.
]<exc:composition-series-extension>

#exercise[
  If the $R$-module $M$ has a composition series, so does each submodule of $M$.
  The composition series of any proper submodule of $M$ is shorter than that of
  $M$.
]<exc:submodule-composition-series>

#exercise[
  Let $M$ be an irreducible $R$-module. Prove that $Hom_R lr((M,M))$ is a
  skewfield. (This result will be referred to as _Schur's lemma_.#idx(
    "Schur's lemma",
    target: [@exc:schur-module-endomorphisms],
  ))
]<exc:schur-module-endomorphisms>

#exercise[
  Every irreducible left $R$-module $M$ is isomorphic to a factor module
  $R slash I$, where $I$ is a maximal left ideal of $R$.
  #hint[@exc:irreducible-module-maximal-ideal][By Exercise
    @exc:irreducible-module-cyclic, $M=R m$
    #source(93)
    for some $m != 0$ in $M$. Then $r -> r m$ is an $R$-homomorphism of the left
    regular module $lmodule(R, R)$ onto $M$ whose kernel is a left ideal in $R$.
  ] <hint:irreducible-module-maximal-ideal>
]<exc:irreducible-module-maximal-ideal>

#exercise[
  Let $M,N$ be non-zero left $R$-modules, both of which have composition series.
  Let $f: M -> N$ be a non-zero $R$-homomorphism of $M$ into $N$. Prove that
  $M,N$ have at least one composition factor in common.
]<exc:nonzero-hom-common-composition-factor>
