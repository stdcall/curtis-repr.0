#import "main-defs.typ": *
#import "statements.typ": *

== Group Algebras of Finite Representation Type
<sec:group-algebras-of-finite-representation-type>

#idx(
  "Finite representation type",
  "group algebras of",
  target: [@sec:group-algebras-of-finite-representation-type],
)

#source(443)
In this section, $G$ denotes a finite group and $K$ any field whose
characteristic $p$ divides $[G:1]$. Then $K G$ is a non-semi-simple algebra.
Although we have some information about the principal indecomposable modules of
$K G$, we have little information about the number of other indecomposable
$K G$-modules or their dimensions. We say that $K G$ has _#idx(
  "Finite representation type",
  "definition of",
)finite representation type_ if there exist only a finite number of
non-isomorphic indecomposable $K G$-modules, and has _#idx(
  "Bounded representation type",
  "definition of",
)bounded representation type_ if the dimensions of the indecomposable
$K G$-modules are bounded. The next result shows that for group algebras, the
two notions are equivalent. Whether the same is true for finite dimensional
algebras in general is an unsolved problem (see, however, Jans [@bib:Jans1957],
and Curtis and Jans [@bib:Curtis1965]).

#theorem(title: [Higman [@bib:Higman1954b]; Kasch, Kneser, Kupisch
  [@bib:Kasch1957]])[
  Let $G$ be a finite group and $K$ a field of characteristic $p > 0$. If the
  $p$-Sylow subgroups of $G$ are cyclic, there are at most $[G:1]$
  non-isomorphic indecomposable $K G$-modules. If $G$ has a non-cyclic $p$-Sylow
  subgroup, there are indecomposable $K G$-modules of arbitrarily large
  dimension.
]<th:finite-representation-type-cyclic-sylow>

#proof[
  By way of introduction, we note that, because the $p$-Sylow subgroups are all
  conjugate, one is cyclic if and only if all are cyclic.

  Now let $P$ be a fixed $p$-Sylow subgroup of $G$, and suppose $P$ is cyclic
  with generator $b$ of order $p^s$. We require first the following lemma:
]

#lemma[
  Let $P = [b]$ be a cyclic group of order $p^s$, $s >= 1$, and let $K$ be any
  field of characteristic $p$. Then $K P$ has exactly $p^s$ indecomposable
  non-isomorphic modules, whose dimensions are $1,2,dots,p^s$.
]<lem:cyclic-p-group-indecomposable-dimensions>

#proof[
  First, let $M$ be an indecomposable $K P$-module, and let $B$ be the linear
  transformation on $M$ corresponding to $b$. Then
  $ B^(p^s) - 1 = (B-1)^(p^s) = 0, $
  so that $B$ has a minimum polynomial $(X-1)^k$ for some $k <= p^s$. Since $M$
  is an indecomposable $K P$-module, $M$ is by
  Exercise~@exc:linear-transformation-elementary-divisors, a cyclic
  $K[B]$-module and $[M:K] = k$. Two indecomposable $K P$-modules are isomorphic
  if and only if they have the same dimension. Finally, for each $k <= p^s$,
  there exists a cyclic indecomposable transformation $B$ whose minimum
  polynomial is $(X-1)^k$, and for this $B$ we have $B^(p^s) = 1$. Therefore
  $K P$ has an indecomposable module of dimension #source(444) $k$ for each $k$,
  $1 <= k <= p^s$. This completes the proof of Lemma
  @lem:cyclic-p-group-indecomposable-dimensions.
]

#proof(head: none)[
  Now we can prove the first statement of the theorem. Let $M$ be any
  indecomposable $K G$-module. By Theorems @th:sylow-relative-injectivity and
  @th:relative-injective-characterizations, $M$ is a component of $(M_P)^G$. It
  follows from the Krull-Schmidt theorem that $M$ is a $K G$-component of $L^G$
  for some indecomposable $K P$-component $L$ of $M_P$, and in particular we
  have
  $ (M:K) >= (L:K). $
  Now let ${N_i}$ be a full set of indecomposable $K P$-modules such that
  $(N_i:K) = i$, $1 <= i <= p^s = [P:1]$, constructed as in the preceding lemma.
  The preceding argument shows that every indecomposable $K G$-module $M$
  appears as a component of dimension greater than or equal to $j = (N_j:K)$ of
  some induced module $N_j^G$, $1 <= j <= p^s$. Since
  $ (N_j^G:K) = [G:P](N_j:K) = j[G:P], $
  there are at most $[G:P]$ non-isomorphic $K G$-components of $N_j^G$ of
  dimension greater than or equal to $j$. Therefore the total number of
  non-isomorphic indecomposable $K G$-modules does not exceed
  $ p^s [G:P] = [G:1], $
  and the first part of the theorem is proved.

  Conversely, suppose $G$ has a non-cyclic $p$-Sylow subgroup $P$. Let $L$ be an
  indecomposable $K P$-module. By Theorem
  @th:induction-restriction-original-summand, $L$ is $K P$-isomorphic to a
  $K P$-component of $L^G$. Therefore, by the Krull-Schmidt theorem, $L^G$ has a
  $K G$-component of dimension greater than or equal to $(L:K)$. It follows
  that, if we can find indecomposable $K P$-modules of arbitrarily high
  dimension, $K G$ will also be of unbounded representation type, and the
  theorem will be proved.

  Thus we may assume that $G$ itself is a non-cyclic $p$-group. By
  @prop:noncyclic-p-quotient, $G$ has a factor group $G/H ≅ A times A$, where
  $A$ is a cyclic group of order $p$. Since every indecomposable $K(G/H)$-module
  is also an indecomposable $K G$-module, we have reduced the problem to proving
  the following lemma.
]

#lemma[
  Let $G = [a] times [b]$ where $a$ and $b$ both have order $p$, and let $K$ be
  a field of characteristic $p$. Then $K G$ has an indecomposable module of
  dimension $2 n+1$ for every positive integer $n$.
]<lem:elementary-abelian-rank-two-odd-indecomposables>

#proof[
  (Heller and Reiner [@bib:Heller1961b]) Let $M$ be a vector space over $K$ with
  basis ${x_0,x_1,dots,x_n: y_1,dots,y_n}$. Define
  $
    cases(
      a x_i = b x_i = x_i\, quad & 0 <= i <= n\;,
      (a-1)y_i = x_i\, quad & 1 <= i <= n\;,
      (b-1)y_i = x_(i-1)\, quad & 1 <= i <= n.,
    )
  $
  <eq:rank-two-odd-module-action>
  #source(445)
  We leave to the reader the easy computation that shows that $M$ is a
  $K G$-module. Let
  $ M = X ⊕ Y, $
  where $X$ is the $K$-subspace spanned by ${x_0,dots,x_n}$ and $Y$ is spanned
  by ${y_1,dots,y_n}$. Let $pi$ be the projection of $M$ onto the subspace $Y$.
  Equations @eq:rank-two-odd-module-action imply that left multiplications by
  $a-1$ and by $b-1$ both map $Y$ isomorphically into $X$, and send $X$ into
  $(0)$.

  Now suppose that $M$ is decomposable, and let
  $ M = M_1 ⊕ M_2 $
  where $M_1$ and $M_2$ are non-zero $K G$-submodules. Let
  $ (pi(M_1):K) = r $
  for some $r$, $1 <= r <= n$. Then $(a-1)M_1 subset M_1$, and
  $(a-1)M_1 = (a-1)pi(M_1)$ so that $((a-1)M_1:K) = r$. Moreover, $(b-1)M_1$
  contains at least one vector not in $(a-1)M_1$. Therefore
  $
    (M_1:K) >= 2 r+1, quad 0 <= r <= n.#footnote(numbering: _ => "*")[
      The inequality is trivially true if $r = 0$, since $M_1 != 0$.
    ]
  $
  <eq:rank-two-summand-dimension-bound>
  A corresponding inequality holds for $M_2$. Now let
  $ (pi(M_1):K) = r, quad (pi(M_2):K) = s. $
  Then $r+s >= n$, and
  $ (M_1:K) >= 2 r+1, quad (M_2:K) >= 2 s+1. $
  Therefore
  $ (M:K) >= 2(r+s)+2 >= 2 n+2 $
  which is impossible since $(M:K) = 2 n+1$. Therefore $M$ is an indecomposable
  $K G$-module. This completes the proof of Lemma
  @lem:elementary-abelian-rank-two-odd-indecomposables as well as the proof of
  Theorem @th:finite-representation-type-cyclic-sylow.
]

We conclude this section with another theorem by Kasch, Kneser, and Kupisch
[@bib:Kasch1957].

#theorem[
  Let $G$ be a finite group with a cyclic $p$-Sylow subgroup $P$, and let $K$ be
  a field of characteristic $p$. Then $K G$ has exactly $[G:1]$ non-isomorphic
  indecomposable modules if and only if $P triangle G$, $G/P$ is abelian, and
  $K$ contains a primitive $m$th root of $1$, where $m$ is the exponent of
  $G/P$.
]<th:cyclic-sylow-maximal-indecomposable-count>

#proof[
  Let ${N_i}$ be a full set of indecomposable $K P$-modules, where
  $(N_i:K) = i$, $1 <= i <= p^s = [P:1]$. From the proof of Theorem
  @th:finite-representation-type-cyclic-sylow, there exist $[G:1]$ different
  indecomposable $K G$-modules if and only if for each $i$, $1 <= i <= p^s$,
  $N_i^G$ is a direct sum of $[G:P]$ non-isomorphic #source(446)indecomposable
  $K G$-modules of dimension $i$. If this happens, then in particular there are
  $[G:P]$ distinct one-dimensional representations of $G$. The intersection of
  the kernels of these representations contains $P$, since $K$ has
  characteristic $p$, and has index greater than or equal to $[G:P]$. It follows
  that $P triangle G$, $G/P$ is abelian, and $K$ contains a primitive $m$th root
  of $1$, where $m$ is the exponent of $G/P$.

  Suppose, conversely, that these conditions are satisfied; let $P = [b]$, and
  let $N = K G(1-b)$. For all $g in G$, we have
  $
    (1-b)g & = g(1-g^(-1)b g) = g(1-b^j) quad ("for some" j) \
           & = g(1+b+dots+b^(j-1))(1-b) in K G(1-b),
  $
  and therefore
  $ N = K G(1-b) = (1-b)K G. $
  Since $(1-b)^(p^s) = 0$, it follows that $N$ is a nilpotent two-sided ideal in
  $K G$. Let $f$ be the natural mapping of $G -> G/P$; then $f$ defines a
  homomorphism $tilde(f): K G -> K(G/P)$ whose kernel contains $N$ and has
  dimension $[G:1]-[G:P] = [G:P]([P:1]-1)$. It is clear that $N$ contains at
  least $[G:P]([P:1]-1)$ linearly independent elements, namely,
  ${x_j lr((b^i-1))}$, $1 <= j <= [G:P]$, $1 <= i < p^s$, where the ${x_j}$ are
  coset representatives of $P$ in $G$. It follows that $N$ is the kernel of
  $tilde(f)$, and we have $(K G)/N ≅ K(G/P)$. Since $K(G/P)$ is semi-simple,
  $N = rad K G$, and all the irreducible $K G$-modules are irreducible
  $K(G/P)$-modules, and are one-dimensional since $K$ is a splitting field for
  $G/P$. Set $A = K G$, and let $A e_1,dots,A e_t$ be a complete set of
  non-isomorphic principal indecomposable modules for $K G$. Then $t = [G:P]$,
  and by Theorem @th:frobenius-split-multiplicity, each $A e_i$ appears exactly
  once as a component of the left regular module. Each module $A e_i$ has a
  composition series
  $
    A e_i = M_(i d_i) supset M_(i,d_i-1) supset dots supset M_(i 1)
    supset 0, quad d_i = (A e_i:K),
  $
  where each composition factor $M_(i j)/M_(i,j-1)$ is one-dimensional over $K$.
  Since $K G$ is a quasi-Frobenius ring, $M_(i 1)$ is the unique minimal
  subideal of $A e_i$. Therefore all the modules $M_(i j)$ are indecomposable.
  We show finally that no two distinct modules $M_(i j)$ are isomorphic. Since
  the second index $j = (M_(i j):K)$, $M_(i j) ≅ M_(k l)$ implies that $j = l$.
  We then have $M_(i j) ≅ M_(k j)$ implying $M_(i 1) ≅ M_(k 1)$. Since $K G$ is
  a quasi-Frobenius ring, we can apply Theorem
  @th:quasi-frobenius-socle-indecomposables to deduce that $M_(i 1) ≅ M_(k 1)$
  implies $i = k$. We have proved that there exist
  $sum_(i=1)^t (A e_i:K) = [G:1]$ distinct indecomposable modules, and the proof
  of Theorem @th:cyclic-sylow-maximal-indecomposable-count is completed.
]

#heading(level: 3, numbering: none, outlined: false)[Exercise]

#source(447)
#exercise[
  (See Wallace [@bib:Wallace1962a].) Let $P$ be a normal $p$-Sylow subgroup of a
  finite group $G$, and let $K$ be a field of characteristic $p$. Prove that
  $ N = sum_(y in P, y != 1) (y-1)K G $
  coincides with $rad K G$ and that $(N:K) = [G:P]([P:1]-1)$.
  #hint[@exc:normal-sylow-group-algebra-radical][
    Prove that $T = sum_(y in P,y != 1) K(y-1)$ is a subalgebra of $K G$ having
    a nilpotent basis, so that $T$ is nilpotent by Theorem
    @th:wedderburn-nilpotent-basis and Exercise
    @exc:nilpotent-basis-arbitrary-field. Then prove $N = T dot K G = K G dot T$
    and hence that $N$ is a nilpotent two-sided ideal in $K G$. Finally, prove
    as in Theorem @th:cyclic-sylow-maximal-indecomposable-count that
    $(K G)/N ≅ K(G/P)$. The dimension of $N$ is determined as in the argument of
    Theorem @th:cyclic-sylow-maximal-indecomposable-count.
  ]<hint:normal-sylow-group-algebra-radical>
]<exc:normal-sylow-group-algebra-radical>
