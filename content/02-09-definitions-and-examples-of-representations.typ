#import "main-defs.typ": *
#import "statements.typ": *

== Definitions and Examples of Representations
<sec:definitions-and-examples-of-representations>

In this section $G$ will denote an arbitrary finite multiplicative group with
identity element 1, and $K$ a field. It is understood that all vector spaces
considered are finite dimensional over $K$; for a vector space $M$, we shall use
the notation $(M: K)$ to denote the dimension of $M$ over $K$. We recall from §
@sec:linear-transformations that $GL(M)$ denotes the group of all invertible
linear transformations of a vector space $M$ onto itself, and that $GL(n, K)$
stands for the group of invertible $n times n$ matrices over $K$.

#definition[
  Let $G$ be a finite group and $M$ a vector space over $K$. A
  _representation_#idx(
    "Finite group, representation of",
    target: [@def:group-representation],
  ) of $G$ with _representation space_#idx(
    "Representation space",
    target: [@def:group-representation],
  ) $M$ is a homomorphism $T: g -> T(g)$ of $G$ into $GL(M)$. Two
  representations $T$ and $T'$ with spaces $M$ and $M'$ are said to be
  _equivalent_#idx(
    "Equivalence",
    "of a representation",
    target: [@def:group-representation],
  ) if there exists a $K$-isomorphism $S$ of $M$ onto $M'$ such that

  $ T'(g) S = S T(g), quad g in G, $

  that is,

  $ T'(g) S m = S T(g)m $

  for all $m in M$ and $g in G$. The dimension $(M: K)$ of $M$ over $K$ is
  called the _degree_#idx(
    "Degree of a representation",
    target: [@def:group-representation],
  ) of $T$ and will be denoted by $deg T$.
]<def:group-representation>

Similarly, we have the concept of a matrix representation.

#definition[
  A _matrix representation_#idx(
    "Matrix representation",
    target: [@def:matrix-representation],
  ) of $G$ of _degree_ $n$ is a homomorphism $bold(T): g -> bold(T)(g)$ of $G$
  into $GL(n, K)$. Two matrix representations $bold(T)$ and $bold(T)'$ are
  _equivalent_ if they have the same degree, say $n$, and if there exists a
  fixed matrix $bold(S)$ in $GL(n, K)$ such that

  $ bold(T)'(g) = bold(S) bold(T)(g) bold(S)^(-1), quad g in G. $
]<def:matrix-representation>

If $T$ is a representation of $G$ with space $M$, then from the homomorphism
property we have

#source(43)
$
  T(a b) = T(a) T(b), quad a, b in G, \
  T(a)^(-1) = T(a^(-1)), \
  T(1) = 1_M
$

where $1_M$ denotes the identity mapping on $M$. The corresponding statements
hold, of course, for matrix representations.

Let $T: G -> GL(M)$ be a representation of $G$, and let ${m_1, dots.c, m_n}$ be
a basis of $M$ over $K$. For each $x in G$, the matrix $bold(T)(x)$ of $T(x)$
with respect to the basis ${m_1, dots.c, m_n}$ is in $GL(n, K)$, and

$ bold(T): x -> bold(T)(x) $

defines a matrix representation of $G$ called a _matrix representation afforded
by $T$_ (or by $M$).
#idx("Matrix representation", "afforded by a representation space")
The representation $T$ affords other matrix representations obtained by
selecting other bases of $M$, but @eq:matrix-basis-change together with
Definition @def:matrix-representation asserts that they are all equivalent.

Before introducing further concepts, we pause to lay firm hold on a number of
important examples of representations. These are intended to serve as concrete
illustrations upon which the reader should test the definitions and theorems to
be developed in the rest of the chapter.

#illustration(title: [Permutation Representations])[
  #idx(
    "Permutation representations",
    target: [@exm:permutation-representations],
  )
  Let $S_n$ be the symmetric group on $n$ symbols, and let

  $ M = K m_1 ⊕ dots.c ⊕ K m_n $

  be an $n$-dimensional vector space over an arbitrary field $K$. For each
  $sigma in S_n$, let $P(sigma) in Hom_K lr((M, M))$ be defined by

  $
    P(sigma)m_i = m_(sigma(i)), quad
    1 <= i <= n.
  $<eq:permutation-representation>

  For any $sigma, tau in S_n$ we have

  $
    P(sigma tau)m_i = m_(sigma tau(i)) = m_(sigma(tau(i)))
    = P(sigma) P(tau)m_i
  $

  for $1 <= i <= n$. Since the ${m_i}$ are a $K$-basis of $M$, we conclude that

  $ P(sigma tau) = P(sigma) P(tau), quad sigma, tau in S_n. $

  Moreover $P(sigma) = 1$ implies $sigma = 1$, which shows that the mapping
  $sigma -> P(sigma)$ is an isomorphism of $S_n$ into $GL(M)$.

  Let $bold(P)(sigma)$ be the matrix of $P(sigma)$ relative to the basis
  ${m_1, dots.c, m_n}$ of $M$. Then $bold(P)(sigma)$ is called a _permutation
  matrix_#idx("Permutation matrix") and is characterized by the property that in
  each row and each column there is just one non-zero entry, which is 1. The
  mapping $sigma -> bold(P)(sigma)$ is an isomorphism
  #source(44)
  of $S_n$ onto the subgroup of permutation matrices in $GL(n, K)$.

  Now let $G$ be an arbitrary group for which there exists a homomorphism
  $phi: G -> S_n$ for some $n$. Then the composite mapping

  $ T: x -> phi(x) -> P(phi(x)) $

  of $G$ into $GL(M)$ is a representation of $G$ with representation space $M$,
  and

  $ bold(T): x -> phi(x) -> bold(P)(phi(x)) $

  is a matrix representation of $G$ by permutation matrices.

  In particular, let $G$ be a group of order $n$. By Cayley's theorem (§
  @sec:subgroups-factor-groups), there is an isomorphism $phi: G -> S_n$ given
  by $x -> x_L$. Hence the mapping

  $ R: x -> P(x_L), quad x in G, $

  is an isomorphism of $G$ into $GL(M)$. We shall refer to $R$ as the _regular
  representation_#idx("Regular representation")#idx(
    "Regular matrix representation",
  ) of $G$; it is the most important example of a representation of a group. Let
  us describe this representation as explicitly as possible.

  Suppose that $G = {x_1, dots.c, x_n}$ is a finite group of order $n$, and let
  $M$ be an $n$-dimensional space with $K$-basis ${m_1, dots.c, m_n}$. In order
  to determine $R(x)$ for $x in G$, we proceed as follows: For each $i$,
  $1 <= i <= n$, there is a unique $j$, $1 <= j <= n$, such that

  $ x x_i = x_j. $<eq:regular-permutation-indices>

  Then we have

  $ R(x)m_i = m_j $

  whenever $i, j$ are related by @eq:regular-permutation-indices. The matrix
  representation $bold(R)$ afforded by $M$ relative to the basis
  ${m_1, dots.c, m_n}$ is called the _regular matrix representation_ of $G$. For
  each $i$, $1 <= i <= n$, the $i$th column of $bold(R)(x)$ consists of zeros
  except for an entry of 1 in the $j$th row, where $i$ and $j$ are related by
  @eq:regular-permutation-indices. We note that, as a consequence of the
  preceding discussion, it is unnecessary to check that $bold(R)$ is a
  representation of $G$.

  As an illustration of this concept, let $G = {1, x, dots.c, x^(n-1)}$ be a
  cyclic group of order $n$. Then the regular matrix representation $bold(R)$ of
  $G$ maps $x$ onto the matrix

  #source(45)
  $
    bold(R)(x) = mat(
      0, 0, dots.c, 0, 1;
      1, 0, dots.c, 0, 0;
      0, 1, dots.c, 0, 0;
      dot, dot, dots.c, dot, dot;
      0, 0, dots.c, 1, 0;
    ),
  $

  and we have

  $ bold(R)(x^i) = bold(R)(x)^i, quad 1 <= i <= n - 1. $

  Evidently, in order to specify a matrix representation of an arbitrary group
  $G$, it is sufficient to give the matrices which correspond to a set of
  generators of $G$. For example, in order to give the regular matrix
  representation $bold(R)$ of the symmetric group

  $ S_3 = {1, (12), (13), (23), (123), (132)}, $

  it is enough to give $bold(R)((12))$ and $bold(R)((123))$, since $(12)$ and
  $(123)$ generate the group. For them we have

  $
    bold(R)((12)) = mat(
      0, 1, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 1;
      0, 0, 0, 0, 1, 0;
      0, 0, 0, 1, 0, 0;
      0, 0, 1, 0, 0, 0;
    ),
  $

  $
    bold(R)((123)) = mat(
      0, 0, 0, 0, 0, 1;
      0, 0, 0, 1, 0, 0;
      0, 1, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0;
      1, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0;
    ).
  $

  As a matter of fact, these matrices may be read off from a suitably arranged
  group table. We may observe that $bold(R)(x)$ has an entry 1 at position
  $(j, i)$ if and only if $x_j x_i^(-1) = x$. Let us therefore construct a table
  the first column of which lists the elements $x_1, dots.c, x_n$ and the first
  row of which lists their inverses $x_1^(-1), dots.c, x_n^(-1)$. If the element
  at position $(j, i)$ is $x_j x_i^(-1)$, the matrix $bold(R)(x)$ is gotten by
  putting a 1 wherever $x$ occurs in this table and a zero elsewhere. For the
  group $S_3$ we have

  #source(46)
  #table(
    columns: 6,
    align: center,
    stroke: none,
    $1$, $(12)$, $(13)$, $(23)$, $(132)$, $(123)$,
    $(12)$, $1$, $(132)$, $(123)$, $(13)$, $(23)$,
    $(13)$, $(123)$, $1$, $(132)$, $(23)$, $(12)$,
    $(23)$, $(132)$, $(123)$, $1$, $(12)$, $(13)$,
    $(123)$, $(13)$, $(23)$, $(12)$, $1$, $(132)$,
    $(132)$, $(23)$, $(12)$, $(13)$, $(123)$, $1$,
  )

  From this, we may at once read off the matrices $bold(R)((12))$ and
  $bold(R)((123))$. Conversely, knowledge of $bold(R)$ enables us to reconstruct
  the group table.
]<exm:permutation-representations>

#illustration(title: [The Cyclic Group])[
  #idx("Cyclic group", target: [@exm:cyclic-representations])
  Let $G$ be a cyclic group generated by an element $x$ of order $n$. A matrix
  representation of $G$ is determined by the image $bold(X)$ of $x$, and we
  observe that $bold(X)$ may be chosen to be any square matrix satisfying

  $ bold(X)^n = I quad "(I = identity matrix)". $

  For example, let $K$ be a field containing an $n$th root of unity $zeta$ (see
  § @sec:cyclotomic-fields on cyclotomic fields). Then

  $ x -> (zeta), quad x^i -> (zeta^i), quad 1 <= i <= n, $

  defines a matrix representation of $G$ of degree 1.

  More generally suppose that $K$ contains $n$ distinct $n$th roots of unity,
  say $zeta_1, dots.c, zeta_n$. (This will be the case only if the
  characteristic of $K$ does not divide $n$.) Then the mapping

  $
    x -> bold(T)(x) = op("diag")
    lr({zeta_1^(-1), dots.c, zeta_n^(-1)})
  $

  defines a matrix representation of $G$ of degree $n$. An easy computation
  shows, moreover, that

  $ bold(R)(x) bold(S) = bold(S) bold(T)(x) $<eq:cyclic-regular-diagonalization>

  where $bold(R)(x)$ is the matrix defined in Example
  @exm:permutation-representations and

  $
    bold(S) = mat(
      zeta_1, dots.c, zeta_n;
      zeta_1^2, dots.c, zeta_n^2;
      dot, , dot;
      zeta_1^n, dots.c, zeta_n^n;
    ).
  $

  Then $|bold(S)|$ is a Van der Monde determinant, #idx(
    "Van der Monde determinant",
  ) and we have

  $
    |bold(S)| = plus.minus zeta_1 dots.c zeta_n
    product_(1 <= i < j <= n) (zeta_i - zeta_j).
  $

  This is different from zero since the ${zeta_i}$ are distinct, and
  consequently
  #source(47)
  $bold(S)$ is invertible. The formula @eq:cyclic-regular-diagonalization
  asserts that the representation $bold(T)$ is equivalent to the regular matrix
  representation of $G$.

  As another illustration, let $G = [x]$ be a cyclic group of prime order $p$,
  and let $K$ be a field of characteristic $p$. Then

  $ bold(X) = mat(1, 1; 0, 1) $

  has the property that $bold(X)^p = I$, and the mapping

  $ x -> bold(X) $<eq:modular-cyclic-jordan-representation>

  defines a matrix representation of $G$ of degree 2.
]<exm:cyclic-representations>

#illustration[
  Let $G$ be the group of symmetries of the square, that is, the dihedral group
  of order 8. Then $G$ has two generators $a$ and $b$ which satisfy the
  relations

  $
    a^4 = 1, quad b^2 = 1, quad b a b^(-1) = a^(-1)
    quad "or" quad (a b)^2 = 1.
  $

  Because all other relations involving $a$ and $b$ are consequences of those we
  have listed, in order to specify a matrix representation of $G$ it is
  sufficient to find matrices $bold(T)(a)$ and $bold(T)(b)$ such that

  $
    bold(T)(a)^4 = 1, quad bold(T)(b)^2 = 1, quad "and" quad
    (bold(T)(a) bold(T)(b))^2 = 1.
  $<eq:dihedral-matrix-relations>

  It is a good exercise for the reader to convince himself that, if $bold(T)(a)$
  and $bold(T)(b)$ do satisfy @eq:dihedral-matrix-relations, then

  $ a^i b^j -> bold(T)(a)^i bold(T)(b)^j $

  is a homomorphism of $G$. We list now some pairs of matrices which satisfy
  @eq:dihedral-matrix-relations and hence define representations of $G$.

  $
    bold(T)(a) = mat(0, -1; 1, 0), quad
    bold(T)(b) = mat(0, 1; 1, 0),
  $

  $
    bold(V)(a) = mat(0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0),
    quad bold(V)(b) = mat(0, 1, 1, 0; 1, 0, 0, -1; 0, 0, 0, 1; 0, 0, 1, 0).
  $

  If $char K != 2$, the reader may verify that there exists an invertible
  $4 times 4$ matrix $bold(S)$ such that

  $
    bold(S) bold(V)(a) bold(S)^(-1) = mat(
      delim: "[",
      bold(T)(a), 0; 0, bold(T)(a)
    ),
  $

  and

  #source(48)
  $
    bold(S) bold(V)(b) bold(S)^(-1) = mat(
      delim: "[",
      bold(T)(b), 0; 0, bold(T)(b)
    ).
  $

  The method used in Example @exm:dihedral-square-representations can be used to
  construct representations of any group for which we know the generators and a
  complete set of relations which the generators satisfy. The importance of
  knowing all the relations should be obvious to the reader; in fact, one can
  easily find matrices $bold(X)$ and $bold(Y)$ such that
  $bold(X)^4 = bold(Y)^2 = 1$ but for which $a -> bold(X)$, $b -> bold(Y)$
  cannot be extended to a representation of the group $G$ of Example
  @exm:dihedral-square-representations. Because questions concerning generators
  and relations can often be troublesome, the most fruitful approach to group
  representations, as we shall see, seems to be the analysis of the regular
  representation and representations constructed in some way from it.
]<exm:dihedral-square-representations>

#illustration(title: [One-Dimensional Representations])[
  #idx(
    "One-dimensional representations",
    target: [@exm:one-dimensional-representations],
  )
  Let $G$ be a finite group with identity element 1, and let $K$ be a field. We
  shall determine all one-dimensional $K$-representations of $G$, that is, all
  maps $T: G -> K$ such that

  $
    T(x y) = T(x) T(y), quad x, y in G, quad
    T(1) = 1.
  $<eq:one-dimensional-representation>

  For $x in G$, we have at once $T(x^(-1)) = T(x)^(-1)$.

  Now let $G'$ be the commutator subgroup of $G$. Then $G'$ is generated by the
  elements ${x y x^(-1) y^(-1): x, y in G}$, and $G slash G'$ is abelian. If $T$
  is any one-dimensional representation of $G$, then

  $ T(x y x^(-1) y^(-1)) = T(x) T(y) {T(x)}^(-1) {T(y)}^(-1) = 1, $

  so that $T$ maps every element of $G'$ onto the unity element of $K$.
  Consequently, $T$ induces a map $overline(T): G slash G' -> K$ by means of

  $ overline(T)(x G') = T(x), quad x in G. $<eq:one-dimensional-abelianization>

  Conversely, starting with a one-dimensional representation $overline(T)$ of
  $G slash G'$ in $K$, equation @eq:one-dimensional-abelianization serves to
  define such a representation $T$ of $G$. Different $T$'s yield different
  $overline(T)$'s, and conversely (see Exercise
  @exc:one-dimensional-equivalence). Therefore there is a one-to-one
  correspondence, given by @eq:one-dimensional-abelianization, between the
  distinct one-dimensional $K$-representations $T$ of $G$ and the distinct
  one-dimensional $K$-representations $overline(T)$ of $G slash G'$.

  We are thus faced with the following problem:

  #idx("Finite abelian groups", target: [@exm:one-dimensional-representations])

  _Given a finite abelian group $H$ of order $h$ and a field $K$ of
  characteristic $p$, determine all one-dimensional $K$-representations of $H$._

  To solve this problem, we use Theorem @th:elementary-divisor on the structure
  #source(49)
  of finite abelian groups. We may write

  $
    H = H_1 times dots.c times H_m, quad
    [H_i: 1] = h_i = p_i^(a_i), quad p_i "prime",
  $

  where each $H_i$ is a cyclic group generated by an element $x_i$ of order
  $h_i$; clearly, $h = h_1 dots.c h_m$. Because of
  @eq:one-dimensional-representation, the representation $T$ is completely
  determined by the values $T(x_1), dots.c, T(x_m)$. These values may be chosen
  independently of one another as long as they satisfy the relations

  $ {T(x_i)}^(h_i) = 1. $

  Thus, $T$ is completely determined by an $m$-tuple

  $
    {omega_1, dots.c, omega_m}, quad omega_i in K,
    omega_i^(h_i) = 1,
  $

  by setting $T(x_i) = omega_i$ for $1 <= i <= m$; conversely, each such
  $m$-tuple gives a representation of $H$ in $K$.

  If the field $K$ is such that the polynomial $X^n - 1$ splits into linear
  factors in $K$, then $K$ contains all $n$th roots of 1. We use the notation
  “$root(n, 1) in K$” to denote this fact. If $p divides.not n$, the equation
  $X^n = 1$ has no repeated roots in $K$, and so if $root(n, 1) in K$, then $K$
  contains precisely $n$ distinct $n$th roots of 1.

  Let $q = "L.C.M."(h_1, dots.c, h_m)$; then $q$ is the smallest positive
  integer such that $x^q = 1$ for all $x in H$, where 1 now denotes the identity
  element of $H$. We call $q$ the _exponent_ #idx("Exponent of a group") of $H$.
  Every $q$th root of 1 is expressible as a product of $h_i$th roots of 1
  $(i = 1, dots.c, m)$; on the other hand, every $h_i$th root of 1 is equal to
  some $q$th root of 1. Hence we see that $root(q, 1) in K$ if and only if each
  $root(h_i, 1) in K$, $i = 1, dots.c, m$.

  #theorem[
    Let $H$ be a finite abelian group of exponent $q$, and let $K$ have
    characteristic $p$, where $p divides.not q$. Then there are exactly $[H: 1]$
    distinct one-dimensional $K$-representations of $H$ if $root(q, 1) in K$.
    However, if $root(q, 1) in.not K$, there are fewer than $[H: 1]$ such
    $K$-representations of $H$.
  ]<th:one-dimensional-abelian-count>

  #proof[
    Assume to begin with that $root(q, 1) in K$. Then each $root(h_i, 1) in K$,
    and so (using the previously defined notation) each $omega_i$ can take on
    $h_i$ distinct possible values in $K$, namely, the $h_i$ distinct roots of
    $X^(h_i) = 1$. There are thus $product_i h_i$ one-dimensional
    $K$-representations of $H$, given by

    $ T(x_1) = omega_1, quad dots.c, quad T(x_m) = omega_m. $

    On the other hand, $root(q, 1) in.not K$ implies that some equation
    $X^(h_i) = 1$
    #source(50)
    does not have all its roots in $K$, and so some $omega_i$ is restricted to
    fewer than $h_i$ possible values in $K$. Hence in this case there are fewer
    than $product_i h_i$ one-dimensional $K$-representations of $H$. This
    completes the proof.
  ]

  We may remark that, if $p divides q$, then $p divides h_i$ for some $i$, and
  in this case $X^(h_i) = 1$ has fewer than $h_i$ distinct roots. Therefore, we
  have shown:

  #corollary[
    If $p divides q$, then $H$ has fewer than $[H: 1]$ distinct one-dimensional
    representations in $K$.
  ]<cor:modular-one-dimensional-count>
]<exm:one-dimensional-representations>

#heading(level: 3, numbering: none, outlined: false)[Exercise]

#exercise[
  Prove that two one-dimensional representations are equivalent if and only if
  they are identical as mappings.
]<exc:one-dimensional-equivalence>
