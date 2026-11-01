#import "main-defs.typ": *
#import "statements.typ": *

== Abelian Groups <sec:abelian-groups>

Valuable insight toward most problems in group theory comes by testing these
problems on finite abelian groups.#idx(
  "Abelian groups",
  target: [@sec:abelian-groups],
) #idx(
  "Finite abelian groups",
  target: [@sec:abelian-groups],
) This step may be essential for groups which, although they fail to be abelian,
are built up in some simple way from abelian groups. In this section we recall
some of the fundamental properties of finite abelian groups.
#source(23)
For the most part, these properties are special cases of theorems on $Z$-modules
which we shall prove at the beginning of Chapter @ch:algebraic-number-theory.

Let $H_1, dots.c, H_m$ be a finite collection of groups. By the (external)
_direct product_#idx("Direct product", "external")
#idx("External direct product")
$H_1 times dots.c times H_m$ is meant the group consisting of all $m$-tuples
$(h_1, dots.c, h_m)$, $h_1 in H_1, dots.c, h_m in H_m$, with multiplication
defined by

$
  (h_1, dots.c, h_m) dot (h'_1, dots.c, h'_m) =
  (h_1 h'_1, dots.c, h_m h'_m).
$

[If the groups are written additively, we refer instead to the (external)
_direct sum_#idx("External direct sum") $H_1 + dots.c + H_m$.]

Suppose $H$ and $K$ are both subgroups of some group $G$ such that $h k = k h$
for all $h in H$ and $k in K$. Then, setting

$ H K = {h k: h in H, k in K}, $

we see that $H K$ is also a subgroup of $G$. If furthermore $H inter K = {1}$,
it follows that

$ H K ≅ H times K. $

We shall then call $H K$ the (internal) _direct product_ #idx(
  "Direct product",
  "internal",
) of $H$ and $K$ in $G$.
#idx("Internal direct product")

For example, suppose $H$ and $K$ are subgroups such that every element of $H$
commutes with every element of $K$. Suppose also that the orders $[H: 1]$ and
$[K: 1]$ are relatively prime. Then $H inter K = {1}$ since the order of any
element in $H inter K$ must divide both $[H: 1]$ and $[K: 1]$. By the preceding
remarks, we have

$ H K ≅ H times K. $

We give an immediate application of this fact. Let $G$ be a finite abelian group
of order $g$. For each prime $p$, let $G_p$ be the set of elements in $G$ whose
orders are powers of $p$. (Of course $G_p = {1}$, if $p divides.not g$). Then
$G_p$ is a subgroup of $G$, called the _$p$-primary component_#idx(
  "Primary component",
) of $G$. We conclude at once that

$
  G = product_(p divides g) G_p quad
  "(direct product)".
$<eq:primary-decomposition>

We also note that $[G_p: 1] = "power of" p "occurring in" g$. The decomposition
@eq:primary-decomposition is absolutely unique in the sense that, if also

$ G = product H_p, $

a direct product of a finite number of subgroups $H_p$ whose orders are distinct
prime powers, then the ${H_p}$ are the $p$-primary components of $G$.

#source(24)
For many purposes we require a finer decomposition of finite abelian groups. We
first recall that a group $G$ is _indecomposable_ #idx("Indecomposability") if
it admits no non-trivial decomposition $G = G_1 times G_2$. We now state without
proof

#statement("Elementary Divisor Theorem", "th", italic: true)[
  #idx("Elementary divisor theorem", target: [@th:elementary-divisor])
  #enum(
    numbering: "(i)",
    [A finite abelian group is indecomposable if and only if it is cyclic of
      prime power order.],
    [Every finite abelian group $G != {1}$ is a direct product of indecomposable
      groups

      $ G = G_1 times G_2 times dots.c times G_m $
      <eq:elementary-divisor-decomposition>

      where each $G_i$ is cyclic of prime power order $p_i^(a_i)$, $a_i > 0$.
      The collection of orders ${p_1^(a_1), dots.c, p_m^(a_m)}$ constitutes the
      _elementary divisors_ #idx(
        "Elementary divisors",
        "of G",
        target: [@th:elementary-divisor],
      ) of the decomposition @eq:elementary-divisor-decomposition.
      #footnote(numbering: _ => "†")[The primes ${p_i}$ are not necessarily
        distinct.]],
    [Any two decompositions of $G$ into indecomposable groups have the same set
      of elementary divisors.],
  )
]<th:elementary-divisor>

By (iii) we are entitled to speak of the _elementary divisors_ of $G$. Clearly,
two finite abelian groups are isomorphic if and only if they have the same set
of elementary divisors.

We next require the following lemma:

#lemma[
  A direct product $H_1 times dots.c times H_r$ of cyclic groups, whose orders
  ${h_i}$ are powers of distinct primes, is cyclic. Conversely, any finite
  cyclic group is so expressible.
]<lem:coprime-cyclic-product>

#proof[
  We need only use the fact that, if $x$ and $y$ commute and have relatively
  prime orders, the order of $x y$ is the L. C. M. (least common multiple) of
  the order of $x$ and the order of $y$.
]

We now state the second main result on finite abelian groups.

#statement("Invariant Factor Theorem", "th", italic: true)[
  #idx("Invariant factor theorem", target: [@th:invariant-factor])
  Every finite abelian group $G$ is a direct product

  $ G = H_1 times H_2 times dots.c times H_r $
  <eq:invariant-factor-decomposition>

  of non-trivial cyclic groups ${H_i}$, whose orders ${h_i}$ have the property
  that $h_i divides h_(i+1)$, $1 <= i <= r - 1$. If also
  $G = K_1 times dots.c times K_s$ where the ${K_i}$ are non-trivial cyclic
  groups of orders ${k_i}$ such that $k_i divides k_(i+1)$, $1 <= i <= s - 1$,
  then $r = s$ and $h_i = k_i$, $1 <= i <= r$.
]<th:invariant-factor>

We shall prove in this section only that Theorems @th:elementary-divisor and
@th:invariant-factor are equivalent. A proof of Theorem @th:invariant-factor
will be given in § @sec:modules-over-principal-ideal-domains.

Start with the decomposition @eq:elementary-divisor-decomposition. For each
prime $p_i$ dividing $[G: 1]$, let $p_i^(a_i)$ be the highest power of $p_i$
which occurs among the
#source(25)
elementary divisors of $G$. Then, for each $i$, some one of the groups on the
right-hand side of @eq:elementary-divisor-decomposition has the order
$p_i^(a_i)$, say, the group $G_(m_i)$. Set

$ H_r = product_i G_(m_i). $

By @lem:coprime-cyclic-product, $H_r$ is cyclic of order $product p_i^(a_i)$.
Apply the same construction to the remaining ${G_j}$, obtaining a cyclic direct
factor $H_(r-1)$ of order $h_(r-1)$, with $h_(r-1) divides h_r$. Continuing in
this way, we arrive at the decomposition @eq:invariant-factor-decomposition.

To prove uniqueness, we note that by @lem:coprime-cyclic-product each $K_i$ is a
direct product of cyclic groups whose orders are powers of distinct primes. By
the elementary divisor theorem, the collection of all such prime powers (over
all indices $i$) are the elementary divisors of $G$. Because
$k_i divides k_(i+1)$, it follows that $k_s$ is the L. C. M. of the elementary
divisors, $k_(s-1)$ is the L. C. M. of the remaining ones after the highest
power of each prime is removed, and so on. This proves that Theorem
@th:elementary-divisor implies Theorem @th:invariant-factor.

The proof that Theorem @th:invariant-factor implies Theorem
@th:elementary-divisor is straightforward and will be left to the reader.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $G(n)$ be the multiplicative group consisting of those residue classes in
  $Z slash n Z$ whose elements are relatively prime to $n$. Show that
  $[G(n): 1] = phi(n)$ where $phi$ is the Euler $phi$-function. Further, if
  $n = product_i p_i^(a_i)$ where the ${p_i}$ are distinct primes, then

  $ G(n) ≅ product G(p_i^(a_i)) quad "(direct product)". $

  For $p$ an odd prime, $G(p^a)$ is cyclic, and

  $
    G(p^a) ≅ G_1 times G_2, quad
    [G_1: 1] = p - 1, quad [G_2: 1] = p^(a-1).
  $

  On the other hand, $G(2^a)$ is not cyclic for $a > 2$, and

  $
    G(2^a) ≅ G_3 times G_4, quad
    [G_3: 1] = 2, quad [G_4: 1] = 2^(a-2),
  $

  where $G_4$ is cyclic. (See Hecke [@bib:Hecke1923].)
]<exc:units-modulo-n>

#exercise[
  Let $A$ and $B$ be groups whose orders are relatively prime. Prove that every
  subgroup of $A times B$ is of the form $A_1 times B_1$ for some subgroups
  $A_1$ of $A$ and $B_1$ of $B$.
  #hint[@exc:coprime-direct-product-subgroups][Let $H$ be a subgroup of
    $A times B$, and write $h in H$ as $h = a b$. Then $(a b)^([B: 1]) in H$
    implies that $a^([B: 1]) in H$. Since also $a^([A: 1]) in H$, we have
    $a in H$. Thus $a b in H$ if and only if both $a$ and $b$ belong to $H$.
  ] <hint:coprime-direct-product-subgroups>
]<exc:coprime-direct-product-subgroups>
