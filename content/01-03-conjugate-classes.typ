#import "main-defs.typ": *
#import "statements.typ": *

== Conjugate Classes <sec:conjugate-classes>

Still another important application of the orbit concept is the following, where
$I(G)$ again denotes the group of inner automorphisms of the group $G$:

#definition[
  The orbits of $G$ relative to $I(G)$ are called the _conjugate classes_ #idx(
    "Conjugate classes",
    target: [@sec:conjugate-classes],
  ) of $G$. Elements in the same conjugate class are called _conjugates_ of one
  another. Being orbits, two conjugate classes either are disjoint or coincide.
]<def:conjugate-classes>

In order to determine the number of elements in the conjugate class containing
$x$, we first introduce

#definition[
  The _centralizer of $x$ in $G$_#idx(
    "Centralizer",
    target: [@def:element-centralizer],
  ) is the subgroup

  $ C(x) = {a in G: a x a^(-1) = x}. $
]<def:element-centralizer>

Of course $x in C(x)$.

Now we note that $a x a^(-1) = b x b^(-1)$ if and only if $a in b dot C(x)$.
Thus, the number of distinct conjugates of $x$ is the same as the number of left
cosets of $C(x)$ in $G$. Hence

#claim[
  If $x in G$, there are $[G: C(x)]$ elements in the conjugate class containing
  $x$.
]<prop:conjugacy-class-size>

In particular, $x$ coincides with all its conjugates if and only if $x in C(G)$.
Since every element of $G$ lies in exactly one conjugate class, we may write the
_class equation_#idx("Class equation", target: [@eq:class-equation])

$ [G: 1] = [C(G): 1] + sum_x [G: C(x)] $<eq:class-equation>

where $sum_x$ extends over a set of representatives ${x}$ of the conjugate
classes of $G$ having more than one element.

Let $p$ be a prime. Call $G$ a _$p$-group_#idx("p-group") if $[G: 1]$ is a
positive power of $p$. We may use the class equation to prove

#theorem[
  The center of a $p$-group contains more than one element.
]<th:p-group-center>

#proof[
  Let $[G: 1] = p^n$, $n >= 1$. If the conjugate class of $x$
  #source(21)
  contains more than one element, then $C(x) != G$ and so $p divides [G: C(x)]$.
  The class equation then implies that $p divides [C(G): 1]$.
]

An example that is of importance to us is the determination of the conjugate
classes of $S_n$. If

$ sigma = (y thin sigma y thin sigma^2 y dots.c sigma^(q-1) y) $

is a cycle in $S_n$, we leave it as an exercise to the reader to show that, for
any $pi in S_n$,

$
  pi sigma pi^(-1) =
  (pi y thin pi(sigma y) thin pi(sigma^2 y) dots.c pi(sigma^(q-1) y))
$

is also a cycle in $S_n$ of the same length as $sigma$. Now let $tau in S_n$ be
written as a product of disjoint cycles

$ tau = sigma_1 dots.c sigma_r $<eq:cycle-factorization>

where we put in “cycles” of length 1. Then

$
  pi tau pi^(-1) =
  (pi sigma_1 pi^(-1)) dots.c (pi sigma_r pi^(-1))
$

gives the analogous decomposition of $pi tau pi^(-1)$. This establishes

#claim[
  The cycle factorization of $pi tau pi^(-1)$ is gotten from that of $tau$ by
  letting $pi$ act on the digits in the cycle representation of $tau$.
]<prop:conjugating-cycles>

For example, if

$ tau = (123)(45) quad "and" quad pi = (12)(34), $

then

$ pi tau pi^(-1) = (214)(35). $

A _partition_#idx("Partition of n") of $n$ is an ordered set of integers ${m_i}$
satisfying

$ m_1 + m_2 + dots.c + m_r = n, quad m_1 >= m_2 >= dots.c >= m_r > 0. $

Each $tau in S_n$ gives rise to a partition of $n$ as follows: write $tau$ in
the form of @eq:cycle-factorization in which the ${sigma_i}$ are disjoint cycles
of lengths $m_1, m_2, dots.c, m_r$, arranged in order of decreasing length. Then
@prop:conjugating-cycles shows that each conjugate of $tau$ yields the same
partition of $n$ as $tau$ does.

Conversely, let

$ tau' = sigma'_1 dots.c sigma'_r $

yield the same partition of $n$ as $tau$ does. Then, for each $i$, $sigma_i$ and
$sigma'_i$ have the same length, say

$
  sigma_i = (y_1 y_2 dots.c y_(m_i)), quad
  sigma'_i = (z_1 z_2 dots.c z_(m_i)).
$

For each $i$, define $pi$ on the orbit of $[sigma_i]$ by
$pi(y_1) = z_1, dots.c, pi(y_(m_i)) = z_(m_i)$.
#source(22)
Then $pi in S_n$, and $pi tau pi^(-1) = tau'$. Consequently,

#claim[
  There is a one-to-one correspondence between conjugate classes in $S_n$ and
  partitions of $n$.#idx(
    "Conjugate classes",
    "in Sₙ",
    target: [@prop:symmetric-conjugacy-partitions],
  )
]<prop:symmetric-conjugacy-partitions>

As an analogue of @def:conjugate-classes, we have

#definition[
  Let $H$ be a subgroup of $G$, and let $a in G$. We call the subgroup
  $a H a^(-1)$ a _conjugate of $H$_. Define the _normalizer of $H$ in
  $G$_#idx("Normalizer of H in G", target: [@def:normalizer]) by

  $ N(H) = {a in G: a H a^(-1) = H}. $
]<def:normalizer>

This concept of conjugates does not arise from orbits in $G$, and so it is
possible that distinct conjugates of $H$ will overlap; this is indeed certain to
occur since all conjugates of $H$ contain 1. However, we note that the number of
distinct conjugates of $H$ is given by the index $[G: N(H)]$. Further, $H △ G$
if and only if $G = N(H)$ and, in particular, $H △ N(H)$.

It is also convenient to generalize the concept of centralizer as follows:

#definition[
  Let $H$ be a subgroup of $G$. Define the _centralizer of $H$ in $G$_ #idx(
    "Centralizer of H in G",
    target: [@def:subgroup-centralizer],
  ) by

  $ C_G lr((H)) = {a in G: a h a^(-1) = h quad "for all" quad h in H}. $
]<def:subgroup-centralizer>

Thus $C_G lr((G))$ is just the center of $G$.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $H △ G$, and let $C$ be a conjugate class in $G$. Prove that, if
  $C inter H != emptyset$, then $C subset H$.
]<exc:normal-conjugacy-classes>

#exercise[
  Prove that $C_G lr((H)) △ N(H)$.
]<exc:centralizer-normal-in-normalizer>

#exercise[
  Let $H, K$ be subgroups of $G$. The subgroups $H$ and $k H k^(-1)$, $k in K$,
  are called _$K$-conjugates_. Prove that the number of distinct $K$-conjugates
  of $H$ is exactly

  $ [K: K inter N(H)]. $
]<exc:relative-conjugates>
