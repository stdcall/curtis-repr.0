#import "main-defs.typ": *
#import "statements.typ": *

== Subgroups and Factor Groups <sec:subgroups-factor-groups>

We apply the principles of orbit decomposition and invariance to the case where
the set upon which the permutations act is itself a group $G$. We shall single
out various subgroups#idx("Subgroups", target: [@sec:subgroups-factor-groups])
of the full permutation group $P(G)$ and study orbits and invariance relative to
these subgroups.

For any element $a in G$, let $a_L in P(G)$ be the mapping

$ a_L: x -> a x, quad x in G. $

Call this map a _left multiplication_#idx("Left multiplication") of $G$; the set
of all left multiplications forms a subgroup $G_L$ of $P(G)$, by virtue of

$ a_L b_L = (a b)_L, quad a_L^(-1) = (a^(-1))_L, quad a, b in G. $

Cayley's theorem asserts that the map $a -> a_L$, $a in G$, is an isomorphism of
$G$ onto $G_L$.

Analogously, define for $a in G$ the map

$ a_R: x -> x a, quad x in G. $

Then $a -> a_R$, $a in G$, gives an anti-isomorphism of $G$ onto the subgroup
$G_R$ of $P(G)$. We note also that

$ a_L b_R = b_R a_L, quad a, b in G. $

Now let $H$ be a subgroup of $G$, and let $H_L$ and $H_R$ be the sets of left
and right multiplications determined by the elements of $H$.

#definition[
  The orbits of $G$ relative to $H_L$ are called _right cosets_ #idx(
    "Right cosets",
    target: [@def:cosets],
  ) of $H$ in $G$, those relative to $H_R$, _left cosets_.#idx(
    "Left cosets",
    target: [@def:cosets],
  )
]<def:cosets>

In order to determine the cosets more explicitly, it is convenient
#source(16)
to define multiplication of subsets $A$ and $B$ of $G$ by

$ A B = {a b: a in A, b in B}. $

Likewise, define

$ A^(-1) = {a^(-1): a in A}. $

Now let $x in G$; the orbit of $G$ relative to $H_R$ containing $x$ is then
$x H$. Similarly, the right coset containing $x$ is $H x$. Since cosets are
orbits, any two left cosets either are disjoint or coincide. If $x H$ and $y H$
are left cosets, the equation

$ (y x^(-1))_L x H = y H $

shows that $x H$ and $y H$ have the same cardinal number. If $G$ is a finite
group, we can decompose $G$ into a union of disjoint left cosets, say,

$ G = x_1 H union x_2 H union dots.c union x_r H. $<eq:left-coset-decomposition>

The number $r$ of distinct left cosets of $H$ in $G$ is called the _index of $H$
in $G$_#idx("Index of H in G") and is denoted by $[G: H]$. In keeping with this
notation, we use $[G: 1]$ to denote the number of elements in $G$. From
@eq:left-coset-decomposition we deduce Lagrange's theorem:

$ [G: 1] = [G: H][H: 1]. $<eq:lagrange>

The one-to-one mapping $g -> g^(-1)$, $g in G$, carries the left coset $x H$
onto the right coset $H x^(-1)$ and effects a one-to-one transformation of the
collection of left cosets onto the collection of right cosets. Therefore
$[G: H]$ is also the number of distinct right cosets of $H$ in $G$.

More generally, let $H$ and $K$ be a pair of subgroups of $G$. Because

$ h_L k_R = k_R h_L, quad h in H, k in K, $

it follows that $H_L K_R$ is a subgroup of $P(G)$. The orbits of $G$ relative to
$H_L K_R$ are called the _$(H, K)$-double cosets_ in $G$. #idx("Double cosets")
Being orbits, distinct double cosets are disjoint. The $(H, K)$-double coset
containing $x$ is just $H x K$. A finite group $G$ also has a decomposition into
disjoint double cosets, say,

$ G = H x_1 K union dots.c union H x_s K. $

However, as we shall see, different double cosets may have different cardinal
numbers. For example, let

$ G = S_3, quad H = {1, (12)}, quad K = {1, (13)}. $

#source(17)
Then the $(H, K)$-double cosets in $G$ are

$ H dot 1 dot K = {1, (12), (13), (132)}, $
$ H dot (23) dot K = {(23), (123)}. $

In general, the number of double cosets need not divide $[G: 1]$.

As our next application of orbits and invariance, we shall consider the
automorphisms of a group $G$. An _automorphism_#idx("Automorphism") of $G$ is an
element $alpha in P(G)$ such that

$ alpha(x y) = alpha(x) alpha(y), quad x, y in G. $

Thus $alpha$ is an isomorphism of $G$ onto $G$. The set of all automorphisms
forms a subgroup $A(G)$ of $P(G)$. Contained in $A(G)$ are the inner
automorphisms ${i_a, a in G}$, defined by

$ i_a: x -> a x a^(-1), quad x in G. $

We have

$ i_a i_b = i_(a b), quad i_a^(-1) = i_(a^(-1)), quad a, b in G, $

which shows that the set $I(G)$ of all inner automorphisms of $G$ is a subgroup
of $A(G)$.

#definition[
  A subgroup $H$ of $G$ which is invariant relative to $I(G)$ is called a
  _normal subgroup_#idx("Normal subgroup", target: [@def:normal-subgroup]) of
  $G$ (notation: $H △ G$).
]<def:normal-subgroup>

In other words; $H$ is normal in $G$ if and only if

$ a H a^(-1) subset H quad "for all" quad a in G. $

This assertion is easily seen to be equivalent to the statement

$ a H a^(-1) = H, quad a in G, $

and this, in turn, to the important relation

$ a H = H a, quad a in G. $

Thus $H$ is normal in $G$ if and only if every right coset is a left coset, and
vice versa.

If $H$ is a normal subgroup of $G$, we have

$ (x H)(y H) = x y H, quad x, y in G, $

and it follows that, relative to set multiplication, the cosets of $H$ in $G$
form a group. This group is called the _factor group_ #idx(
  "Factor groups",
  target: [@sec:subgroups-factor-groups],
) of $G$ over $H$ and is denoted by $G slash H$. If $G slash H$ is a finite
group, the number of elements in it is $[G: H]$, the index of $H$ in $G$. If $G$
is a finite group we have at once from
@eq:lagrange

#source(18)
$ [G slash H: 1] = [G: H] = [G: 1] slash [H: 1]. $

We recall that a _homomorphism_#idx("Homomorphism") of a group $G$ into a group
$G'$ is a mapping $f: G -> G'$ such that

$ f(x y) = f(x) f(y), quad x, y in G. $

Because of the manner in which multiplication in a factor group $G slash H$ is
defined, it is clear that the mapping $x -> x H$ of $G$ onto $G slash H$ is a
homomorphism, called the _natural_ or _canonical homomorphism_#idx(
  "Natural homomorphism",
)#idx("Canonical homomorphism") of $G$ onto $G slash H$, and that the normal
subgroup $H$ can be characterized as the set of all elements of $G$ mapped onto
the identity element of $G slash H$ under this homomorphism.

The next theorem asserts, among other things, that every homomorphism arises in
this way.

#theorem(title: [Fundamental Theorem on Homomorphisms])[
  Let $f: G -> G'$ be a homomorphism of $G$ onto a group $G'$. Then

  $ H = {x in G: f(x) = 1} $

  is a normal subgroup of $G$ called the _kernel_ of $f$. The mapping

  $ x H -> f(x) $

  is an isomorphism of $G slash H$ onto $G'$. There is a one-to-one
  inclusion-preserving correspondence between the set of all subgroups $K'$ of
  $G'$ and the subgroups $K$ of $G$ containing $H$, given by

  $ K -> f(K) = K', quad K = f^(-1) lr((K')). $

  Moreover, $K △ G$ if and only if $K' △ G'$. If $K △ G$, we have

  $
    G slash K ≅ G' slash K' ≅
    (G slash H) slash (K slash H).
  $<eq:homomorphism-quotients>
]<th:fundamental-homomorphism>

We assume that this result is familiar to the reader and omit the proof.

#definition[
  The _center_#idx("Center of the group", target: [@def:center]) of the group
  $G$ is the subgroup

  $ C(G) = {x in G: x a = a x quad "for all" quad a in G}. $
]<def:center>

As an immediate application of this definition, we may observe that the mapping

$ a -> i_a, quad a in G, $

is a homomorphism of $G$ onto $I(G)$, with kernel $C(G)$. From the fundamental
homomorphism theorem, we have

$ G slash C(G) ≅ I(G). $

#source(19)
Now let $H$ be a normal subgroup of $G$, and let $K$ be any subgroup of $G$.
Since, for $h in H$ and $k in K$,

$ k h = h' k quad "for some" quad h' in H, $

it follows that $H K$ is also a subgroup of $G$. (Indeed, if also $K △ G$, then
$H K △ G$.) The mapping

$ k -> k H $

is a homomorphism of $K$ onto $H K slash H$ with kernel $K inter H$, and so

$ K slash (K inter H) ≅ H K slash H. $<eq:second-isomorphism>

We shall use this basic isomorphism theorem repeatedly.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  For $alpha in A(G)$ and $a in G$, prove that

  $ alpha dot i_a dot alpha^(-1) = i_(alpha a). $

  Deduce from this that $I(G) △ A(G)$.
]<exc:inner-automorphisms-normal>

In Exercises @exc:transitive-cosets to @exc:doubly-transitive-stabilizer, $G$ is
a transitive permutation group on the set $X = {x_1, dots.c, x_n}$ and

$ H = {g in G: g x_1 = x_1}. $

#exercise[
  Prove the existence of elements $g_1, dots.c, g_n in G$ such that
  $g_i lr((x_1)) = x_i$, $1 <= i <= n$, and such that

  $ G = g_1 H union dots.c union g_n H $

  gives a coset decomposition of $G$.
]<exc:transitive-cosets>

#exercise[
  The subgroup $H$ also acts on the set $X$. Show that the number of orbits of
  $X$ under $H$ is the same as the number of $(H, H)$-double cosets in $G$.
  #hint[@exc:stabilizer-double-cosets][
    Suppose that $x_i$ and $x_j$ are in the same orbit with respect to $H$; then
    $x_j = h x_i$ for some $h in H$ and $g_j^(-1) h g_i: x_1 -> x_1$ where the
    ${g_k}$ are as in Exercise @exc:transitive-cosets. Then
    $g_j^(-1) h g_i in H$, and so $H g_i H = H g_j H$. The argument is
    reversible. Finally, every $(H, H)$-double coset in $G$ is of the form
    $H g_i H$ for some $i$.
  ] <hint:stabilizer-double-cosets>
]<exc:stabilizer-double-cosets>

#exercise[
  Assume that $G$ is doubly transitive#idx("Doubly transitive") on $X$, so that
  for each two pairs ${x_i, x_j}$ $(i != j)$ and ${x_k, x_l}$ $(k != l)$, there
  exists an element $g in G$ such that $g x_i = x_k$, $g x_j = x_l$. Prove that
  $H$ acts transitively on ${x_2, dots.c, x_n}$.
]<exc:doubly-transitive-stabilizer>

#exercise[
  Let $H △ G$, and set $i = [G: H]$, $j = [H: 1]$. If $i$ and $j$ are relatively
  prime, show that $H$ is the only subgroup of $G$ of order $j$.
  #hint[@exc:coprime-normal-subgroup][Let $S$ be a subgroup of $G$ of order $j$.
    Then $H S slash H$ is a subgroup of $G slash H$ whose order divides $i$.
    Also $H S slash H ≅ S slash (S inter H)$ implies that the order of
    $H S slash H$ divides $j$. Therefore $H S = H$.
  ] <hint:coprime-normal-subgroup>
]<exc:coprime-normal-subgroup>

#exercise[
  A _characteristic subgroup_#idx(
    "Characteristic subgroup",
    target: [@exc:characteristic-subgroup],
  ) $H$ of $G$ is a subgroup for which $alpha H = H$
  #source(20)
  for each $alpha in A(G)$. Show that every characteristic subgroup of $G$ is a
  normal subgroup of $G$. More generally, show that $H$ characteristic in $E$
  and $E △ G$ together imply $H △ G$.
]<exc:characteristic-subgroup>

#exercise[
  Let $n$ be fixed, and set $S = {x in G: x^n = 1}$. If $S$ is a subgroup of
  $G$, then $S$ is a characteristic subgroup of $G$.
]<exc:power-torsion-characteristic>
