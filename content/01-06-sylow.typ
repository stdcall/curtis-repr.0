#import "main-defs.typ": *
#import "statements.typ": *

== Sylow Subgroups <sec:sylow>

In § @sec:abelian-groups we saw that, for each prime $p$ dividing the order of a
commutative group $G$, there exists a subgroup $G_p$ of $G$ whose index is prime
to $p$. Sylow's remarkable theorem, published in 1872, asserts that this result
is true for arbitrary finite groups. To prove the theorem, we begin with a
preliminary result.

#claim[
  Let $G$ be an abelian group of order $g$, and let $p divides g$, $p$ prime.
  Then $G$ contains an element of order $p$.
]<prop:abelian-cauchy>

#proof[
  Let $G_p$ be the $p$-primary component of $G$. Since $[G_p: 1]$ is the power
  of $p$ occurring in $g$, we conclude that $G_p$ contains an element $x != 1$.
  If the order of $x$ is $p^n$, $n >= 1$, then $x^(p^(n-1))$ is an element of
  order $p$ in $G$.
]

#definition[
  Let $G$ be a finite group and $p$ a prime. A subgroup $P$ of $G$ is a
  _$p$-Sylow subgroup_#idx("Sylow subgroups", target: [@sec:sylow])#idx(
    "p-Sylow subgroup",
    target: [@def:sylow-subgroup],
  ) of $G$ if $P$ has order a power of $p$ and $p divides.not [G: P]$.
  Alternately, $P$ is a $p$-Sylow subgroup of $G$ if and only if the order of
  $P$ is the exact power of $p$ which divides $[G: 1]$.
]<def:sylow-subgroup>

We shall now prove the first of Sylow's theorems.

#theorem[
  Let $G$ be a finite group and $p$ a prime. Then $G$ contains a $p$-Sylow
  subgroup.
]<th:sylow-existence>

#proof[
  Use induction on the order of $G$, and suppose $p^a ∥ [G: 1]$. If $G$ contains
  a proper subgroup $H$ whose index is prime to $p$, then also $p^a ∥ [H: 1]$.
  By the induction hypothesis, $H$ has a subgroup $P$ of order $p^a$, and then
  $P$ is also a $p$-Sylow subgroup of $G$.

  For the remainder of the proof, we may assume that $p divides [G: H]$ for each
  proper subgroup $H$ of $G$. Now consider the class equation
  @eq:class-equation

  $ [G: 1] = [C(G): 1] + sum_(C(x) != G) [G: C(x)] $

  where $x$ ranges over the representatives of the conjugate classes having more
  than one element. Then $p$ divides each summand in
  #source(30)
  the summation and also $p divides [G: 1]$ (otherwise the result is trivial),
  so that $p divides [C(G): 1]$. By @prop:abelian-cauchy, it follows that $C(G)$
  contains an element $x$ of order $p$. The cyclic subgroup $[x]$ is normal in
  $G$, and, by the induction hypothesis, $G slash [x]$ has a $p$-Sylow subgroup.
  From @th:fundamental-homomorphism we conclude that $G$ contains a subgroup $P$
  (containing $[x]$) such that the order of $P slash [x]$ is $p^(a-1)$. But $P$
  then has order $p^a$ and is a $p$-Sylow subgroup of $G$.
]

In order to establish further properties of Sylow groups, we have to look in a
more sophisticated way at the ideas used in the development of the class
equation of $G$. Let $P$ be a $p$-Sylow subgroup of $G$ where $p^a ∥ [G: 1]$,
$a >= 1$. If $H$ is any $p$-subgroup of $G$ (not necessarily a Sylow subgroup of
$G$), we call the subgroups $P$ and $h P h^(-1)$, $h in H$, $H$-conjugates of
one another (see Exercise @exc:relative-conjugates). If $N(P)$ denotes, as
usual, the normalizer of $P$ in $G$, there are $[H: H inter N(P)]$ distinct
$H$-conjugates of $P$. We now show

#lemma[
  $H inter N(P) = H inter P$.
]<lem:sylow-normalizer-intersection>

#proof[
  Since $P subset N(P)$, we have $(H inter P) subset (H inter N(P))$. To prove
  the converse, let $H_1 = H inter N(P)$. Since $H_1$ is a subgroup of the
  $p$-group $H$, also $H_1$ is a $p$-group. But, on the other hand, $P △ N(P)$,
  and $H_1$ is a subgroup of $N(P)$, so that, by @eq:second-isomorphism, we have

  $ [H_1 P: P] = [H_1: H_1 inter P] = "power of" p, $

  the latter because $H_1$ is a $p$-group. Hence $H_1 P$ is a $p$-group
  containing $P$, and, since $P$ is a maximal $p$-subgroup of $G$, $H_1 P = P$.
  Therefore $H_1 subset (H inter P)$, which proves our lemma.
]

Now consider all the conjugate subgroups $P_x = x P x^(-1)$ of $P$, $x in G$.
All of them are $p$-Sylow subgroups of $G$, and their number is $[G: N(P)]$
which is prime to $p$. Let $H$ be a fixed $p$-subgroup of $G$ and divide the
conjugate subgroups ${P_x}$ into classes of $H$-conjugates. The number of
subgroups $P_y$ which are $H$-conjugates of $P_x$ is just [by Exercise
@exc:relative-conjugates and @lem:sylow-normalizer-intersection]

$ [H: H inter N(P_x)] = [H: H inter P_x]. $

Therefore we obtain a formula

$ [G: N(P)] = sum_(P_x) [H: H inter P_x] $<eq:sylow-orbit-sum>

where the sum extends over a set of representatives ${P_x}$ of the classes of
$H$-conjugates of $P$. Since $H$ is a $p$-group, all the terms on the right-hand
side of @eq:sylow-orbit-sum are powers of $p$, whereas $[G: N(P)]$ is prime to
$p$. We conclude that, for some $P_x$,

#source(31)
$ [H: H inter P_x] = 1, $

that is, $H = H inter P_x$, and so $H subset P_x = x P x^(-1)$. This shows

#claim[
  Every $p$-subgroup of $G$ lies in some conjugate of the $p$-Sylow subgroup $P$
  of $G$.
]<prop:sylow-containment>

As an immediate consequence, we deduce

#theorem[
  Any two $p$-Sylow subgroups of a finite group $G$ are conjugate. The total
  number of distinct $p$-Sylow subgroups is $[G: N(P)]$, where $P$ is any
  $p$-Sylow subgroup of $G$.
]<th:sylow-conjugacy>

If in @eq:sylow-orbit-sum we put $H = P$, then $[H: H inter P_x]$ is a positive
power of $p$ except when $x = 1$. This establishes

#claim[
  The number of distinct $p$-Sylow subgroups of $G$ is $equiv 1 (mod p)$.
]<prop:sylow-number-congruence>

From @th:sylow-conjugacy, it follows readily that $P$ is the only $p$-Sylow
subgroup in its normalizer $N(P)$. Now let $x in G$ satisfy
$x N(P) x^(-1) = N(P)$; then $x P x^(-1)$ is a $p$-Sylow subgroup of $N(P)$ and
hence coincides with $P$. This shows that $x in N(P)$. Thus

#claim[
  If $P$ is a $p$-Sylow subgroup of $G$, the normalizer of $N(P)$ coincides with
  $N(P)$.
]<prop:sylow-normalizer-self-normalizing>

For later use we shall need

#claim[
  Each non-cyclic $p$-group $G$ has a factor group of type $A times A$ where $A$
  is cyclic of order $p$.
]<prop:noncyclic-p-quotient>

#proof[
  We shall use induction on the order of $G$ and remark first that the result is
  an immediate consequence of the elementary divisor theorem when $G$ is
  abelian. Assume thus that the center $C$ of $G$ is different from $G$, and let
  $y -> overline(y)$ under the canonical homomorphism $phi$ of $G$ onto
  $overline(G) = G slash C$. If $overline(G)$ is non-cyclic, it contains a
  normal subgroup $overline(H)$ such that
  $overline(G) slash overline(H) ≅ A times A$. Choosing
  $H = phi^(-1) lr((overline(H)))$, we have [using @eq:homomorphism-quotients]

  $ G slash H ≅ overline(G) slash overline(H) ≅ A times A. $

  Finally, if $overline(G) = [overline(y)]$ is cyclic, every element of $G$ is
  expressible as a power of $y$ times an element of $C$, and it is immediate
  that $G$ is abelian. The result is known in this case, and
  @prop:noncyclic-p-quotient is proved.
]

In § @sec:abelian-groups we proved that a finite abelian group is the direct
product of its $p$-Sylow subgroups (which are the $p$-primary components) for
the different primes $p$ dividing the group order. Although this statement is
not true for arbitrary finite groups, it is true for nilpotent groups.
#source(32)
To show this, we need a preliminary result.

#claim[
  Let $H$ be a proper subgroup of the nilpotent group $G$. Then $H$ is properly
  contained in its normalizer $N(H)$.
]<prop:nilpotent-normalizer-condition>

#proof[
  Let

  $ {1} = Z_0 subset Z_1 subset dots.c subset Z_n = G $

  be a central series for $G$, and let $H$ be a proper subgroup of $G$. Then
  $Z_0 subset H$ but $Z_n subset.not H$, so we may find an index $i$ such that

  $ Z_i subset H, quad Z_(i+1) subset.not H. $

  Since $Z_(i+1) slash Z_i = "center of" G slash Z_i$, we have

  $ g v g^(-1) v^(-1) in Z_i quad "for" quad v in Z_(i+1), g in G. $

  In particular, setting $g = h in H$ and using the fact that $Z_i subset H$, we
  have

  $ v h^(-1) v^(-1) in H quad "for" quad v in Z_(i+1), h in H. $

  Hence

  $ Z_(i+1) subset N(H), $

  so that surely $H != N(H)$.
]

We may now prove

#theorem[
  Let $G$ be a finite nilpotent group. Then each $p$-Sylow subgroup of $G$ is
  normal in $G$, and $G$ is the direct product of its Sylow subgroups.
]<th:nilpotent-sylow-product>

#proof[
  Let $P$ be a $p$-Sylow subgroup of $G$, and let $N(P)$ be its normalizer. By
  @prop:sylow-normalizer-self-normalizing, $N(P)$ is its own normalizer, and
  from @prop:nilpotent-normalizer-condition it follows that $N(P) = G$. This
  shows that $P △ G$.

  Now let $P, R, dots.c$, be the Sylow subgroups of $G$ for the primes
  $p, r, dots.c$, dividing the order of $G$. Since $P, R, dots.c$, are normal
  subgroups whose orders are relatively prime, it follows from Exercise
  @exc:coprime-normal-product that

  $ P R dots.c ≅ P times R times dots.c. $

  Since $P R dots.c$ has the same order as $G$, we have

  $ G ≅ P times R times dots.c. $
]

The converse of Theorem @th:nilpotent-sylow-product is also true; that is, a
finite group $G$ which is a direct product of its Sylow subgroups is nilpotent.
This holds since every $p$-group is nilpotent and a direct product of nilpotent
groups is nilpotent.

#source(33)
#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $G$ be a $p$-group such that $G slash [G, G]$ is cyclic. Then $G$ is
  cyclic.
]<exc:cyclic-p-abelianization>

#exercise[
  Let $H$ be a subgroup of a $p$-group $G$ such that $[G: H] = p$. Prove that
  $H △ G$.
]<exc:index-p-subgroup>
