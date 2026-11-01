#import "main-defs.typ": *
#import "statements.typ": *

== The Restriction of Irreducible Modules to Normal Subgroups
<sec:the-restriction-of-irreducible-modules-to-normal-subgroups>
#idx(
  "Irreducible modules",
  "restriction to normal subgroups",
  target: [@sec:the-restriction-of-irreducible-modules-to-normal-subgroups],
)
#idx(
  "Normal subgroup",
  "restriction of irreducible modules",
  target: [@sec:the-restriction-of-irreducible-modules-to-normal-subgroups],
)
#idx(
  "Restriction to normal subgroups of irreducible modules",
  target: [@sec:the-restriction-of-irreducible-modules-to-normal-subgroups],
)

In the next two sections, we reverse the procedure of starting #source(355)from
known $K H$-modules $L$, where $H$ is a subgroup of $G$, and studying the
induced module $L^G$. Instead, we begin with a fixed irreducible $K G$-module
$M$ and ask two questions. First, what is the structure of $M_H$ when $H$ is a
normal subgroup of $G$? Second, when is $M$ an induced module $L^G$, where $L$
is some $K H$-module and $L$ and $H$ may depend upon $M$?

The first question was answered for group characters by Frobenius
([@bib:Frobenius1898, p.506]). Our approach to both questions follows a paper by
Clifford [@bib:Clifford1937] in which other historical remarks concerning these
problems may be found.

_Throughout this section,_ $H$ _denotes a normal subgroup of_ $G$ _and_ $K$
_an arbitrary field._

#definition[
  Let $L$ be a left $K H$-module. For a fixed $g∈G$, let $L^((g))$ be the left
  $K H$-module whose underlying vector space is $L$ and on which $H$ acts
  according to the rule
  $ h ast.op l=g^(-1) h g l, quad l∈L, $
  where $h ast.op l$ denotes the module operation in $L^((g))$ and $h l$ the
  operation in $L$. Such a $K H$-module $L^((g))$ is called a _conjugate_ of $L$
  and the representation $T^((g))$ afforded by $L^((g))$, a _conjugate_ of the
  representation $T$ afforded by $L$. We have, for all $h∈H$,
  $ T^((g)) lr((h))=T(g^(-1) h g). $
]<def:conjugate-module>

#theorem(title: [Clifford])[
  Let $M$ be an irreducible $K G$-module where $K$ is an arbitrary field, and
  let $H △ G$. Then $M_H$ is a completely reducible $K H$-module, and the
  irreducible $K H$-submodules of $M_H$ are all conjugates of each other.
  #idx("Clifford's theorem", target: [@th:clifford-restriction])
]<th:clifford-restriction>
#proof[
  Let $L$ be an irreducible $K H$-submodule of $M_H$. For any $g∈G$, $g L$ is
  also a $K H$-submodule of $M_H$, since for all $h∈H$ we have
  $ h(g L)=g(g^(-1) h g L) subset g L, $
  where $g^(-1) h g∈H$ because $H △ G$. Moreover, the irreducibility of $L$
  implies that $g L$ is also an irreducible $K H$-module.

  Next we prove that $g L≅L^((g))$ as $K H$-modules. The mapping
  $ phi:l -> g l, quad l∈L^((g)), $
  is a $K$-isomorphism of $L^((g))$ onto $g L$, and, for all $h∈H$, we have
  $ phi(h ast.op l)=phi(g^(-1) h g l)=g g^(-1) h g l=h g l=h phi(l). $
  This proves our assertion.

  #source(356)Finally we see that
  $ sum_(g∈G) g L $
  is a $K G$-submodule of $M$ different from zero. Therefore
  $ M=sum_(g∈G) g L $
  because $M$ is an irreducible $K G$-module. The $K H$-submodules $g L$ are all
  irreducible and conjugates of one another, and $M_H$ is completely reducible
  by Theorem~@th:complete-reducibility-equivalences. This completes the proof of
  Clifford's theorem.
]
We remark that Clifford's theorem and the proof we have given are valid even if
$G$ and $H$ are infinite groups.

Clifford's theorem tells us that if we know an irreducible $K H$-submodule $L$
of an irreducible $K G$-module $M$, we know all the other irreducible
$K H$-submodules of $M$, but it does not tell us how to find the irreducible
module $L$. For example, we have determined in
Chapter~@ch:semi-simple-rings-and-group-algebras all the irreducible
$K S_n$-modules where $S_n$ is the symmetric group, and Clifford's theorem tells
us something about the irreducible $K A_n$-modules obtained from the irreducible
$K S_n$-modules, where $A_n$ is the alternating group. It turns out that some
irreducible $K S_n$-modules are also irreducible $K A_n$-modules whereas some
are not, and the complete information on this point has been given by Frobenius
[@bib:Frobenius1901a]. Some interesting connections between this problem and
other seemingly unrelated ideas have been found by Kostant [@bib:Kostant1958].

For application in the next section, we shall work out a sharper form of
Clifford's theorem as follows. From Clifford's theorem and by
Theorem~@th:complete-reducibility-equivalences, we have
$ M_H=sum_(i=1)^s g_i L quad ("direct sum") $<eq:clifford-simple-decomposition>
where the $K H$-modules $g_i L$ are certain conjugates of $L$. Let us suppose
that $lr({g_1 L,dots.c,g_r L})$ form a maximal set of non-isomorphic
$K H$-modules among the $lr({g_i L})$, $1≤i≤s$. For each $i$, $1≤i≤r$, let $M_i$
be the sum of all the conjugates $g_j L$, $1≤j≤s$, such that $g_j L≅g_i L$ as
left $K H$-modules. Then
$ M_H=M_1⊕dots.c⊕M_r. $<eq:clifford-homogeneous-decomposition>
Moreover, let $L'=g L$ be an arbitrary conjugate of $L$. Then, by the
Jordan–Hölder theorem, $L'≅g_i L$ for some $g_i$, $1≤i≤r$. We assert that
$L' subset M_i$. If not then for some $l∈L'$ we have
$ #source(357)l=l_1+dots.c+l_r, quad l_i∈M_i, $
and some $l_j$, $j≠i$, is different from zero. Then the mapping $l -> l_j$,
$l∈L'$, is a $K H$-homomorphism of $L'$ into $M_j$ which is different from zero.
Therefore, since $L'$ is irreducible, $M_j$ contains a composition factor
isomorphic to $g_i L$, contrary to the way $M_j$ was defined. We have thus
proved that the $K H$-submodule $M_i$ is the sum of all conjugates $g L$, $g∈G$,
such that $g L≅g_i L$, and it follows that the modules $M_i$ are independent of
the particular decomposition @eq:clifford-simple-decomposition of $M$ from which
we start.

#definition[
  The uniquely determined $K H$-submodules $M_i$ of $M_H$ defined in
  @eq:clifford-homogeneous-decomposition are called the _homogeneous components_
  of $M_H$. Each is a direct sum of $K H$-isomorphic conjugates of $L$.
  #idx("Homogeneous components", target: [@def:homogeneous-components])
]<def:homogeneous-components>

#claim[
  For any $g∈G$ and $M_i$, $1≤i≤r$, we have $g M_i=M_j$ for some $j$. Moreover,
  $G$ acts as a transitive permutation group on the set $lr({M_1,dots.c,M_r})$.
]<prop:homogeneous-components-transitive-action>
#proof[
  For the first assertion, it is sufficient to prove that, if $g_1 L≅g_2 L$ as
  $K H$-modules, then $g g_1 L≅g g_2 L$! Let $phi:g_1 L -> g_2 L$ be a
  $K H$-isomorphism. Then $g phi g^(-1):g g_1 L -> g g_2 L$ is a vector space
  isomorphism of $g g_1 L$ onto $g g_2 L$, and, for all $h∈H$ and
  $g g_1 l∈g g_1 L$, we have
  $
    (g phi g^(-1))[h(g g_1 l)] & =g phi g^(-1)[(g g_1)(g g_1)^(-1) h(g g_1)l] \
                               & =g phi[(g^(-1) h g)g_1 l]
                                 =g(g^(-1) h g)phi(g_1 l)
                                 =h(g phi g^(-1)(g g_1 l))
  $
  since $g^(-1) h g∈H$ and $phi$ is a $K H$-isomorphism. For the second
  statement, it is enough to observe that, if $M_1$ is the homogeneous component
  containing $L$, then $M_i=g_i M_1$ for some $g_i∈G$ because of the way $M_i$
  was defined. This completes the proof.
]
Since $g M_i=M_j$ implies that $M_i$ and $M_j$ have the same number of
irreducible components, we can state as an immediate consequence of
@prop:homogeneous-components-transitive-action:

#theorem[
  Let $H$ be a normal subgroup of $G$, and let $M$ be an irreducible
  $K G$-module, and $L$ an irreducible $K H$-submodule of $M_H$. Then
  $ M_H≅e(L^((g_1))∔dots.c∔L^((g_r))) $<eq:clifford-equal-multiplicities>
  where $lr({L^((g_1)),dots.c,L^((g_r))})$ are a full set of non-isomorphic
  conjugates of $L$, and $e$ is a positive integer. [Here of course
  @eq:clifford-equal-multiplicities means that $M_H$ is isomorphic to a direct
  sum of $e$ copies of $L^((g_1))∔dots.c∔L^((g_r))$.]
]<th:clifford-equal-multiplicities>

#source(358)
#heading(level: 3, numbering: none, outlined: false)[Exercise]

#exercise[
  Show that the number $r$ of distinct homogeneous components is equal to the
  index $[G:H^*]$ where $H^*$ is the subgroup of $G$ consisting of all $g∈G$
  such that $g L≅L$. We call $H^*$ the _inertia group_ of $L$.
  #idx("Inertia group", target: [@exc:inertia-group-homogeneous-index])
]<exc:inertia-group-homogeneous-index>
