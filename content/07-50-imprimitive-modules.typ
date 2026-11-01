#import "main-defs.typ": *
#import "statements.typ": *

== Imprimitive Modules <sec:imprimitive-modules>

Throughout this section, $K$ denotes an arbitrary field. We shall take up the
second question raised in
§@sec:the-restriction-of-irreducible-modules-to-normal-subgroups, namely, when a
$K G$-module $M$ can be identified with an induced module $L^G$ for some
$K H$-module $L$ where $H$ is a subgroup of $G$. The method depends on the
following definition, which leads to a new characterization of induced modules:
#idx("Imprimitive modules", target: [@sec:imprimitive-modules])

#definition[
  A left $K G$-module $M$ is called an _imprimitive module_ if there exist
  non-zero $K$-subspaces $M_1,dots.c,M_r$ of $M$ such that $M$ is the direct sum
  of the $lr({M_i})$, and for any $g∈G$, left multiplication by $g$ permutes the
  spaces $lr({M_i})$ among themselves. In other words, for each $i$, $g M_i$ is
  identical with some space $M_j$. An imprimitive module $M$ is said to be
  _transitive_ if for any pair $M_i$ and $M_j$, there is a $g∈G$ such that
  $g M_i=M_j$. The subspaces $lr({M_i})$ are called a _system of imprimitivity_
  for $M$.
  #idx(
    "Imprimitive modules",
    "definition of",
    target: [@def:imprimitive-module],
  )
  #idx("Imprimitivity system", target: [@def:imprimitive-module])
]<def:imprimitive-module>
#idx("System of imprimitivity", target: [@def:imprimitive-module])
#idx("Transitive imprimitive module", target: [@def:imprimitive-module])
We already know how to construct imprimitive modules. Indeed, let $H$ be a
subgroup of $G$, let $L$ be a non-zero left $K H$-module, and let $M=L^G$. Then
by @eq:induced-module-direct-sum we have $L^G=sum_(i=1)^m g_i⊗L$, where the
$g_i$ are representatives of the distinct left cosets of $H$ in $G$. Upon
setting $M_i=g_i⊗L$, $1≤i≤m$, it is clear that $L^G$ is a transitive imprimitive
module with system of imprimitivity $M_1,dots.c,M_m$. Our next result asserts
that, in a sense, this is the only example of a transitive imprimitive module.

#claim[
  Let $M$ be a transitive imprimitive $K G$-module with system of imprimitivity
  $lr({M_1,dots.c,M_r})$. Let $H$ be the subgroup of $G$ consisting of all $h∈G$
  such that $h M_1=M_1$. Then $M_1$ is a left $K H$-module, and $M≅M_1^G$.
]<prop:transitive-imprimitive-induced-module>
#proof[
  Because of the transitivity, each $M_i$ can be expressed in the form $g_i M_1$
  for some $g_i∈G$. Moreover, $g_i M_1=g_j M_1$ if and only if the left cosets
  $g_i H$ and $g_j H$ are identical. Therefore $M$ is a direct sum of subspaces
  $g_i M_1$ where the $lr({g_i})$ form a set of left coset representatives of
  $H$ in $G$, and by Lemma~@lem:induced-module-coset-summands, we have $M≅M_1^G$
  #source(359)as required.
]
For example, consider the situation described in
Exercise~@exc:transitive-monomial-induction. We are given a vector space $M$
over $K$ with basis $lr({m_1,dots.c,m_n})$ and a monomial representation
$T:G -> GL(M)$ such that for each $g∈G$, $T(g)m_i=alpha_(j i) lr((g))m_j$,
$1≤i≤n$, where $j$ is some integer depending on $i$ and $g$. Then the
one-dimensional spaces $lr({K m_1,dots.c,K m_n})$ form a system of
imprimitivity. If we have a transitive system of imprimitivity,
Theorem~@prop:transitive-imprimitive-induced-module asserts that $T$ is an
induced monomial representation.

In the more general case of an imprimitive but not necessarily transitive
module, we have the following result:

#claim[
  Let $M$ be an imprimitive left $K G$-module with system of imprimitivity
  $lr({M_1,dots.c,M_r})$. Then $M$ is a direct sum of induced modules
  $lr({M_(i_alpha)^G})$ where the $lr({M_(i_alpha)})$ are representatives of the
  orbits of the set $lr({M_1,dots.c,M_r})$ under the permutation group $G$.
]<prop:imprimitive-orbit-decomposition>
#proof[
  We regard $G$ as a group of permutations on the set $X=lr({M_1,dots.c,M_r})$
  where the $lr({M_i})$ form a system of imprimitivity for $M$. Then $X$ can be
  decomposed into disjoint orbits relative to $G$. The sum $hat(M)$ of the $M_i$
  belonging to any one orbit is a transitive imprimitive $K G$-module, and by
  @prop:transitive-imprimitive-induced-module, $hat(M)$ is an induced module.
  Since $M$ is the direct sum of the $hat(M)$ taken over the distinct orbits,
  $M$ is a direct sum of induced modules, and
  @prop:imprimitive-orbit-decomposition is proved.
]
As a corollary, we have at once

#corollary[
  An irreducible (or indecomposable) imprimitive $K G$-module is transitive. In
  particular, any irreducible monomial representation is an induced monomial
  representation.
]<cor:indecomposable-imprimitive-transitive>
#idx(
  "Irreducible monomial representation",
  target: [@cor:indecomposable-imprimitive-transitive],
)
Now we return to the situation considered in Clifford's theorem. We let $G$ be a
group, $H$ a normal subgroup, and $M$ an irreducible $K G$-module. Then we have
$M=sum_(g∈G) g L$ where $L$ is an irreducible $K H$-submodule of $M$. Let $M_i$
be the sum of all the irreducible $K H$-modules $g L$ which are $K H$-isomorphic
to a fixed module $g_i L$. The distinct $K H$-submodules $M_i$ obtained in this
way, by taking all possible choices of $g_i∈G$, are finite in number, and their
direct sum is $M$. In
§@sec:the-restriction-of-irreducible-modules-to-normal-subgroups we called them
the _homogeneous components_ of the completely reducible $K H$-module $M_H$. Our
first main result of this section is the following restatement of
@eq:clifford-homogeneous-decomposition and
@prop:homogeneous-components-transitive-action:
#idx("Homogeneous components", target: [@th:homogeneous-imprimitivity])

#theorem[
  Let $M$ be an irreducible $K G$-module, and let $lr({M_1,dots.c,M_r})$ be the
  homogeneous components of $M_H$, where $H$ is a normal subgroup of $G$. Then
  $M$ is a transitive imprimitive $K G$-module #source(360)with system of
  imprimitivity $M_1,dots.c,M_r$.
]<th:homogeneous-imprimitivity>

#corollary[
  Keeping the above notation, let $H^*$ be the subgroup of $G$ consisting of all
  elements $h∈G$ such that $h M_1=M_1$ where $M_1$ is one of the homogeneous
  components. Then $M_1$ is an indecomposable $K H^*$-module, and $M=M_1^G$.
]<cor:homogeneous-component-induction>
The proof is immediate by Theorems~@th:homogeneous-imprimitivity,
@prop:transitive-imprimitive-induced-module and
@cor:indecomposable-imprimitive-transitive.

#corollary(title: [Blichfeldt])[
  Let $G$ be a finite subgroup of $GL(M)$ for some vector space $M$ over an
  algebraically closed field $K$ such that $"char" K divides.not [G:1]$, and let
  $M$ be an irreducible $K G$-module. Suppose that $G$ contains an abelian
  normal subgroup $A$ not contained in the center of $G$. Then there exists a
  proper subgroup $H^*$ of $G$, and an irreducible $K H^*$-submodule $L$ of $M$,
  such that $M≅L^G$.
  #idx("Blichfeldt's theorem", target: [@cor:blichfeldt-imprimitive])
]<cor:blichfeldt-imprimitive>
#proof[
  By Clifford's theorem and the facts that $A$ is abelian and $K$ is
  algebraically closed, $M_A$ is a direct sum of one-dimensional
  $K A$-submodules which are all conjugates of each other. If all the
  irreducible $K A$-submodules of $M_A$ are isomorphic, then, for each $a∈A$,
  $a_L$ has exactly one characteristic value $xi_a$, and we have $a_L=xi_a 1$.
  Then $A$ is contained in the center of $G$, contrary to assumption. Therefore
  there is more than one homogeneous component of the module $M_A$, and the
  subgroup $H^*$ of Corollary~@cor:homogeneous-component-induction is different
  from $G$. The homogeneous components of $M_A$ are irreducible $K H^*$-modules,
  because Corollary~@cor:homogeneous-component-induction asserts that the
  homogeneous components are indecomposable, and the fact that
  $"char" K divides.not [G:1]$ implies that every indecomposable $K H^*$-module
  is irreducible. The statement that $M≅L^G$ for an irreducible $K H^*$-module
  $L$ is the content of Corollary~@cor:homogeneous-component-induction, and
  Blichfeldt's theorem is proved.
]
