#import "main-defs.typ": *
#import "statements.typ": *

== Completely Reducible Modules <sec:completely-reducible-modules>

#idx(
  "Completely reducible modules",
  target: [@sec:completely-reducible-modules],
)
Powerful as the results of the last section may seem, they are difficult to
apply in particular cases. The simplest situation, and the prototype of good
behavior in a module, occurs when a module is a direct sum of irreducible
modules, and it is to this phenomenon that this section is devoted. The fact
that this theory is of limited applicability is shown by the example of the
$Z$-module $Z slash (p^2)$, where $p$ is a prime, which is an indecomposable
module satisfying both chain conditions but is neither irreducible nor a sum of
irreducible submodules.

#definition[
  A left $R$-module $M$ is said to be _completely reducible_#idx(
    "Completely reducible modules",
    "definition of",
  ) if every submodule is a direct summand; in other words, for every submodule
  $N$ there exists a submodule $N'$ such that $M=N⊕N'$. [The reader should
  compare this definition with Definition @def:reducibility.]
]<def:completely-reducible-module>

Exactly as in the proof of Lemma @lem:completely-reducible-subspace, we have

#claim[
  A submodule of a completely reducible module is completely reducible.
]<prop:completely-reducible-submodule>

The connection between irreducible modules and completely reducible modules is
brought out by the following theorem:

#theorem[
  #source(99)
  The following three statements about an $R$-module $M$ are equivalent:

  #enum(
    numbering: "(i)",
    [$M$ is completely reducible.],
    [$M$ is a direct sum of irreducible submodules.],
    [$M$ is a sum (not necessarily direct) of irreducible submodules.],
  )
]<th:complete-reducibility-equivalences>

#proof[
  We may assume $M != (0)$, the result being trivial otherwise. We make the
  following preliminary remarks: Let $S$ be any subset of $M$, and let $cal(N)$
  be the set of all submodules $N$ of $M$ such that $N inter S=phi.alt$. Clearly
  the union of any ascending chain of modules in the collection $cal(N)$ is
  again in $cal(N)$; thus, if $cal(N)$ is non-empty, it follows from the maximum
  principle (see § @ss:maximum-principle) that $cal(N)$ contains a maximal
  element. The same type of argument shows that, if $T$ is a subset of $M$
  containing $0$ and if there exist submodules $N$ of $M$ such that
  $N inter T=(0)$, there is a maximal such submodule.

  We are now ready to prove that (i) implies (ii); we begin by showing that each
  non-zero submodule $N$ of $M$ contains an irreducible submodule. Let $n in N$,
  $n != 0$, and consider the collection of all submodules $N'$ of $N$ such that
  $n ∉ N'$. The collection contains the zero submodule and hence is non-empty,
  and so, by the above remarks, there is a maximal member $N_0$ of this
  collection. Since $N$ is a submodule of $M$, we know that $N$ is completely
  reducible by @prop:completely-reducible-submodule, and so we may write
  $N=N_0⊕N_1$ for some submodule $N_1$ of $N$. We may show at once that $N_1$ is
  irreducible. For otherwise $N_1$ would contain a proper non-zero submodule
  $N_2$, and then $N_1=N_2⊕N_3$ for some non-zero submodule $N_3$ in $N_1$. But
  this gives

  $ N=N_0⊕N_2⊕N_3, $

  and surely either

  $ n ∉ N_0+N_2 quad "or" quad n ∉ N_0+N_3 $
  <eq:irreducible-summand-maximality>

  since

  $ (N_0+N_2) inter (N_0+N_3)=N_0. $

  However @eq:irreducible-summand-maximality contradicts the maximality of
  $N_0$, and this shows that $N_1$ is irreducible.

  We have now shown that $M$ contains irreducible submodules. Let
  ${M_alpha:alpha in A}$ be the collection of all irreducible submodules of $M$,
  and let $cal(T)$ be the collection of all those subsets $T$ of $A$ for which
  the sum

  $ sum_(alpha in T) M_alpha $

  #source(100)
  is a direct sum of the ${M_alpha}$ involved. The union of an ascending chain
  of elements of $cal(T)$ is again in $cal(T)$, and so, by the maximum
  principle, $cal(T)$ contains a maximal element $T_0$. We shall prove that

  $ M=sum_(alpha in T_0) ⊕ M_alpha. $

  Suppose $M'=sum_(alpha in T_0) M_alpha$ is properly contained in $M$. By
  complete reducibility, we may write $M=M'⊕M''$ for some module $M'' != (0)$.
  Then $M''$ contains an irreducible submodule $M_beta$ for some $beta$, and
  then

  $ sum_(alpha in T_0) M_alpha+M_beta $

  is a direct sum, contradicting the maximality of $T_0$. Hence $M'=M$, and the
  first implication is proved.

  The fact that (ii) implies (iii) is immediate, and it remains to prove that
  (iii) implies (i). Let $N$ be a submodule of $M$, and let $N'$ be a submodule
  maximal with respect to the property that $N' inter N=(0)$. [At this point we
  cannot be sure whether $N' != (0)$.] We wish to prove that $N⊕N'=M$, for by
  construction the sum $N+N'$ is direct. Suppose the result is false. Then there
  exists $m$ in $M$ such that $m ∉ N+N'$. By (iii), $m=m_1+dots.c+m_s$ where the
  ${m_i}$ belong to irreducible submodules ${M_i}$. Since $m ∉ N+N'$, some
  $m_i ∉ N+N'$, and there exists an irreducible submodule $M_i$ such that
  $M_i ⊈ N+N'$. Because $M_i$ is irreducible, we have $M_i inter (N+N')=(0)$,
  and hence $N'+M_i$ is a submodule properly containing $N'$ whose intersection
  with $N$ is zero. This contradicts the maximality of $N'$, and we must have
  $N+N'=M$. This completes the proof of the theorem.
]

An immediate consequence of Definition @def:completely-reducible-module is the
fact that a completely reducible $R$-module satisfies the A.C.C. if and only if
it satisfies the D.C.C. Hence we have

#corollary[
  Let the $R$-module $M$ satisfy either chain condition. Then $M$ is completely
  reducible if and only if $M$ is a direct sum of a finite set of irreducible
  submodules.
]<cor:finite-completely-reducible-module>

Because of its great importance for us, we state again, in the language of
modules, the fundamental result of Maschke proved in §
@sec:representations-of-groups-and-algebras.

#idx("Maschke's theorem", target: [@th:maschke-modules])
#theorem[
  Let $G$ be a finite group and $K$ a field whose characteristic does not divide
  $[G:1]$. Then every left $K G$-module is completely reducible.
]<th:maschke-modules>

=== The Maximum Principle <ss:maximum-principle>

#source(101)
#idx("Maximum principle", target: [@ss:maximum-principle])
A _partially ordered_#idx("Partially ordered set") set $P$ is a set $P$ together
with a relation $≧$ which is _transitive_ ($a≧b$, $b≧c$ imply $a≧c$),
_reflexive_ ($a≧a$), and such that $a≧b$, $b≧a$ together imply $a=b$. A subset
$S$ of a partially ordered set is said to be _totally ordered_ if any two
elements of $S$ are comparable (that is, $a,b in S$ implies either $a≧b$ or
$b≧a$). An element $b in P$ is called an _upper bound_ of a subset $S$ if $b≧s$
for all $s in S$. An element $t$ in a subset $S$ is called a _maximal element_
of $S$ if $t'≧t$, $t' in S$, implies $t'=t$. The most familiar example of a
partially ordered set in algebra is, of course, a family of subsets of some set,
partially ordered by the relation of inclusion. We shall state as an axiom the
following result, which is a form of Zorn's lemma, and is equivalent to the
Axiom of Choice:

#statement("Maximum Principle", "th", italic: true)[
  Let $P$ be a partially ordered set, every totally ordered subset of which has
  an upper bound (in $P$). Then $P$ contains a maximal element.
]<th:maximum-principle>

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $M=M_1⊕M_2=N_1⊕M_2$ where $M_i,N_i$ are submodules of the $R$-module $M$.
  Then does $M_1=N_1$?
]<exc:complements-not-unique>

#exercise[
  Submodules and factor modules of completely reducible modules are completely
  reducible.
]<exc:completely-reducible-subquotients>

#exercise[
  Let $K$ have characteristic $p != 0$, and let $p divides [G:1]$ where $G$ is
  an arbitrary finite group. Let $n=sum_(x in G) x in K G$. Then $(K G)n$ is a
  submodule of the left regular $K G$-module $K G$ but is not a direct summand
  of $K G$.
]<exc:modular-group-algebra-not-semisimple>

#exercise[
  Let $R$ be a ring and $V$ a left $R$-module which is a direct sum

  $ V=sum_(j=1)^t sum_(i=1)^(n_j) M_(i j), $

  where the ${M_(i j)}$ are irreducible $R$-modules such that
  $M_(i j) ≅ M_(r s)$ if and only if $j=s$. Let

  $ N_j=sum_(i=1)^(n_j) M_(i j), $

  and prove that

  $ Hom_R lr((V,V)) ≅ sum_(j=1)^t Hom_R lr((N_j,N_j)) $

  (external direct sum of rings).

  #hint[@exc:isotypic-endomorphism-ring][
    Let $f in Hom_R lr((V,V))$. Then for $x in M_(r s)$, write

    $ f(x)=sum_(i,j) x_(i j), quad x_(i j) in M_(i j). $

    #source(102)
    The map $x -> x_(i j)$ is an $R$-homomorphism of $M_(r s)$ into $M_(i j)$
    and hence is the zero map for $j != s$. This implies that
    $f(N_j) subset N_j$. If we extend $f bar.v N_j$ to a map $f_j$ defined on
    $V$ by letting $f_j$ vanish on every $N_s$ with $s != j$, we have

    $ f=sum_(j=1)^t f_j. $
  ] <hint:isotypic-endomorphism-ring>
]<exc:isotypic-endomorphism-ring>
