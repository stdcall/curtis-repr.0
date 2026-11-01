#import "main-defs.typ": *
#import "statements.typ": *
#import "diagrams/08-57-injective-modules.typ": injective-extension

== Injective Modules <sec:injective-modules>

#idx("Injective modules", target: [@sec:injective-modules])
#idx("Modules", "injective", target: [@sec:injective-modules])

There is a fairly obvious dual concept to the notion of projective module
defined in @def:projective-module. Namely, we might consider those
#source(397)
modules $M$ with the property that every exact sequence
$ 0 arrow M arrow N arrow P arrow 0 $
is a split exact sequence. A module $M$ has this property if and only if
whenever $M$ is a submodule of a module $N$, then $M$ is a direct summand of
$N$. In these terms, this concept was first defined and studied for abelian
groups by Baer [@bib:Baer1940]. It turns out to be of great importance in the
theory of rings with minimum condition, and this section is devoted to the
development of this idea. After some preliminary remarks, a definition is given
which is apparently different from the one above but is more convenient in some
ways; later in the section its equivalence with the first definition will be
established.

Unlike the theory of projective modules, it does not seem to be possible to
study the above concept wholly in the framework of rings with minimum condition.
In this section we shall consider a ring $A$ with $1$, and left $A$-modules
which are not assumed to satisfy any finiteness conditions.

It will also be necessary to use a form of Zorn's lemma, which we shall
formulate as an axiom (See § @ss:maximum-principle). We begin with some
definitions. A _partially ordered set_#idx("Partially ordered set") is a set
together with a relation $>=$ (read “contains”) which is _transitive_ ($a>=b$,
$b>=c$ imply $a>=c$) _reflexive_ (i.e., $a>=a$), and satisfies the condition
that $a>=b$, $b>=a$ imply $a=b$. A subset $S$ of a partially ordered set is said
to be _totally ordered_#idx("Totally ordered set", "definition of") if any two
elements of $S$ are comparable, i.e., $a,b in S$ imply either $a>=b$ or $b>=a$.
An element $b$ is called an _upper bound_#idx(
  "Upper bound of a subset",
  "definition of",
) of a subset $S$ if $b>=s$ for all $s in S$. An element $t$ in a subset $S$ is
called a _maximal element_ of $S$ if $t'>=t$ for $t' in S$ implies $t'=t$. The
most familiar example of a partially ordered set is a family of subsets of some
set, partially ordered by the relation of inclusion. We shall state as an axiom
the following result, which is a form of Zorn's lemma and is equivalent to the
axiom of choice.

#statement("Maximum Principle", "th", italic: true)[
  Let $P$ be a partially ordered set with the property that every totally
  ordered subset of $P$ has an upper bound. Then $P$ contains a maximal element.
]<th:injective-maximum-principle>
#idx("Zorn's lemma", target: [@th:injective-maximum-principle])

Now we come to the definition of injective modules.

#definition[
  A left $A$-module $M$ is said to be _injective_ if whenever we are given left
  $A$-modules $P$ and $R$ with $P subset R$, and a homomorphism $eta$ of $P$
  into $M$, there always exists a homomorphism $eta'$ of $R$ into $M$ such that
  $eta'$ is an extension of $eta$, i.e., $eta'|P=eta$.
]<def:injective-module>
#idx("Injective modules", "definition of", target: [@def:injective-module])

#source(398)
In terms of sequences, a left $A$-module $M$ is injective if and only if every
diagram
$ #injective-extension() $
in which the row is an exact sequence, can be completed to a diagram
$ #injective-extension(completed: true) $
which is commutative in the sense that $eta' i=eta$.

#theorem[
  Let $M=M_1 ⊕ M_2$ where $M_1$ and $M_2$ are submodules of $M$. Then $M$ is an
  injective left $A$-module if and only if $M_1$ and $M_2$ are both injective
  left $A$-modules.
]<th:injective-direct-sum-summands>

#proof[
  Let $M$ be injective, let $P subset R$, and let $eta$ be a homomorphism of $P$
  into $M_1$. Because $M$ is injective, there exists a homomorphism $eta'$ of
  $R$ into $M$ which extends $eta$. Let $pi$ be the projection of $M$ onto
  $M_1$. Then $eta''=pi eta'$ is also an extension of $eta$ which maps $R$ into
  $M_1$, and we have proved that $M_1$ is injective. Similarly $M_2$ is
  injective.

  Conversely, let $M_1$ and $M_2$ be injective, let $P subset R$ be left
  $A$-modules, and let $eta$ be an $A$-homomorphism of $P$ into $M$. Let $pi_1$
  and $pi_2$ be the projections of $M$ onto $M_1$ and $M_2$, respectively.
  Because $M_1$ and $M_2$ are injective, the mappings $pi_1 eta$ and $pi_2 eta$
  can be extended to homomorphisms $eta'_1$ and $eta'_2$ of $R$ into $M_1$ and
  $M_2$, respectively. Define $eta' r=eta'_1 r+eta'_2 r$, $r in R$; then it is
  immediate that $eta'$ is a homomorphism of $R$ into $M$. Because
  $ eta' p=eta'_1 p+eta'_2 p=pi_1 eta p+pi_2 eta p=eta p, $
  $eta'$ extends $eta$, and we have proved that $M$ is injective.
]

We begin a series of lemmas which lead up to the important result that every
left $A$-module can be imbedded in an injective one. Our approach to this
problem is based on an ingenious paper of Eckmann and Schöpf [@bib:Eckmann1953].

#definition[
  Let $Z$ be the ring of rational integers. A left $Z$-module $G$ is _divisible_
  if $m G=G$ for all integers $m != 0$.
]<def:divisible-integer-module>
#idx("Divisible module", target: [@def:divisible-integer-module])

#source(399)
#lemma[
  A left $Z$-module $G$ is divisible if and only if it is injective.
]<lem:divisible-injective-integer-module>

#proof[
  Let $G$ be divisible. Let $P subset R$, where $P$ and $R$ are $Z$-modules and
  let $phi:P arrow G$ be a homomorphism. We shall use the maximum principle to
  construct an extension of $phi$ to $R$. Consider the set of all pairs
  $(P',phi')$ where $R supset P' supset P$ and $phi'$ is an extension of $phi$.
  We define a partial ordering $(P',phi') >= (P'',phi'')$ if $P' supset P''$ and
  if $phi'$ is an extension of $phi''$. By the maximum principle, there exists a
  maximal element $(P_0,phi_0)$. We prove that $P_0=R$ by showing that if $P_0$
  is a proper submodule of $R$, we contradict the maximal property of $P_0$. Let
  $P_0 != R$, and let $u in R$, $u in.not P_0$. If the sum $Z u+P_0$ is direct,
  we can extend $phi_0$ to $P'_0=Z u ⊕ P_0$ by defining $phi'_0 lr((u))=0$.
  Suppose that $Z u inter P_0 != 0$, and let $m$ be the least positive integer
  such that $m u in P_0$. Because $m G=G$, there exists an element $g in G$ such
  that $m g=phi_0 lr((m u))$. Then define
  $phi'_0 lr((a u+p_0))=a g+phi_0 lr((p_0))$, $p_0 in P_0$, $a in Z$. We first
  verify that $phi'_0$ is well defined. If $a u+p_0=0$, then $m divides a$ and
  $a=m a'$ for some integer $a'$. Then $a'(m u)+p_0=0$ where both summands are
  in $P_0$, and $phi'_0 lr((a' m u+p_0))=a g+phi_0 lr((p_0))=0$. Thus $phi'_0$
  is well defined. The mapping $phi'_0$ is clearly a $Z$-homomorphism extending
  $phi_0$; hence $(P'_0,phi'_0)$ strictly contains $(P_0,phi_0)$. Since
  $(P_0,phi_0)$ was assumed to be maximal, we must have $P_0=R$, proving that
  $G$ is injective.

  Conversely, suppose that $G$ is injective, and let $m != 0$ be an element of
  $Z$. For any $g$ in $G$, the mapping $phi:k m mapsto k g$, $k in Z$, is a
  homomorphism of $Z m$ into $G$. Then $phi$ can be extended to a homomorphism
  $phi'$ of $Z$ into $G$. Let $h=phi'(1)$. Then $phi'(m 1)=m h=g$, and we have
  proved that $m G=G$. Therefore $G$ is divisible, and Lemma
  @lem:divisible-injective-integer-module is proved.
]

#lemma[
  Every $Z$-module $G$ can be imbedded in a divisible one.
]<lem:divisible-module-embedding>

#proof[
  Obviously the additive group of rational numbers $Q$ is divisible; the direct
  sum of any number of copies of $Q$ is divisible, and any homomorphic image of
  such a module is divisible. Let ${x_i}$ be a set of generators for $G$; then
  the free module $F$ with basis ${y_i}$ in one-to-one correspondence with the
  set of generators ${x_i}$ admits a homomorphism $phi$ of $F$ onto $G$ namely
  $sum a_i y_i arrow sum a_i x_i$, $a_i in Z$. Now $F$ is a submodule of a
  $Z$-module $H=sum Q y_i$ which is a direct sum of copies of $Q$. Let $P$ be
  the kernel of $phi$ in $F$; then $P$ is also a submodule of $H$, and we have
  $G ≅ F slash P subset H slash P$. Since $H slash P$ is divisible, Lemma
  @lem:divisible-module-embedding is proved.
]

#source(400)
#lemma[
  Let $G$ be an injective $Z$-module, and let $A$ be an arbitrary ring with $1$.
  Then $Hom_Z lr((A,G))$ is an injective left $A$-module.
]<lem:coinduced-injective-integer-module>

#proof[
  We first make $Hom(A, G)$ into a left $A$-module by defining
  $ (a phi)b=phi(b a), $
  for $a,b in A$ and $phi in Hom_Z lr((A,G))$. From the definition, we have
  $a b phi=a(b phi)$, and the other module axioms are easily verified.

  Now we have to prove that $Hom_Z lr((A,G))$ is injective. Let $P$ and $R$ be
  left $A$-modules, with $P subset R$, and let
  $ psi:P arrow Hom_Z lr((A,G)) $
  be an $A$-homomorphism. Our plan is to show that $psi$ gives rise to a
  $Z$-homomorphism $Psi$ of $P arrow G$. Then since $G$ is an injective
  $Z$-module, $Psi$ can be extended to a $Z$-homomorphism $Psi^*:R arrow G$. But
  then $Psi^*$ will give us an $A$-homomorphism
  $ psi^*:R arrow Hom_Z lr((A,G)) $
  which extends $psi$. In more detail, define the $Z$-homomorphism
  $Psi:P arrow G$ by
  $ Psi(p)=[psi(p)](1), quad p in P, $
  where $1$ is the identity element of $A$. It is clear that
  $Psi in Hom_Z lr((P,G))$, and since $G$ is injective, there exists a
  $Z$-homomorphism $Psi^*:R arrow G$ which is an extension of $Psi$. Now define
  $psi^*:R arrow Hom_Z lr((A,G))$ by setting
  $ [psi^*(r)](a)=Psi^*(a r), quad a in A,r in R. $
  Then $psi^*(r) in Hom_Z lr((A,G))$, and $psi^*$ is clearly a $Z$-homomorphism.
  Now let $a,b in A$ and $r in R$; then
  $ [psi^*(a r)](b)=Psi^*(b a r) $
  whereas
  $ [a psi^*(r)](b)=[psi^*(r)](b a)=Psi^*(b a r), $
  so we have proved that $psi^*$ is an $A$-homomorphism. Finally we have to
  check that $psi^*$ is an extension of $psi$. Let $p in P$, $a in A$; then
  $
    [psi^*(p)](a) & =Psi^*(a p)=Psi(a p)=[psi(a p)](1) \
                  & = [a psi(p)](1)=[psi(p)](a)
  $
  since $Psi^*$ extends $Psi$, and since $psi$ is an $A$-homomorphism. This
  #source(401)completes the proof.
]

#theorem[
  Let $A$ be a ring with $1$, and $M$ a left $A$-module. Then $M$ can be
  imbedded in an injective left $A$-module.
]<th:injective-module-embedding>

#proof[
  First, we view $M$ as a left $Z$-module. As such, it can be imbedded in an
  injective $Z$-module $G$, by Lemmas @lem:divisible-module-embedding and
  @lem:divisible-injective-integer-module. Now the trick is to observe that, as
  left $A$-modules,
  $ M ≅ Hom_A lr((A,M)) $
  and that
  $ Hom_A lr((A,M)) subset Hom_Z lr((A,M)) subset Hom_Z lr((A,G)). $
  By Lemma @lem:coinduced-injective-integer-module, $Hom_Z lr((A,G))$ is an
  injective left $A$-module, and the theorem is proved.
]

We are now in a position to prove the equivalence of the concept of injective
module with the definition given at the beginning of the section.

#theorem[
  A left $A$-module $M$ is injective if and only if for each left $A$-module
  $N$, $M subset N$ implies that $M$ is a direct summand of $N$.
]<th:injective-universal-direct-summand>

#proof[
  First, suppose $M$ is injective, and let $M subset N$ for some $A$-module $N$.
  Let $eta:M arrow M$ be the homomorphism given by $eta m=m$, $m in M$. By
  Definition @def:injective-module, $eta$ can be extended to an $A$-homomorphism
  $eta':N arrow M$. Then $eta' m=m$ for all $m in M$, and $eta'$ is a projection
  of $N$ upon $M$. Therefore $M$ is a direct summand of $N$.

  Conversely, suppose $M$ is a direct summand of every module which contains it.
  By Theorem @th:injective-module-embedding, $M$ can be imbedded in an injective
  module. Therefore $M$ is a direct summand of an injective module, and is
  injective by Theorem @th:injective-direct-sum-summands. This completes the
  proof of the theorem.
]

Our next objective is to show that every $A$-module $M$ can be imbedded in a
uniquely determined smallest injective module, and we shall determine some of
the properties of this module which were first discovered by Eckmann and Schöpf
[@bib:Eckmann1953].

#definition[
  Let $M$ be a left $A$-module. A module $N$ containing $M$ is called an
  _injective hull_ of $M$ if
  #enum(
    numbering: "(a)",
    [$N$ is injective; and],
    [There is no injective left $A$-module $R$ different from $N$ such that
      $M subset R subset N$.],
  )
]<def:injective-hull>
#idx("Injective hull", "definition of", target: [@def:injective-hull])

#definition[
  A left $A$-module $N$ containing $M$ as a submodule is called a _related
  extension_ of $M$ if every non-zero submodule #source(402)of $N$ has a
  non-zero intersection with $M$. A related extension $N$ of $M$ is called a
  _maximal related extension_ if it is impossible to find another related
  extension $N'$ of $M$ and an isomorphism $phi$ of $N$ into $N'$ with
  $phi m=m$, $m in M$, such that $phi(N) != N'$.
]<def:related-maximal-related-extension>
#idx(
  "Related extension",
  "definition of",
  target: [@def:related-maximal-related-extension],
)
#idx(
  "Maximal related extension",
  "definition of",
  target: [@def:related-maximal-related-extension],
)

The next lemma states that every related extension of $M$ can be imbedded
isomorphically in an arbitrary injective module containing $M$.

#lemma[
  Let $T$ be a fixed injective module containing $M$, and let $N$ be an
  arbitrary related extension of $M$. Then there exists a submodule $N'$ of $T$
  containing $M$ such that the identity mapping $epsilon$ of $M$ onto itself can
  be extended to an isomorphism of $N$ onto $N'$. Furthermore, $N'$ is a related
  extension of $M$.
]<lem:related-extension-injective-embedding>

#proof[
  Since $M subset N$ and $epsilon:M arrow M subset T$ is a homomorphism,
  Definition @def:injective-module implies that $epsilon$ can be extended to an
  $A$-homomorphism $epsilon'$ of $N$ into $T$. Let $N'=epsilon'(N)$. The kernel
  of $epsilon'$, if different from zero, must have a non-zero intersection with
  $M$ because $N$ is a related extension of $M$, and this contradicts the fact
  that $epsilon'$ extends $epsilon$. Therefore $epsilon'$ is an isomorphism of
  $N$ onto $N'$, and $N'$ is a related extension of $M$. This completes the
  proof.
]

#theorem(title: [Eckmann and Schöpf [@bib:Eckmann1953]])[
  Let $M$ be a left $A$-module. Any injective module $N$ containing $M$ contains
  an injective hull of $M$. A left $A$-module $N$ containing $M$ is an injective
  hull of $M$ if and only if $N$ is a maximal related extension of $M$. Let
  $phi:M ≅ M'$ be an $A$-isomorphism, and let $H$ and $H'$ be injective hulls of
  $M$ and $M'$ respectively. Then $phi$ can be extended to an $A$-isomorphism of
  $H$ onto $H'$.
]<th:injective-hull-existence-uniqueness>
#idx(
  "Eckmann-Schöpf theorem",
  target: [@th:injective-hull-existence-uniqueness],
)

#proof[
  Let $T$ be an arbitrary injective module containing $M$. By the maximum
  principle, there exists a related extension $H$ of $M$ such that
  $M subset H subset T$ and such that $H$ is not properly contained in any other
  related extension $H'$ such that $M subset H subset H' subset T$. We prove now
  that $H$ is a maximal related extension of $M$ in the sense of Definition
  @def:related-maximal-related-extension. Suppose to the contrary that $H''$ is
  a related extension of $M$ properly containing $H$. Then $H''$ is a related
  extension of $H$, and since $T$ is an injective module containing $H$, we can
  apply Lemma @lem:related-extension-injective-embedding to obtain an
  isomorphism $phi$ of $H''$ into $T$ which agrees with the identity mapping on
  $H$, and hence on $M$. Then $phi(H'')$ is a related extension of $M$ which
  properly contains $H$ and is contained in $T$, contrary to the way $H$ was
  selected. Thus $H$ is a maximal related extension of $M$. We shall prove that
  $H$ is an #source(403)injective hull of $M$. Our first task is to prove that
  $H$ is injective, and, for this, it is sufficient by Theorem
  @th:injective-direct-sum-summands to prove that $H$ is a direct summand of
  $T$.

  By the maximum principle, we can find a submodule $R$ of $T$ such that
  $R inter H=0$, and, if $R'$ is any submodule of $T$ properly containing $R$,
  then $R' inter H != 0$. Then the mapping
  $ phi:H arrow T slash R $
  given by $phi(h)=h+R$, $h in H$, is an $A$-isomorphism of $H$ into
  $T slash R$, and $T slash R$ is a related extension of $phi(H)$. Since
  $T slash R$ is a related extension of $phi(H)$, and $phi(H)$ is a maximal
  related extension of $phi(M)$, it follows that $phi(H)=T slash R$. Now let
  $nu:T arrow T slash R$ be the natural homomorphism. Then $pi=phi^(-1) nu$ is
  an $A$-homomorphism of $T$ into $H$ such that for all $h in H$,
  $ pi(h)=phi^(-1) nu(h)=phi^(-1)(h+R)=h. $
  Therefore $pi$ is a projection of $T$ upon $H$, and $H$ is a direct summand of
  $T$. By Theorem @th:injective-direct-sum-summands, $H$ is an injective module.
  Now let $U$ be an injective module such that $M subset U subset H$. If
  $U != H$, then by @th:injective-universal-direct-summand, $U$ is a direct
  summand of $H$, contrary to the fact that $H$ is a related extension of $M$.
  This completes the proof that $H$ is an injective hull of $M$ and that any
  maximal related extension of $M$ is an injective hull of $M$.

  Now suppose that $T$ is an injective hull of $M$; we have to prove that $T$ is
  a maximal related extension of $M$. By the first part of the proof, there
  exists a maximal related extension $R^*$ of $M$ such that
  $M subset R^* subset T$. Again by the first part of the proof, $R^*$ is
  injective. Hence $T=R^*$ and $T$ is a maximal related extension of $M$, as we
  wished to prove.

  Finally, let $phi:M ≅ M'$ be an $A$-isomorphism, and let $H$ and $H'$ be
  injective hulls of $M$ and $M'$, respectively. We have to prove that $phi$ can
  be extended to an $A$-isomorphism of $H$ onto $H'$. Since $M subset H$, and
  $phi$ is an $A$-isomorphism of $M$ into the injective module $H'$, $phi$ can
  be extended to an $A$-homomorphism $phi^*$ of $H$ into $H'$. Since $H$ is a
  related extension of $M$, it follows that $phi^*$ is an $A$-isomorphism of $H$
  onto an injective module $phi^*(H)$ such that $M' subset phi^*(H) subset H'$.
  Because $H'$ is an injective hull of $M'$, we have $phi^*(H)=H'$, and Theorem
  @th:injective-hull-existence-uniqueness is completely proved.
]

Because Theorem @th:injective-hull-existence-uniqueness asserts that an
injective hull of $M$ is uniquely determined up to $A$-isomorphism, we shall
frequently speak #source(404)of _the_ injective hull of $M$ and denote it by
$H(M)$.

We conclude this section with a useful criterion for modules to be injective.

#theorem[
  A necessary and sufficient condition for a left $A$-module $M$ to be injective
  is that every homomorphism $eta$ of a left ideal $L$ of $A$ into $M$ can be
  extended to an element of $Hom_A lr((lmodule(A, A),M))$; i.e., there exists an
  element $z in M$ such that $eta(a)=a z$ for all $a$ in $L$.
]<th:injective-left-ideal-extension-criterion>

#proof[
  If $M$ is injective, a homomorphism $eta$ of $L$ into $M$ can be extended to a
  homomorphism $eta'$ of $lmodule(A, A)$ into $M$. Let $z=eta'(1)$; then for all
  $a$ in $L$ we have $eta(a)=eta'(a)=eta'(a 1)=a z$ as required. Conversely, let
  the condition be satisfied, and let $P subset R$ be $A$-modules, and $eta$ an
  $A$-homomorphism of $P$ into $M$. Consider the set of all pairs $(P',eta')$
  consisting of submodules $P'$ of $R$ containing $P$ and homomorphisms $eta'$
  of $P'$ into $M$, partially ordered by the relation $(P',eta') >= (P'',eta'')$
  if $P' supset P''$ and if $eta'$ extends $eta''$. By the maximum principle,
  there is a maximal pair $(P_0,eta_0)$. We prove that $P_0=R$. Suppose
  $P_0 != R$, and let $r$ be an element of $R$ which does not belong to $P_0$.
  The set of all $a$ in $A$ such that $a r in P_0$ is a left ideal $L$ in $A$,
  and the mapping $psi:a arrow eta_0 lr((a r))$ is a homomorphism of $L$ into
  $M$. By the hypothesis of the theorem, there exists an element $z$ in $M$ such
  that $eta_0 lr((a r))=a z$ for all $a$ in $L$. Then the mapping
  $zeta:a r+p_0 arrow a z+eta_0 lr((p_0))$ is an $A$-homomorphism of $A r+P_0$
  into $M$ which extends $eta_0$, and we contradict the maximality of
  $(P_0,eta_0)$. Therefore $P_0=R$, and Theorem
  @th:injective-left-ideal-extension-criterion is proved. (Cf. the proof of
  @lem:divisible-injective-integer-module.)
]

_Remark._ According to Definition @def:injective-module, $M$ is injective if
every diagram
$ #injective-extension(criterion: true) $
where the row is exact can be imbedded in a commutative diagram
$ #injective-extension(criterion: true, completed: true) $
The essence of Theorem @th:injective-left-ideal-extension-criterion is that $M$
is injective if for each left ideal $L$ of $A$, the diagram
#source(405)
$ #injective-extension(ideal: true) $
can be completed in the required way.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Show that if $A$ is the algebra of all matrices
  $ mat(a, b; 0, c) $
  where $a,b,c$ are taken arbitrarily from a field $K$, then $lmodule(A, A)$ is
  a projective but not injective left $A$-module.
]<exc:triangular-algebra-regular-not-injective>

#exercise[
  Let $A=Z slash [p^k]$, where $p$ is a prime number, $Z$ is the ring of
  rational integers, and $k$ is a positive integer. Prove that $lmodule(A, A)$
  is the injective hull of the irreducible $A$-module $[p^(k-1)] slash [p^k]$.
]<exc:prime-power-ring-injective-hull>

#exercise[
  Let $A$ be an integral domain with $1$. A left $A$-module $M$ is _divisible_
  if for each $a in A$, $a != 0$, we have $a M=M$. Prove that any injective
  module is divisible. If in particular $A$ is a principal domain ring, show
  conversely that every divisible module is injective.
]<exc:principal-domain-divisible-injective>
