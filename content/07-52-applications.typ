#import "main-defs.typ": *
#import "statements.typ": *

== Applications <sec:applications-induced-representations>

We shall prove first that all the irreducible representations of a nilpotent
group are monomial representations. The converse of this result is false as the
results of §@sec:applications-representations-of-metacyclic-groups show. We do
prove at least that, if all the irreducible representations of a group $G$ are
monomial, then $G$ is solvable.
#idx(
  "Nilpotent groups",
  "irreducible representations of",
  target: [@th:nilpotent-irreducible-character-linear-induction],
)
#idx(
  "Monomial representation",
  target: [@sec:applications-induced-representations],
)

We begin with a few preliminary remarks. We have defined a monomial
representation of $G$ as an induced representation $T^G$ where $T$ is a
one-dimensional representation of a subgroup $H$ of $G$. Notice that
one-dimensional representations of $G$ are themselves monomial representations
according to this definition. In this section, $K$ denotes an algebraically
closed field whose characteristic does not divide $[G:1]$.

#theorem[
  #source(368)Let $G$ be a finite nilpotent group. Then every irreducible
  $K$-representation of $G$ is a monomial representation.
]<th:nilpotent-irreducible-character-linear-induction>
#idx(
  "Finite nilpotent group",
  target: [@th:nilpotent-irreducible-character-linear-induction],
)
#idx(
  "Irreducible representation",
  "of a nilpotent group",
  target: [@th:nilpotent-irreducible-character-linear-induction],
)
#proof[
  We use induction on the order of $G$, and observe that the result is clear if
  $G$ is abelian. We may assume, therefore, that $G$ is not abelian and that the
  theorem is true for any nilpotent group smaller than $G$. In the language of
  modules, we have to prove that any irreducible $K G$-module $M$ can be
  expressed as an induced module $P^G$, where $P$ is a one-dimensional
  $K H$-module for some subgroup $H$ of $G$. The mapping $g -> g_L$, where $g_L$
  is the linear transformation $m -> g m$ of $M$, is a homomorphism of $G$ onto
  a nilpotent subgroup $G_L$ of $GL(M)$, and $M$ is an irreducible
  $K G_L$-module. If $g -> g_L$ has a non-trivial kernel, then $[G_L:1]<[G:1]$,
  and by the induction hypothesis, there exists a subgroup $H_L$ of $G_L$ and a
  one-dimensional $K H_L$-submodule $P$ of $M$ such that $M=P^(G_L)$. Letting
  $g_(1 L),dots.c,g_(t L)$ be a set of left coset representatives of $H_L$ in
  $G_L$, we have $M=sum_i^t g_(i L) P$ (vector space direct sum). Now let $H$ be
  the subgroup of $G$ consisting of all $h∈G$ such that $h_L∈H_L$, and let
  $g_1,dots.c,g_t$ be elements of $G$ which map onto $g_(1 L),dots.c,g_(t L)$,
  respectively. Then $lr({g_1,dots.c,g_t})$ is a set of left coset
  representatives of $H$ in $G$, and $M$ is a vector space direct sum
  $sum_i^t g_i P$, where $P$ is a one-dimensional $K H$-module. We have $M=P^G$
  by @lem:induced-module-coset-summands.

  We may therefore assume that $g -> g_L$ is an isomorphism of $G$ onto $G_L$,
  and we shall identify $G$ with $G_L$. Since $G$ is nilpotent and not abelian,
  $G$ has a nontrivial center $C≠G$. Moreover, $G$ has a normal subgroup $C_1$
  properly containing $C$ such that $[C_1,G] subset C$. There exists a subgroup
  $H$ of $G$ such that $C_1 supset H supset C$ and $H slash C$ is cyclic and not
  equal to $(1)$. It follows that $H$ is an abelian normal subgroup not
  contained in the center. By Blichfeldt's theorem
  [Corollary~@cor:blichfeldt-imprimitive], there exists a proper subgroup $H^*$
  of $G$ and an irreducible $K H^*$-submodule $M_1$ of $M$ such that $M=M_1^G$.
  Since $H^*$ is a proper subgroup of $G$ and is nilpotent, we can apply the
  induction hypothesis to obtain a subgroup $B$ of $H^*$, and a one-dimensional
  $K B$-submodule $V$ of $M_1$ such that $M_1=V^(H^*)$. By
  Theorem~@th:transitivity-of-character-induction, we have $M≅V^G$, and the
  theorem is proved.
]
Theorem~@th:nilpotent-irreducible-character-linear-induction gives another proof
of Theorem~@th:elementary-group-character-linear-induction on the irreducible
representations of $p$-groups. By Theorem~@th:nilpotent-sylow-product, any
nilpotent group $G$ is a direct product of $p$-groups, consequently the
irreducible representations of $G$ are tensor products of the irreducible
representations of the $p$-Sylow subgroups of $G$, by
Corollary~@cor:direct-product-outer-tensor.

By the same method of proof, we obtain

#theorem[
  #source(369)Let $G$ be a finite group with an abelian normal subgroup $H$ such
  that $G slash H$ is abelian. Then every irreducible $K$-representation of $G$
  is a monomial representation.
]<th:metabelian-monomial-representations>
#proof[
  Let us call groups satisfying the hypothesis of the theorem _metabelian
  groups_. Since any subgroup or homomorphic image of a metabelian group is
  metabelian, the proof of
  Theorem~@th:nilpotent-irreducible-character-linear-induction will apply if we
  can show that any metabelian group $G$ which is not abelian has an abelian
  normal subgroup not contained in the center. Let $H$ be an abelian normal
  subgroup such that $G slash H$ is abelian, and let $C$ be the center of $G$.
  If $H subset.not C$, there is nothing to prove, so we may assume $H subset C$.
  Since $[G,G] subset H$, any subgroup containing $C$ is normal in $G$. If $G$
  is not abelian, we can find a subgroup $H^* supset C$ such that $H^* slash C$
  is cyclic and not equal to $(1)$. Then $H^*$ is an abelian normal subgroup not
  contained in the center, and the theorem is proved.
  #idx("Metabelian groups", target: [@th:metabelian-monomial-representations])
]

#corollary[
  Let $G$ be a finite group all of whose Sylow subgroups are cyclic. Then every
  irreducible $K$-representation of $G$ is a monomial representation.
]<cor:cyclic-sylow-monomial-representations>
#proof[
  By Theorem (9.4.3) of M. Hall [@bib:Hall1959], $G$ is a metabelian group, and
  the preceding theorem can be applied.
]

#corollary[
  The result of Theorem~@th:metabelian-monomial-representations holds for any
  group $G$ such that $[G:1]$ is a product of distinct primes.
]<cor:square-free-order-monomial-representations>
#proof[
  For any prime $p divides [G:1]$, the $p$-Sylow subgroup of $G$ has order $p$
  and hence is cyclic. Thus Corollary~@cor:cyclic-sylow-monomial-representations
  can be applied.
]
We remark that groups whose Sylow subgroups are cyclic are, by Theorem (9.4.3)
of M. Hall [@bib:Hall1959], metacyclic groups with two generators $a,b$
satisfying the relations set down in
§@sec:applications-representations-of-metacyclic-groups. In that section,
however, we asked whether the irreducible representations belonged to a
particular set of monomial representations, so that the results of that section
do not necessarily include Corollary~@cor:cyclic-sylow-monomial-representations
as a special case. We should mention also that the results from
@th:nilpotent-irreducible-character-linear-induction through
@cor:cyclic-sylow-monomial-representations have been extended considerably by
Ito [@bib:Ito1952] and Huppert [@bib:Huppert1953].

Let us call a group all of whose irreducible $K$-representations are monomial an
_$M$-group_. The following result and its proof have been communicated to us by
Feit and Thompson.
#idx("$M$-group", target: [@th:taketa-monomial-solvable])

#theorem(title: [Taketa [@bib:Taketa1930]])[
  Every $M$-group is solvable.
]<th:taketa-monomial-solvable>
#proof[
  Suppose the result is false, and let $G$ be a non-solvable $M$-group of
  minimal order. Since the property of being an $M$-group #source(370)is
  inherited by homomorphic images, every proper homomorphic image of $G$ is
  solvable. We prove first that $G$ has a unique minimal normal subgroup not
  equal to $(1)$. Indeed, suppose $A$ and $B$ are distinct minimal normal
  subgroups of $G$. Then $A∩B=(1)$, and $G slash A$ and $G slash B$ are both
  solvable. Since $A∩B=(1)$, the obvious homomorphism of
  $G -> G slash A × G slash B$ is an isomorphism of $G$ into a solvable group,
  which is impossible in view of our assumption that $G$ is not solvable.

  Now let $H$ be the unique minimal normal subgroup of $G$, and let $h∈H$,
  $h≠1$. Then there exists an irreducible representation $T$ of $G$ such that
  $T(h)≠1$. The kernel of $T$ is either $(1)$ or it contains $H$, and the latter
  possibility is ruled out since $T(h)≠1$. Therefore $T$ is a faithful
  representation of $G$, and since $G$ is an $M$-group, $T$ is a monomial
  representation. Let $T$ be a faithful irreducible monomial matrix
  representation of minimal degree, and let $T_0$ be the permutation matrix
  representation derived from $T$ by setting all non-zero entries of the
  matrices $lr({T(g),g∈G})$ equal to 1. The kernel $H^*$ of $T_0$ is isomorphic
  to a group of diagonal matrices and is abelian. Since $T_0$ is reducible (see
  Exercise~@exc:permutation-trivial-multiplicity-orbits), $T_0$ is not faithful;
  otherwise $T_0$ has an irreducible component $U$ of lower degree than $T$,
  such that $U(h)≠1$ for some $h∈H$, and therefore $U$ is faithful, which
  contradicts the way $T$ was chosen. Therefore $H^*$ is an abelian normal
  subgroup not equal to $(1)$, and we know that $G slash H^*$ is solvable. It
  follows that $G$ is solvable, contrary to our original assumption. This
  completes the proof. (For further results, see Berman [@bib:Berman1957b].)
]
