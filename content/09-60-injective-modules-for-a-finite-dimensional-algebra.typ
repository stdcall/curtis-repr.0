#import "main-defs.typ": *
#import "statements.typ": *

== Injective Modules for a Finite-Dimensional Algebra
<sec:injective-modules-for-a-finite-dimensional-algebra>

#idx(
  "Finite-dimensional algebra",
  "injective modules for",
  target: [@sec:injective-modules-for-a-finite-dimensional-algebra],
)
#idx(
  "Injective modules",
  "for a finite-dimensional algebra",
  target: [@sec:injective-modules-for-a-finite-dimensional-algebra],
)

Throughout this chapter, $A$ denotes a finite-dimensional algebra over an
arbitrary field $K$. All vector spaces are assumed to be finite dimensional. For
brevity, we shall call an $A$-direct summand of an $A$-module $M$ a #idx(
  "Component of $M$",
  "definition of",
)_component_ of $M$. We begin by recalling definitions of projective and
injective $A$-modules.

#definition[
  A left $A$-module $M$ is _projective_ if, whenever we have a homomorphism
  $ phi: U -> M $
  of an $A$-module $U$ onto $M$, the kernel of $phi$ is a component of $U$. In
  other words,
  #source(422)
  $ U/V ≅ M $
  implies that $V$ is a component of $U$. A left $A$-module $M$ is called
  _injective_#footnote(numbering: _ => "*")[See
    @th:injective-universal-direct-summand] if, whenever we have an isomorphism
  $ eta: M -> U $
  of $M$ into an $A$-module $U$, the image $eta M$ is a component of $U$.
  #idx("Injective modules", target: [@def:finite-algebra-projective-injective])
  #idx("Projective module", target: [@def:finite-algebra-projective-injective])
]<def:finite-algebra-projective-injective>

We shall assume familiarity with the more elementary parts
(§§@sec:principal-indecomposable-modules–@sec:projective-modules) of
Chapter~@ch:non-semi-simple-rings. In particular, we defined the _principal
indecomposable modules_ of $A$ to be the indecomposable components of the left
regular module $lmodule(A, A)$. These all have the form $A e$, where $e$ is some
primitive idempotent in $A$. We proved in §@sec:projective-modules that a left
$A$-module $M$ is projective if and only if $M$ is isomorphic to a direct sum of
principal indecomposable modules. Although no analogous result is known for
injective modules over arbitrary rings with minimum condition, we can give a
very simple characterization of injective modules over finite-dimensional
algebras.

For a left $A$-module $M$, the vector space structure of $M$ permits us to
define a dual module $M^*$ of $M$ by
$ M^* = Hom_K (M,K). $
The properties of $M^*$ as a vector space over $K$ are assumed to be familiar to
the reader. For $phi in M^*$, $a in A$, we define
$ (phi a)(x) = phi(a x), quad x in M. $
Then $phi a in M^*$, and it is easily checked that $M^*$ is a right $A$-module,
which we shall call the _$K$-dual_ of $M$ (see @def:dual-algebra-module). The
$K$-dual $R^*$ of a right $A$-module $R$ is defined similarly, and is a left
$A$-module. Since $M$ is finite dimensional, we have
$ (M^*:K) = (M:K), $
and there is a natural isomorphism
$ M ≅ M^(**) $
as $A$-modules.

For a subspace $P$ of $M$, we shall define
$ P^perp = {phi in M^*: phi(P) = 0}. $
#source(423)
If $P$ is an $A$-submodule of the left $A$-module $M$, then $P^perp$ is an
$A$-submodule of $M^*$, and we find easily that
$ M^* /P^perp ≅ P^* $
<eq:finite-algebra-dual-quotient>
as right $A$-modules.

We shall require a few elementary properties of the operation $P arrow.r P^perp$
which we list for reference.
$
  cases(
    P_1 subset P_2 "implies" P_2^perp subset P_1^perp\;,
    P^(perp perp) = P\;,
    (P_1 + P_2)^perp = P_1^perp ∩ P_2^perp\;,
    (P_1 ∩ P_2)^perp = P_1^perp + P_2^perp\,,
  )
$<eq:finite-algebra-annihilator-identities>
for all subspaces $P$, $P_1$, $P_2$ of $M$. Note that the fourth relation
follows from the second and third.

#lemma[
  Let $M$ be a left $A$-module such that $M = M_1 ⊕ M_2$ where $M_1$, $M_2$ are
  submodules of $M$. Then
  $ M^* ≅ M_1^* ∔ M_2^* $
  as right $A$-modules.
]<lem:finite-algebra-dual-direct-sum>

#proof[
  From the formulas @eq:finite-algebra-annihilator-identities we obtain
  $M^* = M_1^perp ⊕ M_2^perp$, and each $M_i^perp$ is an $A$-submodule of $M^*$,
  $i = 1,2$. By @eq:finite-algebra-dual-quotient, we have $M_1^perp ≅ M_2^*$ and
  $M_2^perp ≅ M_1^*$, and the lemma is proved.
]

#lemma[
  Let $e$ be an idempotent in the algebra $A$. Then the left $A$-module
  $(e A)^*$ is injective.
]<lem:dual-idempotent-right-ideal-injective>

#proof[
  Let $M = (e A)^*$. By Definition @def:finite-algebra-projective-injective, we
  must prove that if $M$ is a submodule of a left $A$-module $P$, then $M$ is a
  component of $P$. By @eq:finite-algebra-dual-quotient we have
  $ P^* /M^perp ≅ M^* = (e A)^(**) ≅ e A, $
  as right $A$-modules. Because $e A$ is a projective right $A$-module, $M^perp$
  is a component of $P^*$, and there exists a submodule $N subset P^*$ such that
  $ P^* = N ⊕ M^perp. $
  Taking annihilators, we obtain by @eq:finite-algebra-annihilator-identities
  $
    0 = (P^*)^perp = (N+M^perp)^perp
    = N^perp ∩ M^(perp perp) = N^perp ∩ M,
  $
  and
  $
    P = 0^perp = (N ∩ M^perp)^perp
    = N^perp + M^(perp perp) = N^perp + M.
  $
  #source(424)
  Therefore $P = M ⊕ N^perp$, and since $N^perp$ is an $A$-submodule of $P$, $M$
  is a component of $P$. This completes the proof.
]

#theorem(title: [Nagao and Nakayama [@bib:Nagao1953]])[
  A left $A$-module $M$ is injective if and only if $M$ is a direct sum of
  $K$-duals of principal indecomposable right $A$-modules.
  #idx("Nagao–Nakayama theorem", target: [@th:nagao-nakayama-injective-modules])
]<th:nagao-nakayama-injective-modules>

#proof[
  By Lemma @lem:dual-idempotent-right-ideal-injective and Theorem
  @th:injective-direct-sum-summands, the sufficiency of the condition is
  clear.#footnote(numbering: _ => "†")[To avoid using the results of
    §@sec:injective-modules, the assertion of @th:injective-direct-sum-summands
    can easily be proved directly from Definition
    @def:finite-algebra-projective-injective.]

  Conversely let $M$ be an injective left $A$-module, and let $H = Hom_K (A,M)$.
  For $phi in H$, $a,b in A$, define
  $ (a phi)(b) = phi(b a), $
  thereby making $H$ a left $A$-module. For each $m in M$, define $phi_m in H$
  by
  $ phi_m lr((a)) = a m, quad a in A. $
  Then it is immediate that $m arrow.r phi_m$ is an $A$-isomorphism of $M$ into
  $H$. Since $M$ is injective, Definition
  @def:finite-algebra-projective-injective implies that $M$ is $A$-isomorphic to
  a component of $H$.

  Now we look at $H$ from a different point of view. Let ${m_1,dots,m_n}$ be a
  $K$-basis for $M$, and for $phi in H$, put
  $ phi(a) = sum_(i=1)^n tau_i lr((a)) m_i, quad a in A, $
  <eq:injective-module-dual-coordinate-map>
  where the ${tau_i lr((a))}$ are uniquely determined elements of $K$. For each
  $i$, $1 <= i <= n$, the mapping
  $ tau_i: a arrow.r tau_i lr((a)), quad a in A, $
  is an element of $Hom_K (A,K)$ and can therefore be identified with an element
  of $A_A^*$. Formula @eq:injective-module-dual-coordinate-map therefore defines
  a $K$-isomorphism
  $ phi arrow.r (tau_1,dots,tau_n) $
  of $H$ into the direct sum of $n$ copies of $A_A^*$. For any element
  $a' in A$, we have for all $tau in A_A^*$ and $a in A$,
  $ tau(a a') = (a' tau)(a). $
  This remark, together with @eq:injective-module-dual-coordinate-map, implies
  that for all $a,a' in A$ and $phi in H$ we have
  $
    (a' phi)(a) = phi(a a') = sum_(i=1)^n tau_i lr((a a')) m_i
    = sum_(i=1)^n (a' tau_i)(a) m_i.
  $
  #source(425)
  Therefore the mapping $phi arrow.r (tau_1,dots,tau_n)$ is an $A$-isomorphism
  of $H$ into $A_A^* ∔ dots ∔ A_A^*$. Since
  @eq:injective-module-dual-coordinate-map defines an element of $H$ for any
  choice of ${tau_i}$ from $A_A^*$, we have
  $ H ≅ A_A^* ∔ dots ∔ A_A^*, quad n "summands". $
  By Lemma @lem:finite-algebra-dual-direct-sum, $A_A^*$ is the direct sum of
  $K$-duals $(e A)^*$ of principal indecomposable right $A$-modules $e A$, and
  the left $A$-modules $(e A)^*$ are indecomposable. Since $M$ is isomorphic to
  a component of $H$, we can apply the Krull-Schmidt theorem to conclude that
  $M$ is isomorphic to a direct sum of $K$-duals of principal indecomposable
  right $A$-modules, and the proof of Theorem
  @th:nagao-nakayama-injective-modules is completed.
]

A somewhat neater approach to Lemma @lem:dual-idempotent-right-ideal-injective
and Theorem @th:nagao-nakayama-injective-modules perhaps is furnished by the
observation that an exact sequence $M arrow.r^f N arrow.r^g P$ gives rise to an
exact sequence $P^* arrow.r^(g^*) N^* arrow.r^(f^*) M^*$, where $g^*$ and $f^*$
are transpose mappings of $f$ and $g$. We leave as an exercise the possibility
of using this remark to prove @lem:dual-idempotent-right-ideal-injective and
@th:nagao-nakayama-injective-modules.

#heading(level: 3, numbering: none, outlined: false)[Exercise]

#exercise[
  Verify the isomorphism $M^* /P^perp ≅ P^*$ as stated in formula
  @eq:finite-algebra-dual-quotient.
]<exc:finite-algebra-dual-quotient>
