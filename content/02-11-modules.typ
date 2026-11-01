#import "main-defs.typ": *
#import "statements.typ": *

== Modules <sec:modules>

#source(62)
We shall take a somewhat more general point of view than that introduced in §
@sec:representations-of-groups-and-algebras. In §§
@sec:modules–@sec:indecomposable-modules, $R$ will denote an arbitrary ring with
a unity element 1.

#definition[
  An abelian group $M$, written additively, is called a _left $R$-module_#idx(
    "Left R-modules",
    "definition of",
    target: [@def:ring-module],
  ) if, for each $r in R$ and $m in M$, a product $r m in M$ is defined such
  that

  $
    r(m_1 + m_2) = r m_1 + r m_2, quad (r_1 + r_2)m = r_1 m + r_2 m, \
    (r_1 r_2)m = r_1(r_2 m), quad 1 m = m,
  $

  for all $r$ in $R$, $m$ in $M$. A subgroup $M_1$ of $M$ is called a
  _submodule_#idx("Submodule", target: [@def:ring-module]) if $r m_1 in M_1$ for
  all $r in R$ and $m_1 in M_1$. A one-to-one mapping $f$ of a left $R$-module
  $M$ onto a left $R$-module $M'$ is called an _$R$-isomorphism_ if
  $f(m_1 + m_2) = f(m_1) + f(m_2)$ and $f(r m) = r f(m)$ for all $m in M$,
  $r in R$. When there exists an $R$-isomorphism between $M$ and $M'$, we say
  that $M$ and $M'$ are _$R$-isomorphic_ and write $M ≅ M'$. (The group $M$ is
  called a _right $R$-module_ if there is a product $m r$ defined such that
  $m r in M$ and

  $
    (m_1 + m_2)r = m_1 r + m_2 r, quad m(r_1 + r_2) = m r_1 + m r_2, \
    m(r_1 r_2) = (m r_1)r_2, quad m dot 1 = m,
  $

  for all $r in R$, $m in M$. The concepts of submodule and isomorphism are
  defined for right modules in the obvious way.)
]<def:ring-module>

The _left regular module_#idx("Left regular module") $lmodule(R, R)$ of a ring
$R$ is the left $R$-module whose underlying abelian group is the additive group
of $R$, and the module product is given by the ring multiplication $r m$ for
$r in R$ and $m in lmodule(R, R)$. The submodules of $lmodule(R, R)$ are the
_left ideals_#idx("Left ideals") of $R$. The _right regular module_#idx(
  "Right regular module",
) $R_R$ is defined similarly, and its submodules are the _right ideals_ #idx(
  "Right ideals",
) of $R$.

Included in the concept of module are vector spaces over fields and skewfields,
as well as the modules over finite-dimensional algebras considered in the
preceding section. In order to check that the present discussion does indeed
include the theory of modules over algebras, let $A$ be an algebra over $K$ with
unity element $1^*$ and let $M$ be a left $A$-module in the sense of Definition
@def:ring-module. We show that $M$ is a vector space over $K$ and that the last
condition of @eq:algebra-module-laws is satisfied. First, we define scalar
multiplication on $M$ by the rule

$ alpha dot m = (alpha 1^*)m, quad alpha in K, m in M; $

#source(63)
then it is clear that with this definition, $M$ is a vector space over $K$ and
that for all $alpha in K$, $a in A$, $m in M$,

$ alpha(a m) = (alpha a)m = a(alpha m). $

It is also clear that a submodule in the sense of Definition @def:ring-module is
a subspace of the vector space $M$ because of the definition of the scalar
multiplication.

In the next three subsections, we develop some of the elementary notions of the
theory of modules. In this discussion, “$R$-module” always means “left
$R$-module”; it will be clear, however, that the entire discussion applies
equally well to right modules.

=== Direct sums <ss:module-direct-sums>

If $M_1$ and $M_2$ are submodules of the $R$-module $M$, we define the sum of
$M_1$ and $M_2$ by

$ M_1 + M_2 = {m_1 + m_2: m_1 in M_1, m_2 in M_2}. $

Then $M_1 + M_2$ is again a submodule of $M$ and is the smallest submodule which
contains both $M_1$ and $M_2$. The _intersection_ $M_1 inter M_2$ is the largest
submodule contained in both $M_1$ and $M_2$.

Now let $M_1, dots.c, M_k$ be submodules of the $R$-module $M$. We write

$ M = M_1 ⊕ dots.c ⊕ M_k $

and call $M$ the _(internal) direct sum_#idx("Internal direct sum") of
$M_1, dots.c, M_k$ if

#enum(
  numbering: "(i)",
  [$M = M_1 + dots.c + M_k$ and],
  [$m_1 + dots.c + m_k = 0$, $m_i in M_i$, implies that each $m_i = 0$.],
)

It is easily verified that if (i) holds then (ii) is equivalent to either of the
following two conditions:

#enum(
  numbering: n => if n == 1 { "(ii′)" } else { "(ii″)" },
  [$M_i inter (M_1 + dots.c + M_(i-1) + M_(i+1) + dots.c + M_k) = 0$
    for each $i$;],
  [Every element $m in M$ can be expressed uniquely as a sum
    $m = m_1 + m_2 + dots.c + m_k$, $m_i in M_i$.],
)

More generally, let ${M_i}$ be a possibly infinite family of submodules of $M$.
The sum $sum M_i$ of the family is the submodule of $M$ whose elements are all
possible finite sums of elements from the various submodules $M_i$. We say that
$M$ is the (internal) direct sum of the family ${M_i}$ if

#enum(numbering: "(a)", [$M = sum M_i$ and], [Every $m in M$ can be expressed
  uniquely as a sum

  $ m = m_(i_1) + dots.c + m_(i_r), quad m_(i_j) in M_(i_j). $])

Now let $M_1, dots.c, M_k$ be a given set of $R$-modules, not necessarily
#source(64)
submodules of a common $R$-module. We define their _external direct sum_#idx(
  "External direct sum",
) $M^* = M_1 ∔ dots.c ∔ M_k$ to be the set of all $k$-tuples
$(m_1, dots.c, m_k)$, $m_i in M_i$, where addition is performed componentwise,
and

$ r(m_1, dots.c, m_k) = (r m_1, dots.c, r m_k), quad r in R. $

Then $M^*$ is an $R$-module; if we set

$ M'_i = {(0, dots.c, 0, m_i, 0, dots.c, 0), quad m_i in M_i}, $

then $M'_i$ is a submodule of $M^*$, and $M'_i ≅ M_i$. Moreover we have

$ M_1 ∔ dots.c ∔ M_k = M'_1 ⊕ dots.c ⊕ M'_k. $

#definition[
  Let ${m_alpha}$ be a possibly infinite set of elements of an $R$-module $M$,
  where $alpha$ ranges over some indexing set. The set ${m_alpha}$ is
  _$R$-free_#idx("R-free", target: [@def:module-free-set]) if whenever

  $
    r_(alpha_1) m_(alpha_1) + dots.c + r_(alpha_t) m_(alpha_t) = 0,
    quad r_(alpha_i) in R,
  $<eq:module-linear-independence>

  then necessarily each coefficient $r_(alpha_i) = 0$.
]<def:module-free-set>

#definition[
  A subset ${m_alpha}$ of an $R$-module $M$ is called a _set of generators_ of
  $M$ if $M = sum_alpha R m_alpha$, that is, if every element of $M$ is an
  _$R$-linear combination_#idx("R-linear combination") of a finite number of the
  ${m_alpha}$. A _finitely-generated module_ #idx(
    "Finitely generated module",
    target: [@def:module-generators],
  ) is one having a finite set of generators. A _cyclic module_#idx(
    "Cyclic module",
    target: [@def:module-generators],
  ) is a module with a single generator; thus $M$ is cyclic if and only if
  $M = R m$ for some $m in M$.
]<def:module-generators>

#definition[
  An $R$-free set of generators of $M$ is called an _$R$-basis_ #idx(
    "R-basis",
    target: [@def:module-basis],
  )#idx("Basis", target: [@def:module-basis]) of $M$. Thus the set of elements
  ${m_alpha}$ is an $R$-basis of $M$ if and only if every element of $M$ can be
  expressed uniquely as a finite $R$-linear combination

  $
    sum r_(alpha_i) m_(alpha_i), quad
    r_(alpha_i) in R, quad m_(alpha_i) in {m_alpha}.
  $
]<def:module-basis>

Not all modules have bases; an $R$-module which has an $R$-basis is called a
_free (left) $R$-module_.#idx("Free (left) R-module") If ${m_alpha}$ is a basis
of a free $R$-module $M$, each of the modules $R m_(alpha_i)$ is isomorphic to
the left regular module $lmodule(R, R)$. Conversely, any module which is a
direct sum of submodules, each of which is isomorphic to $lmodule(R, R)$, is a
free $R$-module.

#definition[
  An $R$-module $M$ is _$R$-torsion-free_#idx(
    "R-torsion-free",
    target: [@def:module-torsion-free],
  ) if $r m = 0$, $r in R$, $m in M$, implies that either $r = 0$ or $m = 0$.
]<def:module-torsion-free>

For example, a vector space $V$ over a field $K$ is a torsion-free $K$-module.
On the other hand, an additive abelian group $W$ is torsion-free
#source(65)
as $Z$-module if and only if $W$ contains no non-zero elements of finite order.

=== Homomorphisms, submodules, and factor modules <ss:module-homomorphisms>

Let $M, N$ be $R$-modules. We use the notation $Hom_R lr((M, N))$ to denote the
set of all _$R$-homomorphisms_#idx("R-homomorphism") of $M$ into $N$, that is,
the set of all mappings $f: M -> N$ such that

$
  f(m_1 + m_2) = f(m_1) + f(m_2), quad f(r m) = r f(m),
  quad m_i in M, r in R.
$

The set $Hom_R lr((M, N))$ forms a subgroup of $Hom(M, N)$, and
$Hom_R lr((M, M))$ forms a subring of $Hom(M, M)$. We call $Hom_R lr((M, M))$
the _ring of $R$-endomorphisms_#idx("R-endomorphisms") of $M$, or sometimes the
_centralizer_#idx("Centralizer of an R-module") of the $R$-module $M$, because
the elements of $Hom_R lr((M, M))$ are precisely those endomorphisms $f$ of $M$
which commute with all the endomorphisms of $M$

$ r_L: m -> r m $

determined by the elements of $R$.

If $N$ is a submodule of $M$, the _factor module_#idx("Factor module")
$M slash N$ is the left $R$-module whose underlying commutative group is the
totality of cosets ${m + N}$ of $N$ in $M$, and the module composition is
defined by

$ r(m + N) = r m + N; $<eq:factor-module-product>

it is well defined because $N$ is a submodule. The mapping $nu: m -> m + N$,
which maps $m in M$ onto the coset containing it, is by
@eq:factor-module-product an $R$-homomorphism of $M$ onto $M slash N$, called
the _natural mapping_#idx("Natural mapping") or _natural homomorphism_ of $M$
onto $M slash N$.

We state without proof some straightforward analogues of the various
homomorphism theorems for groups. The reader who is unfamiliar with modules will
profit from working out detailed proofs of these results.

#claim[
  Let $M, N$ be $R$-modules, and let $f: M -> N$ be an $R$-homomorphism of $M$
  onto $N$. Let $M_1 = f^(-1) lr((0))$ be the kernel of $f$; then $M_1$ is a
  submodule of $M$, and $M slash M_1 ≅ N$.
]<prop:module-first-isomorphism>

More specifically, let $nu$ be the natural mapping of $M$ onto $M slash M_1$.
Then

$ tilde(f): nu(m) -> f(m) $

is the required isomorphism of $M slash M_1$ onto $N$.

#claim[
  #source(66)
  Let $M, N$ be submodules of a common $R$-module. Then

  $ (M + N) slash M ≅ N slash (M inter N). $
]<prop:module-second-isomorphism>

#claim[
  Let $N$ be a submodule of the $R$-module $M$. There exists a one-to-one
  inclusion-preserving correspondence between the submodules of $M$ which
  contain $N$ and the submodules of $M slash N$.
]<prop:module-correspondence>

This correspondence is given as follows: let $nu: M -> M slash N$ be the natural
mapping. Then to each submodule $L$ of $M$ such that $L supset N$ corresponds
the submodule $nu(L) = L slash N$ of $M slash N$; conversely each submodule
$overline(L)$ of $M slash N$ determines a unique submodule $L$ of $M$ such that
$L supset N$, namely, $L = nu^(-1) lr((overline(L)))$. Furthermore, we have

$ M slash L ≅ (M slash N) slash (L slash N) $<eq:module-third-isomorphism>

whenever $M supset L supset N$.

#claim[
  Let $M$ be an $R$-module with submodules $M_1, dots.c, M_k$ such that

  $ M = M_1 ⊕ dots.c ⊕ M_k. $

  For each $i$, let $N_i$ be a submodule of $M_i$, and set

  $ N = N_1 + dots.c + N_k = N_1 ⊕ dots.c ⊕ N_k. $

  (See Exercise @exc:direct-sum-submodules.) Then

  $ M slash N ≅ (M_1 slash N_1) ∔ dots.c ∔ (M_k slash N_k). $
]<prop:direct-sum-quotients>

A final remark concerns the familiar connection between direct sums and
projections. Let $M = M_1 ⊕ dots.c ⊕ M_k$, and for each $i$, $1 <= i <= k$,
define a mapping $pi_i: M -> M_i$ by the rule

$ pi_i lr((m_1 + dots.c + m_k)) = m_i. $

Then all the ${pi_i}$ are elements of $Hom_R lr((M, M))$ and satisfy the
conditions

$
  1 = pi_1 + dots.c + pi_k, \
  pi_i^2 = pi_i, quad pi_i pi_j = pi_j pi_i = 0, quad i != j.
$

Conversely, given an $R$-module $M$ and any set of $R$-endomorphisms ${pi_i}$
satisfying these relations, the sets ${pi_i lr((M))}$ are submodules of $M$, and
$M$ is their direct sum. The $R$-endomorphisms ${pi_i}$ are called the
_projections_#idx(
  "Projections associated with a given direct sum decomposition",
) associated with the given direct sum decomposition, and a particular $pi_i$ is
called the _projection_ of $M$ onto $M_i$. The reader will find it instructive
to re-read the proof of Theorem @th:maschke with these definitions in mind.

=== Finiteness conditions <ss:module-finiteness-conditions>

#source(67)
For algebras and modules which are finite-dimensional vector spaces over fields,
all the conditions discussed in this subsection will automatically be satisfied.
The discussion in the general case, however, helps to clarify exactly what
hypotheses are needed in order to prove the theorems on composition series and
indecomposable modules in §§
@sec:composition-series–@sec:indecomposable-modules.

#definition[
  Let $M$ be an $R$-module. The submodules of $M$ are said to satisfy the
  _descending chain condition_#idx(
    "Descending chain condition",
    target: [@def:module-chain-conditions],
  ) (D.C.C.) if every chain of submodules of $M$

  $ M_1 supset M_2 supset M_3 supset dots.c $

  terminates, that is, if there exists an index $j$ such that
  $M_j = M_(j+1) = dots.c$. Analogously, the submodules of $M$ are said to
  satisfy the _ascending chain condition_ #idx(
    "Ascending chain condition",
    target: [@def:module-chain-conditions],
  ) (A.C.C.) if every chain of submodules of $M$

  $ M_1 subset M_2 subset M_3 subset dots.c $

  terminates. If the submodules of $M$ satisfy the A.C.C., we shall call $M$ a
  _noetherian module_.#idx(
    "Noetherian module",
    target: [@def:module-chain-conditions],
  ) A (left) _noetherian ring_#idx(
    "Noetherian ring",
    target: [@def:module-chain-conditions],
  )#idx("Left noetherian ring", target: [@def:module-chain-conditions]) $R$ is
  one for which the left regular module $lmodule(R, R)$ is a noetherian module;
  in other words, $R$ is a noetherian ring if and only if its left ideals
  satisfy the A.C.C.
]<def:module-chain-conditions>

#theorem[
  The following statements concerning the $R$-module $M$ are equivalent:

  #enum(
    numbering: "(i)",
    [The submodules of $M$ satisfy the A.C.C.],
    [Every submodule of $M$ is finitely generated.],
    [Every non-empty collection of submodules of $M$ contains a maximal element,
      that is, a submodule which is not properly contained in any other
      submodule in the collection.],
  )
]<th:noetherian-equivalences>

#proof[
  Statement (i) implies (ii): Suppose (ii) is false, and let $M^*$ be a
  submodule of $M$ which is not finitely generated. Then, by induction, we can
  construct an infinite sequence of elements $a_1, a_2, dots.c$ in $M^*$ such
  that if $M_k = R a_1 + dots.c + R a_k$, then for every $k$, $M_k$ is properly
  contained in $M_(k+1)$. This contradicts (i), and the first implication is
  proved.

  Statement (ii) implies (iii). Suppose (iii) is false. Then there exists a
  non-empty collection $X$ of submodules which has no maximal element. By
  mathematical induction, we can find submodules $M_1$,
  #source(68)
  $M_2, dots.c$ in $X$ such that for every $k$, $M_k$ is properly contained in
  $M_(k+1)$. The union $union_(k=1)^infinity M_k = M^*$ is evidently a submodule
  of $M$ although not necessarily a member of $X$. We prove that $M^*$ is not
  finitely generated. Suppose the contrary, namely, that
  $M^* = R m_1 + dots.c + R m_s$ for some $s$. Then each $m_i in M_(k_i)$ for
  some $k_i$, and, choosing the largest of the modules $M_(k_i)$, we conclude
  that $M^* = M_(k_i)$ for some index $k_i$ and hence that
  $M_(k_i+1) = M_(k_i)$. But this contradicts the way the submodules $M_k$ were
  constructed. To sum up, we have shown that if (iii) is false, then (ii) is
  false, and we can assert therefore that (ii) implies (iii).

  Statement (iii) implies (i). Suppose (i) is false. Then there exists an
  infinite properly ascending chain of submodules, and it is clear that this
  collection of submodules can have no maximal element. This completes the proof
  of the theorem.
  #footnote(numbering: _ => "†")[The proof of this theorem uses a disguised form
    of the Axiom of Choice; the theorem can also be proved using the Maximum
    Principle (§ @ss:maximum-principle).]
]

By the same method of proof, we have

#theorem[
  Let $M$ be an $R$-module. Then the submodules of $M$ satisfy the D.C.C. if and
  only if every non-empty collection of submodules of $M$ has a minimal element,
  that is, a submodule which does not properly contain any other submodule in
  the collection.
]<th:descending-chain-minimum>

We have already discussed the fact that $R$ itself may be regarded as a left
$R$-module $lmodule(R, R)$ and that the submodules of $lmodule(R, R)$ are the
left ideals of $R$. (Similarly, the submodules of the right module $R_R$ are the
right ideals of $R$.) By Theorem @th:noetherian-equivalences, we see that all
the left ideals of $R$ are finitely generated (as $R$-modules) if and only if
$R$ is a left noetherian ring in the sense of @def:module-chain-conditions. We
use this result in the course of the proof of the next theorem.

#theorem[
  Let $R$ be a left noetherian ring#idx(
    "Left noetherian ring",
    target: [@th:noetherian-finitely-generated-module],
  ), and let $M$ be a finitely generated $R$-module. Then every submodule of $M$
  is finitely generated.
]<th:noetherian-finitely-generated-module>

#proof[
  Since $M$ is finitely generated, there exist elements $m_1, dots.c, m_k$ in
  $M$ such that

  $ M = R m_1 + dots.c + R m_k. $

  We prove the theorem by induction on $k$, the result being vacuously true if
  $k = 0$. Thus we may assume $k >= 1$, and that every $R$-module which can be
  generated by fewer than $k$ elements has the property that all its submodules
  are finitely generated.

  #source(69)
  Let $N$ be a submodule of $M$. Every element $n$ in $N$ can be expressed,
  possibly in many ways, as an $R$-linear combination of the generators of $M$,

  $
    n = r_1 m_1 + dots.c + r_k m_k, quad r_i in R.
  $<eq:noetherian-generator-expression>

  For $n in N$, let $S(n)$ be the subset of $R$ consisting of all elements $r_1$
  which occur as the coefficient of $m_1$ in some expression for $n$ such as
  @eq:noetherian-generator-expression. Let

  $ S = union_(n in N) S(n). $

  We shall prove that $S$ is a left ideal in $R$ (possibly the zero ideal). Let
  $s, s' in S$; then there exist elements

  $
    n = s m_1 + s_2 m_2 + dots.c + s_k m_k, quad
    n' = s' m_1 + s'_2 m_2 + dots.c + s'_k m_k
  $

  in $N$. Then $s - s'$ is the coefficient of $m_1$ in some expression for
  $n - n'$, and $s - s' in S$. Further,
  $r n = r s m_1 + r s_2 m_2 + dots.c + r s_k m_k$, and so $r s in S$ for all
  $r in R$. Therefore $S$ is a left ideal in $R$.

  By Theorem @th:noetherian-equivalences [see also the discussion preceding the
  statement of this theorem], $S$ is a finitely generated $R$-module, and so
  there exist elements $s_1, dots.c, s_t$ in $S$ such that

  $ S = R s_1 + dots.c + R s_t. $<eq:noetherian-coefficient-ideal>

  For each $i$, $1 <= i <= t$, there exists $n_i in N$ such that
  $s_i in S(n_i)$. Now consider $n in N$ given by
  @eq:noetherian-generator-expression. We have $r_1 in S$, so by
  @eq:noetherian-coefficient-ideal we may write

  $ r_1 = x_1 s_1 + dots.c + x_t s_t, quad x_i in R. $

  Then we have

  $
    n - (x_1 n_1 + dots.c + x_t n_t) = y_2 m_2 + dots.c + y_k m_k
  $<eq:noetherian-generator-reduction>

  for some elements ${y_i}$ in $R$.

  Now let us set $M' = R m_2 + dots.c + R m_k$. Since the left side of
  @eq:noetherian-generator-reduction is in $N$, the right side is in
  $M' inter N$, and it follows that

  $
    N = R n_1 + dots.c + R n_t + (M' inter N).
  $<eq:noetherian-submodule-generators>

  The submodule $M' inter N$ is a submodule of $M'$, and $M'$ is generated by
  $k - 1$ elements. By our induction hypothesis, $M' inter N$ is finitely
  generated, and hence @eq:noetherian-submodule-generators implies that $N$ is
  finitely generated. This completes the proof.
]

Another proof of this theorem can be obtained by a simple modification of
Exercise @exc:artinian-finitely-generated-module below.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  #source(70)
  Let $M_1, dots.c, M_k$ be submodules of the $R$-module $M$ such that
  $M = M_1 ⊕ dots.c ⊕ M_k$. Show that every element of $M$ is expressible in one
  and only one way as $sum_(i=1)^k m_i$, $m_i in M_i$.
]<exc:direct-sum-uniqueness>

#exercise[
  Let the $R$-module $M$ be the direct sum of its submodules $M_1, dots.c, M_k$,
  and let $N_i$ be a submodule of $M_i$, $1 <= i <= k$. Prove that

  $ N_1 + dots.c + N_k = N_1 ⊕ dots.c ⊕ N_k. $

  Is every submodule of a direct sum itself a direct sum?
]<exc:direct-sum-submodules>

#exercise[
  An $R$-module having an $R$-basis is $R$-torsion-free, provided that $R$ has
  no divisors of zero.
]<exc:free-implies-torsion-free>

#exercise[
  Prove Theorems @prop:module-first-isomorphism through
  @prop:direct-sum-quotients.
]<exc:module-isomorphism-theorems>

#exercise[
  For the ring $R = K G$, consider the left $R$-module $M = K G$. Set

  $
    N = {sum_(x in G) alpha_x x: alpha_x in K, quad
      sum_(x in G) alpha_x = 0}.
  $

  Show that $N$ is an $R$-submodule of $M$, and discuss the structure of the
  quotient module $M slash N$.
]<exc:augmentation-submodule>

#exercise[
  Let $M, M_1$ be $R$-modules, and let $f in Hom_R lr((M, M_1))$. Suppose that
  $N$ is the kernel of $f$, and let $L$ be a submodule of $N$. Show that $f$
  induces an $R$-homomorphism of $M slash L$ into $M_1$.
]<exc:induced-module-homomorphism>

#exercise[
  Let $K$ be a field, and let $M$ be a finite-dimensional vector space over $K$.
  Show that $M$ is a $K$-module whose submodules satisfy both chain conditions.
  If $n = (M: K)$, prove that $M ≅ K ∔ dots.c ∔ K$ ($n$ summands).
]<exc:vector-space-chain-conditions>

#exercise[
  Let $N$ be a submodule of the $R$-module $M$, and let $N'$ be a submodule of
  the $R$-module $M'$. If $M ≅ M'$ and $N ≅ N'$, does it follow that
  $M slash N ≅ M' slash N'$?
]<exc:isomorphic-submodules-quotients>

#exercise[
  Let $M, N$ be $R$-modules for which there exist maps $f in Hom_R lr((M, N))$
  and $g in Hom_R lr((N, M))$ satisfying the conditions

  #enum(numbering: "(i)", [$f(M) = N$,], [$f dot g = "identity on" N$.])

  Prove that $g$ is one-to-one and that

  $ M ≅ N ∔ (M slash g(N)). $
]<exc:split-module-homomorphism>

#exercise[
  Any abelian additive group is automatically a $Z$-module, where $Z$ is the
  ring of rational integers. Give examples of $Z$-modules which fail to satisfy
  one or the other or both of the chain conditions.
  #hint[@exc:abelian-chain-condition-examples][To get a module which satisfies
    the D.C.C. but not the A.C.C., let $M$ be the additive group of all rational
    numbers whose denominators are powers of a fixed prime $p$, modulo the
    subgroup consisting of the integers. Prove that every proper submodule of
    this module is finite.
  ] <hint:abelian-chain-condition-examples>
]<exc:abelian-chain-condition-examples>

#exercise[
  What are the maximal submodules of the $K$-module $M$ given in Exercise
  @exc:vector-space-chain-conditions? What are the minimal submodules? What does
  this imply about the possible uniqueness of maximal or minimal submodules?
  [See Definition @def:maximal-minimal-submodules.]
]<exc:vector-space-maximal-minimal>

#source(71)
#exercise[
  Let $R$ be a commutative integral domain in which every ideal is principal.
  Show that the (left) ideals of $R$ satisfy the A.C.C.
]<exc:principal-ideal-noetherian>

#exercise[
  Let $N$ be a submodule of the $R$-module $M$. If $M$ is finitely generated, so
  is $M slash N$.
]<exc:finitely-generated-quotient>

#exercise[
  Let $N$ be a submodule of the $R$-module $M$, and suppose both $N$ and
  $M slash N$ are noetherian modules. Prove that $M$ is noetherian.
]<exc:noetherian-extension>

#exercise[
  Let $N$ be a submodule of the $R$-module $M$. If $N$ and $M slash N$ are both
  finitely generated, does it follow that $M$ is also finitely generated?
]<exc:finitely-generated-extension>

#exercise[
  Let $N$ be a submodule of the $R$-module $M$. Suppose the submodules of $N$
  and those of $M slash N$ satisfy the D.C.C. Prove that the submodules of $M$
  satisfy the D.C.C.
]<exc:artinian-extension>

#exercise[
  Let $M = M_1 + dots.c + M_k$, where the ${M_i}$ are submodules of the
  $R$-module $M$. If the submodules of each $M_i$ satisfy the D.C.C., so do
  those of $M$. The same result holds for the A.C.C. (Use Exercise
  @exc:artinian-extension.)
]<exc:chain-conditions-finite-sums>

#exercise[
  Suppose $M$ is a finitely generated $R$-module, and that the left ideals of
  $R$ satisfy the D.C.C. Prove that the submodules of $M$ also satisfy the
  D.C.C. [Write $M = R m_1 + dots.c + R m_k$, $m_i in M$. By Exercise
  @exc:chain-conditions-finite-sums, it suffices to show that the submodules of
  each $R m_i$ satisfy the D.C.C. Then prove that every submodule of $R m_i$ is
  of the form $A m_i$, where $A$ is a left ideal in $R$.]
]<exc:artinian-finitely-generated-module>
