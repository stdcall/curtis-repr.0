#import "main-defs.typ": *
#import "statements.typ": *

== The Structure of Simple Rings <sec:the-structure-of-simple-rings>

A ring with unity element satisfying the minimum condition was called
_semi-simple_ if it contained no non-zero nilpotent left ideals, and _simple_ if
it contained no non-trivial two-sided ideals. In the preceding section, we
showed that every semi-simple ring is expressible as a direct sum of a finite
number of simple subrings which are at the same time two-sided ideals. We are
now faced with the problem of determining all simple rings, and shall begin by
investigating a special type of simple ring which will turn out to be the
prototype for all simple rings.

#idx("Skewfield", target: [@sec:the-structure-of-simple-rings])
Let $D$ be a skewfield (that is, division ring), and let $M$ be a right
$D$-module with a finite basis ${m_1, dots, m_n}$. We shall refer to $M$ as an
_$n$-dimensional right vector space_ over $D$.
#idx("$n$-dimensional right vector space")
Most of the results on vector spaces over fields carry over unchanged to the
more general situation of vector spaces over skewfields (see van der Waerden,
@bib:Waerden1949[_Modern Algebra I_], section 33), and we shall use them freely
when necessary.

Set
$ R = Hom_D lr((M, M)); $
then $R$ is the set of all homomorphisms $f: M arrow M$ for which
$ f(m alpha) = f(m) alpha, quad m in M, alpha in D. $
As in the case of vector spaces over fields, $R$ can be made into a ring by
defining for $f, g in R$:
$
  (f + g): m mapsto f(m) + g(m), quad
  (f g): m mapsto f(g(m)), quad m in M.
$
For each $f in R$, we may write
$ f(m_j) = sum_(i=1)^n m_i alpha_(i j), quad alpha_(i j) in D. $
<eq:right-vector-space-endomorphism-coordinates>
Let $bold(F) = (alpha_(i j))$ be the matrix whose $(i, j)$-entry is
$alpha_(i j)$. If $D_n$ denotes the ring of all $n times n$ matrices with
entries in $D$, the map $f mapsto bold(F)$ gives a one-to-one mapping of $R$
into $D_n$. Indeed $R$ is mapped onto $D_n$, since, starting with an arbitrary
$(alpha_(i j)) in D_n$, equation @eq:right-vector-space-endomorphism-coordinates
serves to define an element $f in R$ for which $bold(F) = (alpha_(i j))$. If
$g in R$ maps onto $bold(G) = (beta_(i j)) in D_n$, then
#source(186)
$ (f + g)(m_j) = sum m_i (alpha_(i j) + beta_(i j)), $
$
  (f g)(m_j) = f{sum m_k beta_(k j)}
  = sum f(m_k) beta_(k j) = sum m_i alpha_(i k) beta_(k j).
$
These show that $f + g mapsto bold(F) + bold(G)$, $f g mapsto bold(F) bold(G)$,
so that the map $f mapsto bold(F)$ gives a ring isomorphism
$ R = Hom_D lr((M, M)) ≅ D_n. $
We may note further that this isomorphism permits us to turn $M$ into a left
$D_n$-module by defining
$ bold(F)(m) = f(m), quad m in M, $
where $bold(F) arrow.l.r f$.

We shall now show that $D_n$ is a simple ring. To begin with, we make $D_n$ into
a left $D$-module by setting
$ beta (alpha_(i j)) = (beta alpha_(i j)), quad beta in D. $
Since the identity matrix of $D_n$ is its unity element, it follows that every
left ideal of $D_n$ is also a $D$-subspace of $D_n$. If $e_(i j)$ denotes the
matrix with $1$ at position $(i, j)$ and zeros elsewhere, the elements
$ {e_(i j): 1 ≤ i, j ≤ n} $
form a left $D$-basis for $D_n$, and so the left dimension $(D_n: D) = n^2$.
Consequently the left ideals of $D_n$ satisfy the minimum condition. We note
also that the basis elements ${e_(i j)}$ of $D_n$ multiply according to the
rules
$ e_(i j) e_(j k) = e_(i k), quad e_(i j) e_(l k) = 0, quad l ≠ j. $

We observe next that $D_n e_(i i)$ is a left ideal of $D_n$, consisting of all
matrices with arbitrary $i$th column and zeros elsewhere. Therefore
$ D_n = D_n e_(1 1) ⊕ dots ⊕ D_n e_(n n) $
<eq:matrix-ring-column-ideal-decomposition>
gives a decomposition of $D_n$ into left ideals ${D_n e_(i i)}$. For each $i$,
we may see that $D_n e_(i i)$ is a minimal left ideal in $D_n$. Indeed, if $L$
is a non-zero left ideal of $D_n$ contained in $D_n e_(i i)$, choose $l in L$,
$l ≠ 0$. Then $l$ has a nonzero entry in its $i$th column. From $D_n l subset L$
it follows easily that $L$ contains all matrices with arbitrary $i$th column and
zeros elsewhere so $L = D_n e_(i i)$. Finally, to show that $D_n$ is simple we
need only prove that for each $i$ and $j$,
$ D_n e_(i i) ≅ D_n e_(j j) $<eq:matrix-column-ideals-isomorphic>
#source(187)as left $D_n$-modules. By
@prop:minimal-left-ideals-product-isomorphism, this will be the case if
$ e_(j j) D_n e_(i i) ≠ (0), $
and this is valid because
$ e_(j i) = e_(j j) e_(j i) e_(i i) in e_(j j) D_n e_(i i). $
This completes the proof that $D_n$ is a simple ring.

Now we come to the basic structure theorem for simple rings.

#theorem(title: emph[Wedderburn])[
  Let $A$ be a simple ring with minimum condition. Then $A ≅ Hom_D lr((M, M))$
  for some finite-dimensional right vector space $M$ over a skewfield $D$. The
  dimension $(M: D)$ and the skewfield $D$ are uniquely determined by $A$.
  #idx(target: [@th:wedderburn-simple-ring], "Wedderburn structure theorem")
]<th:wedderburn-simple-ring>
#idx("Simple ring", "structure of", target: [@th:wedderburn-simple-ring])

#proof[
  Let $M = A e$ be a fixed minimal left ideal in $A$, and let $A_L$ be the ring
  of endomorphisms of $M$ consisting of all left multiplications
  $a_L: m mapsto a m$, $m in M$. The map $a mapsto a_L$ is a homomorphism of $A$
  onto $A_L$, whose kernel is a two-sided ideal in $A$. Since $A$ is simple and
  $A_L ≠ 0$, the kernel is $(0)$, and $A ≅ A_L$.

  The next step is to observe that $M$ is an irreducible left $A$-module; hence
  by Schur's lemma (Exercise~@exc:schur-module-endomorphisms; see also
  @th:schur-algebra-endomorphisms) $D = Hom_A lr((M, M))$ is a skewfield. Let us
  write the elements $delta in D$ as right operators on $M$; then $M$ is a right
  vector space over $D$, and for every $a_L in A_L$, we have
  $ a_L lr((m delta)) = (a_L m) delta, quad m in M, delta in D. $
  Therefore $A_L subset Hom_D lr((M, M))$, and we shall prove that
  $A_L = Hom_D lr((M, M))$.

  From the many ways of proving this result, we choose a method due essentially
  to Brauer (see Weyl [@bib:Weyl1939], p. 91). His procedure contains the
  leading ideas of another theorem as well, which we shall consider in
  Chapter~@ch:non-semi-simple-rings.

  The general situation is this. We have a ring $A$, a left $A$-module $M$, and
  the ring $A_L$ of endomorphisms of $M$. Let $D = Hom_A lr((M, M))$, regarded
  as a ring of right operators on $M$. We have, in general, the inclusion
  $A_L subset Hom_D lr((M, M))$. Whenever $A_L = Hom_D lr((M, M))$, we say that
  the pair $(A, M)$ has the _double centralizer property_.#idx(
    "Double centralizer property",
  )

  The main assertion of Wedderburn's theorem is that $(A, M)$ has the double
  centralizer property, where $M$ is a minimal left ideal in the simple ring
  $A$. By Theorem~@th:semi-simple-ring-simple-component-decomposition, the
  direct sum $V = M ∔ dots ∔ M$ of a certain number of copies of $M$ is
  $A$-isomorphic to the left regular module $lmodule(A, A)$. We have for this
  latter module the #source(188)following result:
]

#lemma[
  Let $A$ be a ring with $1$. Then the pair $(A, lmodule(A, A))$ has the double
  centralizer property.
]<lem:regular-module-double-centralizer>

#proof[
  Let $delta in D = Hom_A lr((lmodule(A, A), lmodule(A, A)))$, and let
  $d = 1 delta$, that is, the image of $1$ under the map $delta$. Then for all
  $a in A$, since $delta in D$ we have
  $ a delta = (a 1) delta = a(1 delta) = a d, $
  and thus $delta$ is the right multiplication $d_R$. The associative law shows
  that every right multiplication is in $D$, and we have proved that $D = A_R$.
  Similarly, $Hom_D lr((lmodule(A, A), lmodule(A, A))) = A_L$, and the lemma is
  proved.
]

The fact that the pair $(A, M)$ has the double centralizer property is now an
immediate consequence of the next lemma.

#lemma[
  Let $V = M ∔ dots ∔ M$ be the external direct sum of $k$ copies of a left
  $A$-module $M$, for some positive integer $k$. If $(A, V)$ has the double
  centralizer property, then $(A, M)$ also has the double centralizer property.
]<lem:direct-power-double-centralizer>

#proof[
  The elements of $V$ are $k$-tuples $v = (m_1, dots, m_k)$, $m_i in M$. Let
  $D = Hom_A lr((M, M))$, and let $f in Hom_D lr((M, M))$. Define an
  endomorphism $f^*$ of $V$ by setting
  $ f^* v = (f m_1, dots, f m_k), quad v = (m_1, dots, m_k) in V. $
  Now let $theta in D^* = Hom_A lr((V, V))$, and write
  $v = (m_1, dots, m_k) = v_1 + dots + v_k$ where
  $v_i = (0, dots, 0, m_i, 0, dots, 0)$. Write
  $v_i theta = (v_(i 1), dots, v_(i k))$, $v_(i j) in M$, and note that the map
  $m_i mapsto v_(i j)$ is a well-defined additive map of $M$ into $M$ which we
  shall denote by $theta_(i j)$, $1 ≤ i, j ≤ k$. Then we have for $1 ≤ i ≤ k$,
  $
    v_i theta = (0, dots, 0, m_i, 0, dots, 0)theta
    = (m_i theta_(i 1), dots, m_i theta_(i k)).
  $
  For $a in A$, we have $(a v_i)theta = a(v_i theta)$ since
  $theta in D^* = Hom_A lr((V, V))$. This implies that, for all $m in M$ and
  each $j$, $1 ≤ j ≤ k$, $(a m)theta_(i j) = a(m theta_(i j))$, and hence each
  $theta_(i j) in Hom_A lr((M, M)) = D$. Since $f in Hom_D lr((M, M))$, we have
  for each $i$, $1 ≤ i ≤ k$,
  $
    (f^* v_i)theta &= (0, dots, 0, f m_i, 0, dots, 0)theta
    = ((f m_i)theta_(i 1), dots, (f m_i)theta_(i k)) \
    &= (f(m_i theta_(i 1)), dots, f(m_i theta_(i k))) = f^*(v_i theta).
  $
  Since $v = sum v_i$, it follows that $f^* in Hom_(D^*) lr((V, V))$. By
  hypothesis $(A, V)$ has the double centralizer property, and so there exists
  an $a in A$ such that
  $ f^*(m_1, dots, m_k) = (a m_1, dots, a m_k), quad m_i in M. $
  #source(189)But $f^*(m_1, dots, m_k)$ is also equal to $(f m_1, dots, f m_k)$,
  and therefore we obtain $f m = a m$ for all $m in M$. Thus
  $Hom_D lr((M, M)) subset A_L$, and since the reverse inclusion holds in
  general, the proof of the lemma is completed.
]

Now we can finish the proof of the first part of Wedderburn's theorem. We know
that for a certain positive integer $k$, the direct sum $V$ of $k$ copies of $M$
is isomorphic to the left regular module $lmodule(A, A)$. By
Lemma~@lem:regular-module-double-centralizer, $(A, V)$ has the double
centralizer property, and so, by Lemma~@lem:direct-power-double-centralizer,
$(A, M)$ has the double centralizer property. Therefore $A ≅ Hom_D lr((M, M))$,
where $D$ is a skewfield.

Let us show next that $M$ is a finite-dimensional right vector space over $D$.
If not, then there exist elements ${m_1, m_2, dots}$ in $M$ such that for each
positive integer $t$, ${m_1, dots, m_t}$ are linearly independent over $D$. For
each $t$, define
$ I_t = {a in A: a m_1 = dots = a m_t = 0}. $
Then $I_t$ is a left ideal in $A$, and we have
$ I_1 supset I_2 supset I_3 supset dots. $
We show that the inclusions are proper. To settle this point, we use some basic
facts concerning infinite-dimensional vector spaces, namely that the linearly
independent set ${m_1, m_2, dots}$ can be supplemented to give a basis of $M$
over $D$ (see Jacobson [@bib:Jacobson1952], p. 239), and that a linear
transformation can be defined arbitrarily on a basis. It follows that we can
define linear transformations on $M$ which map ${m_1, m_2, dots}$ onto arbitrary
vectors in $M$. Since the left multiplications by elements of $A$ yield all
linear transformations of $M$ over $D$, for each $t$ there exists $a_t in A$
such that $a_t in I_t$, $a_t ∉ I_(t+1)$. Thus the inclusions are proper, and we
have shown that if $M$ is infinite dimensional, the assumption that $A$
satisfies the minimum condition is contradicted. Therefore the dimension
$(M: D)$ is finite.

Finally we come to the uniqueness assertion. We prove first the following lemma,
which is a generalization of the proof of
@lem:regular-module-double-centralizer:

#lemma[
  Let $M = A e$, $e^2 = e$, be a left ideal in a ring $A$ with minimum
  condition, and let $D = Hom_A lr((M, M))$, viewed as a ring of right operators
  on $M$. Then there exists an isomorphism $f: D ≅ e A e$ such that
  $m delta = m f(delta)$ for all $m in M$, $delta in D$.
]<lem:corner-endomorphism-ring>

#proof[
  Let $delta in D$, and define $f(delta) = e delta in A e$. Then
  $e f(delta) = e(e delta) = e delta = f(delta)$ so that $f(delta) in e A e$.
  The map $f: D arrow e A e$ has the further properties that
  $
    f(delta + delta') = f(delta) + f(delta'), quad
    f(delta delta') = f(delta) dot f(delta').
  $
  #source(190)If $f(delta) = 0$ then $e delta = 0$, and for all $a in A e$,
  $a delta = (a e)delta = a(e delta) = 0$ so that $delta = 0$ in $D$. Therefore
  $f$ is a ring isomorphism of $D$ into $e A e$. Finally let $x in e A e$, and
  define $delta in Hom_A lr((M, M))$ by setting $m delta = m x$, $m in M$. Then
  $f(delta) = e delta = e x = x$, and the mapping is onto. This completes the
  proof of the lemma.
]

We summarize what has been proved so far in this section as follows:

#claim[
  Let $A$ be a simple ring with minimum condition, and let $A e$ be a minimal
  left ideal in $A$ generated by a primitive idempotent $e$. Then
  $D = Hom_A lr((A e, A e))$ is a skewfield isomorphic to $e A e$, and the
  action of $D$ upon $A e$ is the same as right multiplication by $e A e$. The
  right vector space $A e$ over $e A e$ is finite dimensional, and if
  $n = (A e: e A e)$, then
  $ A ≅ Hom_(e A e) lr((A e, A e)) ≅ D_n. $
  The dimension $n$ can be characterized as the number of minimal left ideals
  appearing in a direct decomposition of $A$.
]<prop:simple-ring-corner-matrix-structure>

The uniqueness part of Wedderburn's theorem follows easily from
@prop:simple-ring-corner-matrix-structure. If also $A ≅ Delta_m$ where $Delta$
is a skewfield, then $m$ is the number of minimal left ideals in a direct sum
decomposition of $Delta_m$, whence $m = n$. Further, if $delta in Delta_m$ is
the matrix with $1$ at the $(1, 1)$ position and zeros elsewhere, then $delta$
is idempotent, and $Delta_m delta$ is a minimal left ideal of $Delta_m$.
However, we have shown that $delta Delta_m delta ≅ Delta$, and therefore
$Delta ≅ D$, since $e A e ≅ f A f$ for all primitive idempotents $e$ and $f$ in
$A$.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $M$ be a non-zero left $A$-module where $A$ is a semi-simple ring. Prove
  that $(A, M)$ has the double centralizer property.
  #hint[@exc:semi-simple-module-double-centralizer][
    See Lemma~@lem:regular-summand-double-centralizer.
  ]<hint:semi-simple-module-double-centralizer>
]<exc:semi-simple-module-double-centralizer>

#exercise[
  A left $A$-module $M$ is called _faithful_#idx("Faithful module") if
  $a M = 0$, $a in A$, implies $a = 0$. Prove that every simple ring has a
  faithful irreducible module. Further, if a ring $A$ with unity, satisfying the
  minimum condition, has a faithful irreducible module, then $A$ is simple.
]<exc:faithful-irreducible-module-simple-ring>

#exercise[
  Let $M$ be a faithful left $A$-module, and let $D = Hom_A lr((M, M))$ regarded
  as a ring of right operators on $M$. Prove that the map $a mapsto a_L$ maps
  $A$ isomorphically onto $A_L subset Hom_D lr((M, M))$.
]<exc:faithful-module-left-action-embedding>

#exercise[
  Keeping the notation of Exercise~@exc:faithful-module-left-action-embedding,
  set $B = Hom_D lr((M, M))$ regarded as a ring of left operators on $M$. Prove
  that $Hom_B lr((M, M)) = D$.
]<exc:endomorphism-double-commutant>

#exercise[
  Let $A$ be a semi-simple ring, and let $M$ be an irreducible left $A$-module.
  The map $theta: a mapsto a_L$ maps $A$ homomorphically into $Hom(M, M)$, and
  #source(191)the kernel of the map is the sum of those simple components
  $B_(M')$ of $A$ which come from ideals $M'$ not isomorphic to $M$. Further,
  let $M = A e$ where $e$ is idempotent, and set $D = Hom_A lr((M, M))$. Then
  show that
  $
    theta(A) ≅ "simple component" B_M "of" A
    ≅ Hom_D lr((M, M)).
  $
]<exc:irreducible-action-simple-component>

#exercise[
  Let $A$ be a ring with $1$ and satisfying the minimum condition, and let
  $N = rad A$. Let $M$ be an irreducible $A$-module and let
  $theta: a mapsto a_L$ where
  $ a_L: m mapsto a m, quad m in M. $
  Then we may take for $M$ a minimal left ideal in $A slash N$, and the image
  $theta(A)$ is isomorphic to that simple component of $A slash N$ which
  contains $M$.
]<exc:irreducible-action-radical-quotient-component>

#exercise[
  Let $bold(T) in K_n$, where $K$ is a field. The map $K[x] arrow K[bold(T)]$
  maps the ring $K[x]$ onto $K[bold(T)]$, and its kernel is an ideal in $K[x]$.
  This ideal is principal, generated by a monic polynomial $f(x)$, called the
  _minimum polynomial_ of $bold(T)$. #idx(
    "Minimum polynomial of a matrix",
    target: [@exc:matrix-generated-algebra-radical],
  ) Therefore
  $ K[bold(T)] ≅ K[x] slash (f(x)). $
  Let
  $ f(x) = product_(i=1)^m (f_i lr((x)))^(e_i) $
  be the factorization of $f(x)$ into powers of distinct irreducible
  polynomials. Using Exercise~@exc:polynomial-quotient-radical, show that
  #enum(
    numbering: "(i)",
    [$K[bold(T)]$ is semi-simple if and only if each $e_i = 1$ and],
    [$K[bold(T)]$ is simple if and only if $f(x)$ is irreducible.],
  )
]<exc:matrix-generated-algebra-radical>
