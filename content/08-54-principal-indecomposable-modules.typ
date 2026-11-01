#import "main-defs.typ": *
#import "statements.typ": *

== Principal Indecomposable Modules <sec:principal-indecomposable-modules>

#idx(
  "Modules, principal indecomposable",
  target: [@sec:principal-indecomposable-modules],
)

#idx(
  "Principal indecomposable modules",
  target: [@sec:principal-indecomposable-modules],
)

Throughout §§ @sec:principal-indecomposable-modules–@sec:projective-modules we
let $A$ denote a ring with minimum #source(380)condition, with unity element
$1$. In particular, as we have remarked in Chapter
@ch:semi-simple-rings-and-group-algebras, the results of this chapter are
applicable to finite-dimensional algebras over fields. The material on
semi-simple rings presented in Chapter @ch:semi-simple-rings-and-group-algebras
will be used frequently here without citing the reference each time.

As in the semi-simple case, it will be useful to consider the left regular
module $lmodule(A, A)$, the submodules of which are just the left ideals in the
ring $A$. Our first task is to show that $lmodule(A, A)$ has a composition
series and thus satisfies both the maximum and minimum conditions. This fact is
of course trivial if $A$ is a finite-dimensional algebra over a field. The
surprising result that it holds in general was proved first by Hopkins
[@bib:Hopkins1939].

#theorem[
  Let $A$ be a ring with minimum condition containing a unity element. Then
  $lmodule(A, A)$ has a composition series, and thus the left ideals of $A$
  satisfy both the D.C.C. and the A.C.C.
]<th:minimum-condition-ring-composition-series>
#idx(
  "Composition series",
  target: [@th:minimum-condition-ring-composition-series],
)

#proof[
  Setting $N=rad A$, we have
  $ N^s != 0, quad N^(s+1)=0 $
  for some integer $s$. Letting $N^0=A$, we may write the series of submodules
  $ A=N^0 supset N^1 supset N^2 supset dots supset N^s supset 0 $
  <eq:radical-power-composition-filtration>
  in which each module properly contains the next. For each $k$, $1<=k<=s+1$,
  consider the factor module
  $ M_k=N^(k-1) slash N^k. $
  Since $M_k$ is a submodule of $A slash N^k$ and this in turn is a homomorphic
  image of $lmodule(A, A)$, it follows that $M_k$ satisfies the minimum
  condition on submodules.

  On the other hand, we have $N M_k=0$ for each $k$, so by Exercise
  @exc:completely-reducible-radical-annihilation, $M_k$ is a completely
  reducible left $A$-module. From @cor:finite-completely-reducible-module, we
  conclude that $M_k$ satisfies the A.C.C. as well as the D.C.C. Thus each $M_k$
  has a composition series, and because of
  @eq:radical-power-composition-filtration, $lmodule(A, A)$ also has a
  composition series. This proves the result.
]

We may now apply the results of § @sec:indecomposable-modules to the module
$lmodule(A, A)$. We know that $lmodule(A, A)$ is expressible as a finite direct
sum $A_1 ⊕ dots ⊕ A_n$ of indecomposable submodules, and that these submodules
${A_i}$ are uniquely determined up to isomorphism and order of occurrence. This
justifies

#definition[
  Let $lmodule(A, A)=A_1 ⊕ dots ⊕ A_n$ be a decomposition of #source(
    381,
  )$lmodule(A, A)$ into non-zero indecomposable submodules ${A_i}$. These
  summands ${A_i}$ are called the (left) _principal indecomposable modules_ of
  $A$.
]<def:principal-indecomposable-module>
#idx(
  "Modules, principal indecomposable",
  "definition of",
  target: [@def:principal-indecomposable-module],
)
#idx(
  "Principal indecomposable modules",
  "definition of",
  target: [@def:principal-indecomposable-module],
)

It may very well happen that several of the summands ${A_i}$ are mutually
isomorphic. In any case, however, there are only a finite number of
non-isomorphic principal indecomposable modules of $A$.

Since the theory of non-semi-simple rings is a generalization of the semi-simple
case, it is enlightening to check, from time to time, what our definitions
become in the semi-simple case. If $A$ is semi-simple, we know that a non-zero
$A$-module is indecomposable if and only if it is irreducible. Thus the
decomposition of $lmodule(A, A)$ into non-zero indecomposable submodules is just
the decomposition of $lmodule(A, A)$ into irreducible submodules (i.e., minimal
left ideals of $A$), and so the principal indecomposable modules of $A$ are
precisely the minimal left ideals of $A$.

Returning to the general case, we begin by recalling some definitions from
Chapter @ch:semi-simple-rings-and-group-algebras.

#definition[
  Two idempotents $e,f$ in $A$ are said to be _orthogonal_ if $e f=f e=0$. An
  idempotent $e$ is called _primitive_ if it is impossible to express $e$ as the
  sum of two orthogonal idempotents.
]<def:orthogonal-primitive-idempotents>
#idx("Orthogonal idempotents", target: [@def:orthogonal-primitive-idempotents])
#idx("Primitive idempotent", target: [@def:orthogonal-primitive-idempotents])

In terms of this definition, we can now give a simple criterion for a left ideal
to be a principal indecomposable module.

#theorem[
  A left ideal $I$ of $A$ is a principal indecomposable module of $A$ if and
  only if $I=A e$ for some primitive idempotent $e$ in $A$.
]<th:principal-indecomposable-primitive-idempotent>

#proof[
  Let $e$ be an idempotent in $A$. We establish first that the left ideal $A e$
  is indecomposable if and only if $e$ is primitive. On the one hand, if
  $e=e_1+e_2$ is a sum of orthogonal idempotents, then
  $ A e=A e_1+A e_2 $
  is a decomposition of $A e$ into non-zero submodules (because $1 in A$), and
  the sum is direct since $e_1$ is a right unity for $A e_1$ and a right
  annihilator of $A e_2$. On the other hand, if $A e$ is decomposable, say
  $ A e=L_1 ⊕ L_2 $
  for non-zero submodules $L_1,L_2$, then we may write
  $ e=e_1+e_2, quad e_1 in L_1, e_2 in L_2, $
  #source(382)
  and it is easily seen that $e_1$ and $e_2$ are orthogonal idempotents.

  Now let $I$ be a left ideal of $A$. If $I=A e$ for some primitive idempotent
  $e in A$, then by the above $I$ is indecomposable. But also
  $ A=A e ⊕ A(1-e), $
  so that $I$ is a direct summand of $A$ and is thus a principal indecomposable
  module.

  Conversely, let $L$ be a principal indecomposable module of $A$, and write
  $ A=L ⊕ L' $
  where $L'$ is a left ideal of $A$. Then
  $ 1=e+e', quad e in L, e' in L', $
  and, as we have seen several times before, $e$ is an idempotent and $L=A e$.
  Since $L$ is indecomposable, $e$ is primitive. This proves the theorem.
]

In Theorem @th:minimal-left-ideal-corner-skewfield, we proved that given any
idempotent $e$ in a semi-simple ring $A$, the left ideal $A e$ is minimal if and
only if $e A e$ is a skewfield. The next two theorems establish the connection
in the general case between a left ideal $A e$ generated by an idempotent $e$
and the structure of the ring $e A e$.

#theorem[
  Let $e in A$ be idempotent, and let $N=rad A$. Then $e A e$ is a ring with
  minimum condition having unity element $e$, and
  $ rad(e A e)=e N e. $
]<th:corner-ring-minimum-condition-radical>

#proof[
  (See Exercise @exc:corner-ring-radical.) Clearly $e$ is the unity element in
  the ring $e A e$. Now let $L$ be a left ideal in $e A e$; then $A L$ is the
  smallest left ideal in $A$ containing $L$. We shall show that
  $ L=A L inter e A e. $
  Setting $L'=A L inter e A e$, clearly $L subset L'$. On the other hand,
  $L' subset e A e$ implies that $L'=e L'$, and so
  $ L'=e L' subset e A L=e A e dot L subset L $
  since $L$ is a left ideal in $e A e$. This shows that $L=L'$.

  Now let $L_1 supset L_2 supset dots$ be a descending chain of left ideals in
  $e A e$; then $A L_1 supset A L_2 supset dots$ is a descending chain of left
  ideals in $A$, and we have $A L_k=A L_(k+1)=dots$ for some $k$. Taking
  intersections with $e A e$, we obtain $L_k=L_(k+1)=dots$, and we have proved
  that $e A e$ #source(383)satisfies the minimum condition.

  Now let $N'=rad e A e$; clearly $e N e subset N'$. On the other hand, $A N'$
  is a left ideal in $A$, and we have
  $
    (A N')^r=A N' dot A N' dots A N'
    =A dot (N' e A e) dots (e A e)N' subset A(N')^r.
  $
  Since $N'$ is nilpotent, so is $A N'$, and thus $A N' subset N$. Hence
  $N' subset N$, and so $N'=e N' e subset e N e$, which proves the theorem.
]

#definition[
  Let $A$ be a ring with minimum condition and unity element $1$. We call $A$
  _completely primary_ if the set of non-units in $A$ forms a two-sided ideal of
  $A$.
]<def:completely-primary-ring>
#idx("Completely primary ring", target: [@def:completely-primary-ring])

The fact that when $A$ is completely primary, the ideal of non-units coincides
with the radical is proved, along with some other facts, in the following lemma.

#lemma[
  Let $A$ be a ring with minimum condition having a unity element. The following
  statements are equivalent:
  #case-list(
    numbering: "(i)",
    [#case[$A$ is completely primary.]<case:completely-primary-nonunits>],
    [#case[$A$ contains no idempotent distinct from $1$.]
      <case:completely-primary-unique-idempotent>],
    [#case[If $N$ is the radical of $A$, then $A slash N$ is a skewfield.]
      <case:completely-primary-radical-quotient>],
  )
]<lem:completely-primary-equivalences>

#proof[
  We give a cyclic proof. Assume @case:completely-primary-nonunits, and suppose
  that $e$ is an idempotent not equal to $1$. Then $e(1-e)=0$, so that $e$ and
  $1-e$ are both non-units. Because the sum of two non-units lies in the ideal
  of non-units, it follows that $1$ is a non-unit, which is of course
  impossible. Therefore no idempotent $e != 1$ can occur, and
  @case:completely-primary-unique-idempotent is proved.

  Assume @case:completely-primary-unique-idempotent, and let $N=rad A$. We shall
  prove that each element $a in A$ which is not contained in $N$ is a unit in
  $A$, which will imply @case:completely-primary-radical-quotient. The ideal
  $A a$ cannot be nilpotent since $a in.not N$. By Theorem
  @th:non-nilpotent-left-ideal-idempotent, it follows that $A a$ contains an
  idempotent $e$. But @case:completely-primary-unique-idempotent shows that
  $e=1$, so $A a=A$. Therefore $x a=1$ for some $x$. It remains to show that
  $a x=1$. If, to the contrary, $a x-1 != 0$, then $(a x-1)a=0$, and the left
  ideal $L_a={u in A:u a=0}$ is not equal to $0$. Since
  $L_a subset L_(a^2) subset dots$, Theorem
  @th:minimum-condition-ring-composition-series implies $L_(a^i)=L_(a^(i+1))$
  for some $i$. Let $u in L_(a^i)$. Then $u a^i=0$, and since $u=u x a$, we have
  $u x a^(i+1)=0$. Therefore $u x a^i=0$, and hence $u=u x a in L_(a^(i-1))$.
  Therefore $L_(a^i)=L_(a^(i-1))$. Continuing in this way, we see that $L_a=0$,
  contrary to assumption. Therefore @case:completely-primary-unique-idempotent
  implies @case:completely-primary-radical-quotient.

  Finally, assume @case:completely-primary-radical-quotient, and let $S$ be the
  set of non-units of $A$. Since $N$ is nilpotent, each element of $N$ is a
  non-unit of $A$, and so $N subset S$. To prove
  @case:completely-primary-nonunits, we shall show $N=S$. It is sufficient to
  prove that every element $z in.not N$ is a unit. By
  @case:completely-primary-radical-quotient the coset $z+N$ is a unit #source(
    384,
  )in the quotient ring $A slash N$. Therefore we can find $n in N$ and $y in A$
  such that
  $ z y+n=1. $
  Since $n$ is nilpotent, $1-n$ is a unit with $(1-n)^(-1)=1+n+n^2+dots$, and
  $z$ has a right inverse $y(1-n)^(-1)$. Similarly $z$ has a left inverse, and
  it follows that $z$ is a unit.
]

#theorem[
  An idempotent $e$ in $A$ is primitive if and only if $e A e$ is a completely
  primary ring. Therefore the left ideal $A e$ is indecomposable if and only if
  $e A e$ is completely primary.
]<th:primitive-idempotent-completely-primary-corner>

#proof[
  First suppose that $e$ is primitive. By Theorem
  @th:corner-ring-minimum-condition-radical, $e A e$ is a ring with minimum
  condition, and by Lemma @lem:completely-primary-equivalences, it is sufficient
  to prove that if $f$ is an idempotent in $e A e$, then $f=e$. Assume to the
  contrary that $f != e$; then $f in e A e$ and $f$ and $e-f$ are orthogonal
  idempotents whose sum is $e$, contrary to the assumption that $e$ is
  primitive. Therefore $f=e$ and $e A e$ is completely primary.

  Conversely, let $e A e$ be completely primary. Then $e$ is primitive, for if
  not, we have $e=e_1+e_2$ where $e_1$ and $e_2$ are orthogonal idempotents. We
  show that $e_1,e_2 in e A e$, contrary to
  @case:completely-primary-unique-idempotent of
  @lem:completely-primary-equivalences. We have $e=e^2=e e_1+e e_2$, and
  subtracting from the original equation, we obtain
  $ e_1+e_2-e e_1-e e_2=0. $
  Multiplying on the right by $e_1$ or $e_2$, we conclude that $e_1$ and $e_2$
  both belong to $e A$. Similarly they belong to $A e$, and Theorem
  @th:primitive-idempotent-completely-primary-corner is proved.
]

#corollary[
  A left ideal $A e$ generated by an idempotent $e$ is indecomposable if and
  only if the right ideal $e A$ is indecomposable.
]<cor:left-right-indecomposable-idempotent-ideals>

Again let us revert to the special case where $A$ is semi-simple. An idempotent
$e in A$ is primitive if and only if $A e$ is a minimal left ideal. On the other
hand, $e A e$ is completely primary if and only if $e A e slash e N e$ is a
skewfield, where $N=rad A$. Since $N=0$, we conclude from Theorem
@th:primitive-idempotent-completely-primary-corner that the left ideal $A e$ is
minimal if and only if $e A e$ is a skewfield, and so we again obtain Theorem
@th:minimal-left-ideal-corner-skewfield.

The next theorem establishes a basic relation between the principal
indecomposable modules of $A$ and the irreducible $A$-modules.

#theorem[
  Let $N=rad A$, and let $A e$ be a principal indecomposable module of $A$. Then
  $A e$ has a unique maximal submodule, and this submodule is $N e$. Two
  principal indecomposable #source(385)modules $A e$ and $A f$ are isomorphic if
  and only if the irreducible modules $A e slash N e$ and $A f slash N f$ are
  isomorphic.
]<th:principal-indecomposable-simple-top>

#proof[
  Let $L$ be any left ideal properly contained in $A e$ and suppose that $L$ is
  not nilpotent. By Theorem @th:non-nilpotent-left-ideal-idempotent, $L$
  contains an idempotent $e_1 != e$. Then $e=e_1+(e-e_1)$, and we have
  $e_1(e-e_1)=0$. It follows that $A e=A e e_1 ⊕ A e(e-e_1)$, and this
  contradicts our assumption that $A e$ is indecomposable. Therefore every left
  ideal properly contained in $A e$ is nilpotent, and the sum $N_1$ of all such
  left ideals is the unique maximal subideal of $A e$. Since $N_1$ is a sum of
  nilpotent left ideals, we have $N_1 subset N inter A e$. On the other hand,
  $N inter A e$ is a nilpotent left ideal properly contained in $A e$; hence
  $N inter A e subset N_1$, and so we have $N_1=N inter A e=N e$ as required.

  The “only if” part of the second assertion is clear, namely that if $A e$ and
  $A f$ are $A$-isomorphic so are $A e slash N e$ and $A f slash N f$, since the
  isomorphism will take the unique maximal subideal of $A e$ onto the unique
  maximal subideal of $A f$.

  Finally, suppose that $eta$ is an $A$-isomorphism of $A e slash N e$ onto
  $A f slash N f$, and set
  $ eta(e+N e)=u+N f $
  for some $u in A f$, $u in.not N f$. Since $e(e+N e)=e+N e$, we have
  $e u in.not N f$, and replacing $u$ by $e u$, we obtain an element
  $u in e A f$, $u in.not N$. Then $A e u$ is a left ideal contained in $A f$
  and not in $N f$, and, because $N f$ is the unique maximal subideal of $A f$,
  we have $A e u=A f$. In a similar way we find an element $v in f A e$,
  $v in.not N$, such that $A f v=A e$. Then $u v in e A e$, and
  $u v in.not e N e$; otherwise we have the impossible situation
  $A e=A e u v subset N$. By Theorem
  @th:primitive-idempotent-completely-primary-corner, $u v$ is a unit in the
  completely primary ring $e A e$. Now we consider the mapping
  $phi:b mapsto b u$ of $A e$ onto $A f$. Clearly $phi$ is an $A$-homomorphism.
  If $phi(b)=b u=0$ for some $b in A e$, then upon solving the equation
  $u v w=e$ for $w in e A e$, we obtain $0=b u v w=b e=b$. Therefore $phi$ is an
  $A$-isomorphism of $A e$ onto $A f$, and Theorem
  @th:principal-indecomposable-simple-top is proved.
]

_Remark._ Theorem @th:principal-indecomposable-simple-top gives an alternative
proof, independent of the Krull-Schmidt theorem#idx("Krull-Schmidt theorem"),
that the principal indecomposable modules appearing in two direct decompositions
of $lmodule(A, A)$ can be paired off into isomorphic pairs.

#theorem[
  Let $M$ be a left $A$-module which has a composition series, and let $A e$ be
  a principal indecomposable module of $A$. A necessary and sufficient condition
  that $M$ have a composition factor $A$-isomorphic to $A e slash N e$ is that
  $e M != 0$.
]<th:composition-factor-primitive-idempotent-test>
#idx(
  "Composition series",
  target: [@th:composition-factor-primitive-idempotent-test],
)

#source(386)
#proof[
  Let
  $ M=M_1 supset M_2 supset dots supset M_t supset M_(t+1)=0 $
  be a composition series of $M$, and suppose that $e M != 0$. If
  $e M_i subset M_(i+1)$ for all $i$, then $e M=e^t M subset M_(t+1)=0$ contrary
  to assumption. Therefore some composition factor $V=M_i slash M_(i+1)$ has the
  property that $e V != 0$. Then $A e v != 0$ for some $v != 0$ in $V$, and
  since $V$ is irreducible we have $A e v=V$. The mapping $a mapsto a v$ of
  $A e$ onto $V$ is an $A$-homomorphism whose kernel is a maximal submodule of
  $A e$. Since $A e$ has a unique maximal submodule, the kernel is $N e$ and
  $A e slash N e$ is isomorphic to $V$.

  Conversely, suppose $psi$ is an $A$-isomorphism of $A e slash N e$ onto a
  composition factor $V=M_i slash M_(i+1)$ of $M$. Then $psi(e+N e) != 0$, and
  we have $psi(e+N e)=v+M_(i+1)$ for some $v in M_i$, $v in.not M_(i+1)$. Since
  $e(e+N e)=e+N e$, we have $e v in.not M_(i+1)$, and we have $e M != 0$ as
  required.
]

#corollary[
  Every irreducible left $A$-module $V$ is isomorphic to $A e slash N e$ for
  some principal indecomposable module $A e$.
]<cor:irreducible-module-principal-indecomposable-top>

#proof[
  Since the identity element in $A$ is a sum of primitive idempotents, there
  exists a primitive idempotent $e$ such that $e V != 0$. By the preceding
  theorem, $V$ is isomorphic to $A e slash N e$.
]

#corollary[
  There is a one-to-one correspondence between classes of isomorphic principal
  indecomposable modules and classes of isomorphic irreducible left $A$-modules.
]<cor:principal-indecomposable-irreducible-correspondence>

#proof[
  The mapping ${A e} arrow {A e slash N e}$ gives the desired correspondence. We
  have in fact shown the following: Let
  $ lmodule(A, A)=A_1 ⊕ dots ⊕ A_n $
  be a decomposition of the left regular module $lmodule(A, A)$ into
  indecomposable submodules $A_1,dots,A_n$, and suppose these submodules to be
  numbered so that $A_1,dots,A_m$ are a full set of non-isomorphic modules among
  the ${A_i}$. Write $A_i=A e_i$ where $e_i$ is a primitive idempotent in $A$,
  and set
  $ V_i=A e_i slash N e_i, quad N=rad A. $
  Then $V_1,dots,V_m$ are a full set of non-isomorphic irreducible $A$-modules.
  Furthermore $A e_i ≅ A e_j$ $(1<=i,j<=n)$ if and only if $V_i ≅ V_j$.
]

Corollary @cor:principal-indecomposable-irreducible-correspondence is trivial
when $A$ is semi-simple. Corollary
@cor:irreducible-module-principal-indecomposable-top is a generalization of
Theorem @th:irreducible-module-minimal-left-ideal, and Theorem
@th:composition-factor-primitive-idempotent-test is a generalization of Exercise
@exc:irreducible-module-idempotent-test.

#source(387)
We conclude this section with some applications of the preceding results to
modules over finite-dimensional algebras. In this discussion, $A$ denotes always
a finite-dimensional algebra over a field $K$. All modules are assumed to be
finite-dimensional vector spaces over $K$.

If $V$ and $W$ are left $A$-modules, the _intertwining number_#idx(
  "Intertwining number",
) $i(V,W)$ is a non-negative integer defined by
$ i(V,W)=(Hom_A lr((V,W)):K). $
[See Definition @def:intertwining-number.] Our first result is

#theorem[
  Let $M$ be a left $A$-module, and let $e$ be an idempotent in $A$. Then
  $ (e M:K)=i(A e,M). $
]<th:idempotent-hom-space-dimension>

#proof[
  Let ${m_1,dots,m_r}$ be a $K$-basis for $e M$. For each $i$, $1<=i<=r$, define
  $phi_i in Hom_A lr((A e,M))$ by
  $ phi_i lr((a))=a m_i, quad a in A e. $
  It is immediate that the ${phi_i}$ belong to $Hom_A lr((A e,M))$. We show next
  that they are linearly independent over $K$. If $sum xi_i phi_i=0$,
  $xi_i in K$, we have
  $ sum xi_i phi_i lr((e))=sum xi_i (e m_i)=sum xi_i m_i=0 $
  since $m_i in e M$. The fact that the ${m_i}$ are linearly independent implies
  that $xi_1=dots=xi_r=0$, as we wished to show. Finally, let
  $phi in Hom_A lr((A e,M))$. Then $phi(e)=phi(e^2)=e phi(e) in e M$, and if we
  write $phi(e)=sum_1^r xi_i m_i$, $xi_i in K$, then for all $a in A$ we have
  $ phi(a e)=a phi(e)=sum_1^r xi_i a m_i=sum xi_i phi_i lr((a e)). $
  Therefore $phi=sum xi_i phi_i$, and Theorem @th:idempotent-hom-space-dimension
  is proved.
]

Our next result shows that if $e$ is a primitive idempotent, the intertwining
number $i(A e,M)$ counts the number of composition factors of $M$ which are
$A$-isomorphic to $A e slash N e$ [cf. @th:intertwining-number-multiplicity for
the completely reducible case].

#theorem[
  Let $K$ be a splitting field for a finite-dimensional algebra $A$, and let $M$
  be a left $A$-module. For any primitive idempotent $e in A$, the number of
  composition factors of $M$ which are $A$-isomorphic to $A e slash N e$, where
  $N=rad A$, is exactly $(e M:K)$.
]<th:split-composition-factor-idempotent-multiplicity>
#idx(
  "Composition factors",
  target: [@th:split-composition-factor-idempotent-multiplicity],
)

#proof[
  Let
  #source(388)
  $ M=M_1 supset M_2 supset dots supset M_(t+1)=(0) $
  be a composition series for $M$. Suppose that $k$ of the composition factors
  of $M$ are isomorphic to $A e slash N e$, and let these composition factors be
  ${M_(i_j) slash M_(i_j+1):i_1<i_2<dots<i_k}$. By
  @th:composition-factor-primitive-idempotent-test,
  $M_i slash M_(i+1) ≅ A e slash N e$ if and only if $e M_i subset.not M_(i+1)$.
  Therefore we can find ${m_(i_1),dots,m_(i_k)}$ in $M_(i_1),dots,M_(i_k)$
  respectively, such that
  $ e m_(i_j) in.not M_(i_j+1), quad 1<=j<=k. $
  Replacing $m_(i_j)$ by $e m_(i_j)$, we may assume that the ${m_(i_j)}$ belong
  to $e M$. Since $M_(i_j) slash M_(i_j+1)$ is irreducible for all $j$, we have
  $ A m_(i_j)+M_(i_j+1)=M_(i_j), quad 1<=j<=k, $
  and hence
  $ e M_(i_j)=e A e m_(i_j)+e M_(i_j+1), quad 1<=j<=k. $
  <eq:idempotent-composition-factor-generation>
  For any $M_i$ such that $i in.not {i_1,dots,i_k}$, we have
  $ e M_i subset M_(i+1). $

  Let $a mapsto overline(a)$ be the natural mapping of $A$ onto the semi-simple
  algebra $overline(A)=A slash N$ where $N=rad A$. From Lemma
  @lem:corner-endomorphism-ring we have $Hom_A lr(
    (overline(A) overline(e),
      overline(A) overline(e))
  ) ≅ overline(e) overline(A) overline(e)$, and
  $overline(e) overline(A) overline(e)=K dot overline(e)$ since $K$ is a
  splitting field for $A$ (see § @sec:extension-of-the-ground-field). Then we
  have $e A e=K dot e+e N e$, and, since $e N e M_i subset M_(i+1)$ for all $i$,
  we have from @eq:idempotent-composition-factor-generation the result that
  $ e M_(i_j)=K m_(i_j)+e M_(i_j+1), quad 1<=j<=k. $
  <eq:split-idempotent-composition-factor-generation>

  We prove finally that ${m_(i_1),dots,m_(i_k)}$ form a $K$-basis for $e M$.
  Obviously they are linearly independent. Now let $m in e M$. Then $m=e m$
  implies that $m in M_(i_1)$. By
  @eq:split-idempotent-composition-factor-generation there exists $xi_1 in K$
  such that
  $ m-xi_1 m_(i_1) in e M_(i_1+1), $
  and in fact $m-xi_1 m_(i_1) in M_(i_2)$. An easy induction argument shows that
  there exist elements $xi_1,dots,xi_k in K$ such that $m=sum xi_j m_(i_j)$, and
  the theorem is proved.
]

Now we indicate what can be done if $K$ is not a splitting field for $A$. This
result requires some theorems which will be proved in Chapter
@ch:splitting-fields-and-separable-algebras.

#theorem[
  Let $K$ be a perfect field, $A$ a finite-dimensional algebra over $K$, and $M$
  a left $A$-module. Let $k$ be the number of composition factors of $M$ which
  are $A$-isomorphic to $A e slash N e$, where $e$ is a primitive idempotent in
  $A$. Then
  #source(389)
  $ (e M:K)=k dot c, $
  where $c=(Hom_A lr((A e slash N e,A e slash N e)):K)$.
]<th:perfect-field-composition-factor-multiplicity>
#idx(
  "Perfect field",
  target: [@th:perfect-field-composition-factor-multiplicity],
)

#proof[
  Take a composition series ${M_i}$ and define elements ${m_(i_j)}$ as in the
  proof of Theorem @th:split-composition-factor-idempotent-multiplicity. Because
  $overline(A) overline(e)=A e slash N e$ is an irreducible $A$-module,
  $D^*=Hom_A lr(
    (overline(A) overline(e),
      overline(A) overline(e))
  )$ is a finite-dimensional division algebra over $K$. As in
  @th:split-composition-factor-idempotent-multiplicity,
  $D^* ≅ overline(e) overline(A) overline(e) ≅ e A e slash e N e$, and by
  Theorem @th:corner-ring-minimum-condition-radical, $e N e=rad e A e$.
  Moreover, because $K$ is a perfect field, $D^*$ is a separable algebra over
  $K$ (see Chapter @ch:splitting-fields-and-separable-algebras, especially the
  exercises in §§ @sec:separable-extensions-of-the-base-field and
  @sec:separable-algebras). By the Wedderburn-Malcev theorem#idx(
    "Wedderburn-Malcev theorem",
  ) in § @sec:the-wedderburn-malcev-theorem, we have
  $ e A e=D ⊕ e N e $
  where $D$ is a division algebra in $e A e$ such that $D ≅ D^*$. As in the
  proof of Theorem @th:split-composition-factor-idempotent-multiplicity, we
  obtain
  $ e M=D m_(i_1) ⊕ dots ⊕ D m_(i_k). $
  Counting dimensions over $K$, we have
  $ (e M:K)=(D:K)k, $
  and the theorem is proved.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $A=K G$ where $G$ is a $p$-group for a prime $p$, and $K$ is a field of
  characteristic $p$. Prove that the left regular module $lmodule(A, A)$ is
  indecomposable and hence that $lmodule(A, A)$ is the unique principal
  indecomposable $A$-module.
  #hint[@exc:p-group-algebra-principal-indecomposable][
    Use Theorem @th:p-group-modular-radical, which holds even when $K$ is not
    algebraically closed.
  ]<hint:p-group-algebra-principal-indecomposable>
]<exc:p-group-algebra-principal-indecomposable>

#exercise[
  Prove that every direct summand of $lmodule(A, A)$ is a sum of principal
  indecomposable $A$-modules. More generally, show that every direct summand of
  the module $lmodule(A, A) ∔ dots ∔ lmodule(A, A)$ ($n$ terms) is a direct sum
  of principal indecomposable $A$-modules.
]<exc:free-module-summand-principal-indecomposables>
