#import "main-defs.typ": *
#import "statements.typ": *

== Quasi-Frobenius Rings <sec:quasi-frobenius-rings>

#idx("Quasi-Frobenius rings", target: [@sec:quasi-frobenius-rings])

Some explanation is required before plunging into what may seem to be a very
special subject. Let $A$ be a ring with minimum condition. In §
@sec:projective-modules, we saw that the left regular module $lmodule(A, A)$ is
always projective. The quasi-Frobenius rings are those rings with minimum
condition for which the left regular module is injective. The class of
quasi-Frobenius rings includes all semi-simple rings with minimum condition, as
well as all group algebras of finite groups, semi-simple or not. They receive
their name because of a representation-theoretic characterization of
quasi-Frobenius algebras to be studied in the next chapter. We shall confine
ourselves in this chapter to results that can be proved in the general context
of rings with minimum condition. Our definition of quasi-Frobenius rings is an
intrinsic one in terms of annihilators of one-sided ideals. This idea was first
discovered by M. Hall [@bib:Hall1939] for semi-simple algebras, and was made the
keystone of Nakayama's far-reaching theory of Frobenius and quasi-Frobenius
rings and algebras (Nakayama [@bib:Nakayama1939, I], [@bib:Nakayama1939, II]).
Our study of quasi-Frobenius rings is motivated partly by our interest in group
algebras, and partly by the fact that many results which can be proved rather
easily for semi-simple rings can
#source(406)
still be proved in a suitably generalized form for quasi-Frobenius rings, but
are false for general rings with minimum condition.

Before we give the definition of quasi-Frobenius rings, we derive a few
preliminary results. We shall assume throughout the rest of the chapter that $A$
is a ring with $1$ which satisfies the left minimum condition. Sometimes we
shall consider rings that satisfy also the right minimum condition, and under
these circumstances we may apply the results of Chapter
@ch:semi-simple-rings-and-group-algebras and in the first part of this chapter
to right $A$-modules as well as to left $A$-modules.

We shall use repeatedly the facts established in Chapter
@ch:representations-and-modules that the following statements concerning a left
$A$-module $M$ are equivalent:
#enum(
  numbering: "(a)",
  [$M$ is finitely generated;],
  [$M$ satisfies the A.C.C. and the D.C.C. for submodules; and],
  [$M$ has a composition series.],
)
In case $A$ also satisfies the right minimum condition, analogous statements can
be made concerning right modules.

Let $M$ be a left $A$-module, and let
$ M'=Hom_A lr((M,lmodule(A, A))) $
be the additive group whose elements are the $A$-homomorphisms of $M$ into
$lmodule(A, A)$. The abelian group $M'$ becomes a right $A$-module if we define
$ (phi a)(x)=phi(x)a, quad x in M,phi in M',a in A, $
and is the precise generalization to modules of the concept of dual vector space
(see the exercises following § @sec:projective-modules). We shall call $M'$ the
_dual_#idx("Dual module") of $M$. Similarly we can associate with every right
$A$-module $R$ its dual,
$ R'=Hom_A lr((R,A_A)), $
which becomes a left $A$-module if we define
$ (a psi)(r)=a psi(r), quad a in A,psi in R',r in R. $

Next we come to a concept whose importance in the theory of rings with minimum
condition was recognized by Nakayama and Dieudonné.

#definition[
  Let $M$ be a left $A$-module. The _socle_ of $M$ is the sum of all the
  irreducible submodules of $M$. Similarly we may define the socle of a right
  $A$-module. In particular, the _left socle_ of the ring $A$ is the socle of
  the left regular module $lmodule(A, A)$; the _right socle_ of $A$ is the socle
  of the right regular module $A_A$.
]<def:module-left-right-socle>
#idx("Socle", "definition of", target: [@def:module-left-right-socle])
#idx("Left socle", "definition of", target: [@def:module-left-right-socle])
#idx("Right socle", "definition of", target: [@def:module-left-right-socle])

#source(407)
In case $M$ is a finitely generated left $A$-module, Theorem
@th:complete-reducibility-equivalences implies that the socle of $M$ is the
unique maximal completely reducible submodule of $M$.

#definition[
  Let $S$ be a subset of $A$. The _left annihilator_ $l(S)$ of $S$ is defined as
  $ l(S)={a in A:a S=0}, $
  whereas the _right annihilator_ $r(S)$ is given by
  $ r(S)={a in A:S a=0}. $
]<def:left-right-annihilator>
#idx("Annihilator", target: [@def:left-right-annihilator])
#idx("Left annihilator", target: [@def:left-right-annihilator])
#idx("Right annihilator", target: [@def:left-right-annihilator])

We proceed to derive some simple consequences of the definitions.

#lemma[
  Let $A$ be a ring which satisfies both the left and right minimum conditions,
  and let $N=rad A$. The left socle of $A$ is the two-sided ideal $r(N)$,
  whereas the right socle is the two-sided ideal $l(N)$.
]<lem:ring-socles-radical-annihilators>

The proof is immediate by Exercise
@exc:completely-reducible-radical-annihilation.

#lemma[
  Let $e$ be an idempotent in a ring $A$, and let $N$ be a two-sided ideal in
  $A$. Then the dual of the left $A$-module $A e slash N e$ is isomorphic to the
  right $A$-module $e r(N)$.
]<lem:idempotent-quotient-dual-annihilator>

#proof[
  Let $V=A e slash N e$, and for each $b in e r(N)$, define a mapping
  $phi_b:V arrow A$ by setting
  $ phi_b lr((x+N e))=x b. $
  It is immediate that $phi_b$ is well defined and belongs to the dual $V'$ of
  $V$. The mapping $b mapsto phi_b$ is an $A$-homomorphism of $e r(N)$ into
  $V'$. If $phi_b=phi_(b')$ for $b,b' in e r(N)$, then
  $phi_b lr((e+N e))=phi_(b') lr((e+N e))$, and we have $e b=e b'$; consequently
  $b=b'$ because $b$ and $b'$ both belong to $e A$. This shows that
  $b mapsto phi_b$ is an $A$-isomorphism of $e r(N)$ into $V'$. For any
  $phi in V'$, let $b=phi(e+N e)$. Then $e b=b$, and, for all $a in A e$,
  $ phi(a+N e)=phi(a e+N e)=a phi(e+N e)=a b. $
  Moreover, for all $n in N$, $n b=phi(n(e+N e))=0$, so that
  $b in r(N) inter e A=e r(N)$ and $phi=phi_b$. Therefore $b mapsto phi_b$ is
  onto, and we have proved Lemma @lem:idempotent-quotient-dual-annihilator.
]

#definition[
  A ring $A$ satisfying the left minimum condition is called a _quasi-Frobenius
  ring_ if
  $ l(r(L))=L $
  #source(408)
  and
  $ r(l(J))=J $
  for every left ideal $L$ and right ideal $J$ in $A$.
]<def:quasi-frobenius-ring>
#idx(
  "Quasi-Frobenius rings",
  "definition of",
  target: [@def:quasi-frobenius-ring],
)

If $A$ is quasi-Frobenius, the mapping $L arrow r(L)$ sets up a one-to-one
inclusion reversing correspondence between the sets of left ideals and right
ideals in $A$. Because $A$ satisfies the maximum condition for left ideals by
Theorem @th:minimum-condition-ring-composition-series, it follows that $A$
satisfies the right minimum condition as well as the left minimum condition.

Our main objective in this section is to prove the following theorem:

#theorem[
  Let $A$ be a ring with identity which satisfies both the left and right
  minimum conditions. Then the following statements concerning $A$ are
  equivalent to one another:
  #case-list(
    numbering: "(i)",
    [#case[$A$ is a quasi-Frobenius ring.]<case:quasi-frobenius-annihilators>],
    [#case[If $P$ is an irreducible left $A$-module, the dual module $P'$ is an
        irreducible right $A$-module, and if $R$ is an irreducible right
        $A$-module, its dual $R'$ is an irreducible left $A$-module.]
      <case:quasi-frobenius-irreducible-duals>],
    [#case[$lmodule(A, A)$ is an injective left $A$-module.]
      <case:quasi-frobenius-injective-regular>],
  )
]<th:quasi-frobenius-equivalences>

#proof[
  First we show that @case:quasi-frobenius-annihilators implies
  @case:quasi-frobenius-irreducible-duals. By Corollary
  @cor:irreducible-module-principal-indecomposable-top, any irreducible left
  $A$-module $P$ is isomorphic to $A e slash N e$ for some primitive idempotent
  $e$, where $N=rad A$. By Lemma @lem:idempotent-quotient-dual-annihilator,
  $P' ≅ e r(N)$. Moreover,
  $ e r(N)=e A inter r(N e)=r(A(1-e)+N e), $
  and $A(1-e)+N e$ is a maximal left ideal in $A$ since
  $
    frac(A, A(1-e)+N e)
    =frac(A(1-e) ⊕ A e, A(1-e) ⊕ N e) ≅ A e slash N e.
  $
  Because $A$ is quasi-Frobenius, the right annihilator of a maximal left ideal
  is a minimal right ideal. Therefore $e r(N)$ is an irreducible right
  $A$-module. The same argument applies to irreducible right $A$-modules and
  their duals. This proves the implication @case:quasi-frobenius-annihilators
  $arrow$ @case:quasi-frobenius-irreducible-duals.
]

Before proceeding with the proof of the theorem, it is necessary to establish a
theorem about modules over rings which satisfy condition
@case:quasi-frobenius-irreducible-duals of Theorem
@th:quasi-frobenius-equivalences.

#definition[
  A left $A$-module $P$ and a right $A$-module $R$ are said to be _paired_ to
  $A$ if there exists a function $f:P times R arrow A$ such that
  $
    f(a x_1+b x_2,y) & =a f(x_1,y)+b f(x_2,y) \
    f(x,y_1 a+y_2 b) & =f(x,y_1)a+f(x,y_2)b
  $
  #source(409)
  for all $a,b in A$, $x$'s in $P$, and $y$'s in $R$. The pairing $(P,R,f)$ is
  said to be _non-degenerate_ if $f(x,R)=0$ implies $x=0$ and $f(P,y)=0$ implies
  $y=0$. For any subset $U$ of $P$, let
  $ (0:U)={y in R:f(U,y)=0} $
  and for $V subset R$, let
  $ (0:V)={x in P:f(x,V)=0}. $
]<def:nondegenerate-module-pairing>
#idx("Pairing", target: [@def:nondegenerate-module-pairing])
#idx("Non-degenerate pairing", target: [@def:nondegenerate-module-pairing])

If $(P,R,f)$ is a non-degenerate pairing, then for each $y in R$, the mapping
$lambda_y:P arrow A$ defined by
$ lambda_y lr((x))=f(x,y), quad x in P, $
is an element of $P'$, and the mapping $y mapsto lambda_y$ is an isomorphism of
$R$ into $P'$. The next theorem gives among other things a sufficient condition
for this mapping to carry $R$ onto $P'$.

#theorem(title: [Morita and Tachikawa [@bib:Morita1956]])[
  Let $A$ satisfy both the left and right minimum conditions, and let $(P,R,f)$
  be a non-degenerate pairing of finitely generated modules $P$ and $R$. Suppose
  condition @case:quasi-frobenius-irreducible-duals of Theorem
  @th:quasi-frobenius-equivalences is satisfied. Then the mapping
  $y mapsto lambda_y$ is an $A$-isomorphism of $R$ onto $P'$. For all submodules
  $U$ of $P$ and $V$ of $R$, we have
  $ (0:(0:U))=U, quad (0:(0:V))=V. $
]<th:morita-tachikawa-pairing-duality>
#idx("Morita-Tachikawa theorem", target: [@th:morita-tachikawa-pairing-duality])

#proof[
  As we remarked at the beginning of this section, the fact that $P$ is finitely
  generated implies that $P$ has a composition series
  $ P=P_0 supset P_1 supset P_2 supset dots supset P_(t-1) supset P_t=0. $
  <eq:paired-left-module-composition-series>
  Corresponding to the composition series
  @eq:paired-left-module-composition-series we have a normal series
  $ R=(0:P_t) supset (0:P_(t-1)) supset dots supset (0:P_0)=0 $
  <eq:paired-right-annihilator-series>
  of submodules of $R$. Let $V_i=P_(i-1) slash P_i$ be one of the composition
  factors of $P$, and for each coset $overline(y)=y+(0:P_(i-1))$ belonging to
  $(0:P_i) slash (0:P_(i-1))$, define a mapping $mu_(overline(y))$ of
  $V_i arrow A$ by
  $ mu_(overline(y)) lr((overline(x)))=f(x,y) $
  for $overline(x)=x+P_i in V_i$. The mapping $mu_(overline(y))$ is well defined
  and belongs to $V'_i$. Moreover, if for some $overline(y)$, we have
  $mu_(overline(y))=0$, then $f(x,y)=0$ for all $x in P_(i-1)$; consequently
  $y in (0:P_(i-1))$ and $overline(y)=0$. Therefore
  $overline(y) mapsto mu_(overline(y))$ is an $A$-isomorphism of
  $(0:P_i) slash (0:P_(i-1))$ into $V'_i$. Because of hypothesis
  @case:quasi-frobenius-irreducible-duals of Theorem
  @th:quasi-frobenius-equivalences, $V'_i$ is irreducible, and we conclude that
  #source(410)$(0:P_i) slash (0:P_(i-1))$ is either zero or irreducible.
  Therefore the normal series @eq:paired-right-annihilator-series for $R$ is
  actually a composition series when repeated terms are deleted.

  Let us denote the length of a composition series for a left $A$-module $P$ by
  $[P]_l$ and the composition series length of a right module $R$ by $[R]_r$.
  Then we have proved that $[P]_l >= [R]_r$. By the symmetry of $P$ and $R$, we
  obtain $[P]_l <= [R]_r$, and therefore,
  $ [P]_l=[R]_r. $
  On the other hand, we have a natural pairing of $P times P' arrow A$ given by
  $ (x,phi)=phi(x), quad phi in P',x in P. $
  Although we cannot conclude that this is a non-degenerate pairing, we do know
  that $phi(P)=0$ implies $phi=0$, and the argument given in the first part of
  the proof can be repeated to show that
  $ [P']_r <= [P]_l. $
  Finally, since $R$ is isomorphic to a submodule of $P'$, we have
  $ [R]_r <= [P']_r. $
  Combining these inequalities, we have
  $ [P]_l <= [R]_r <= [P']_r <= [P]_l. $
  Therefore all the inequalities are in fact equalities, and in particular
  $[R]_r=[P']_r$. This implies that the mapping $y mapsto lambda_y$ is onto, and
  the first assertion of Theorem @th:morita-tachikawa-pairing-duality is proved.

  For the second assertion, we begin with the fact that
  @eq:paired-right-annihilator-series is a composition series of $R$. By the
  argument in the first part of the proof,
  $
    P=(0:(0:P_0)) supset (0:(0:P_1)) supset dots
    supset (0:(0:P_(t-1))) supset 0
  $
  is a composition series for $P$. Because $(0:(0:P_i)) supset P_i$ for each
  $i$, it follows that $(0:(0:P_i))=P_i$ for each $i$. Because any submodule $U$
  of $P$ is a term in some composition series of $P$, we have
  $ (0:(0:U))=U $
  for all $U subset P$. Similarly $(0:(0:V))=V$ for all $V subset R$, and
  Theorem @th:morita-tachikawa-pairing-duality is proved.
]

Now we are ready to return to the proof of Theorem
@th:quasi-frobenius-equivalences.

#source(411)
#proof(head: none)[
  We shall prove that @case:quasi-frobenius-irreducible-duals implies
  @case:quasi-frobenius-injective-regular. By Theorem
  @th:injective-left-ideal-extension-criterion, it is sufficient to prove that
  if $L$ is a left ideal in $A$, then any homomorphism $eta$ of $L$ into
  $lmodule(A, A)$ can be extended to an endomorphism of $lmodule(A, A)$ and is
  therefore the restriction to $L$ of a right multiplication by a fixed element
  of $A$. We introduce first the non-degenerate pairing $(lmodule(A, A),A_A,f)$
  where
  $ f(x,y)=x y, quad x,y in A. $
  It is immediate that $(L,A_A slash (0:L),f_1)$ is also a non-degenerate
  pairing where $f_1$ is given by
  $ f_1 lr((x,overline(y)))=f(x,y)=x y $
  for $x in L$, $overline(y)=y+(0:L)$, $y in A$. Our given homomorphism $eta$ of
  $L$ into $lmodule(A, A)$ is an element of $L'$, and, applying Theorem
  @th:morita-tachikawa-pairing-duality to the pairing $(L,A_A slash (0:L),f_1)$,
  we see that $L' ≅ A_A slash (0:L)$. Therefore there exists an element $y in A$
  such that
  $ eta(x)=f_1 lr((x,overline(y)))=x y $
  for all $x in L$. This completes the proof that $lmodule(A, A)$ is an
  injective module.

  Finally we prove that @case:quasi-frobenius-injective-regular implies
  @case:quasi-frobenius-annihilators. The argument we present is due to Ikeda
  and Nakayama [@bib:Ikeda1954]. The proof is by repeated application of Theorem
  @th:injective-left-ideal-extension-criterion. Because of our assumption
  @case:quasi-frobenius-injective-regular, whenever we are given a homomorphism
  $eta$ from a left ideal $L subset A$ into $lmodule(A, A)$, we know that $eta$
  is the restriction to $L$ of a right multiplication.

  Consider first a principal right ideal $a A$, and let $b in r(l(a A))$. Then
  $l(a) subset l(b)$, and $x a arrow x b$ is a homomorphism of $A a$ onto $A b$.
  By Theorem @th:injective-left-ideal-extension-criterion, there exists $c in A$
  such that $a c=b$, and we have $b in a A$. Therefore $r(l(a A))=a A$ for any
  principal right ideal $a A$ since the inclusion $a A subset r(l(a A))$ is
  obvious. Next we show that for any two left ideals $L_1$ and $L_2$, we have
  $ r(L_1 inter L_2)=r(L_1)+r(L_2). $
  <eq:right-annihilator-left-ideal-intersection>
  The inclusion $r(L_1)+r(L_2) subset r(L_1 inter L_2)$ is obvious, and to prove
  the reverse inclusion, we shall set up another application of Theorem
  @th:injective-left-ideal-extension-criterion. Let $b in r(L_1 inter L_2)$, and
  consider the mappings $theta_1$ and $theta_2$ of $L_1 arrow L_1$ and
  $L_2 arrow L_2(1+b)$, respectively, defined by
  $ theta_1 lr((x_1))=x_1, quad x_1 in L_1 $
  and
  $ theta_2 lr((x_2))=x_2(1+b), quad x_2 in L_2. $
  #source(412)
  These mappings coincide on $L_1 inter L_2$ and hence define an
  $A$-homomorphism $theta$ of $L_1+L_2$ onto $L_1+L_2(1+b)$, namely
  $ theta(x_1+x_2)=theta_1 lr((x_1))+theta_2 lr((x_2)), quad x_i in L_i,i=1,2. $
  Again by Theorem @th:injective-left-ideal-extension-criterion, $theta(x)=x a$
  for all $x in L_1+L_2$ and some fixed $a in A$. Then $1-a in r(L_1)$, and
  $1+b-a in r(L_2)$. Therefore
  $ b=(1+b-a)-(1-a) in r(L_1)+r(L_2), $
  and we have proved @eq:right-annihilator-left-ideal-intersection.

  Now let $R$ be any right ideal in $A$. Because $A$ satisfies the right minimum
  condition and hence the right maximum condition, there exist elements
  $a_1,dots,a_s in R$ such that $R=a_1 A+dots+a_s A$. We note also the obvious
  relation
  $ l(a_1 A+dots+a_s A)=l(a_1 A) inter dots inter l(a_s A). $
  Then, by what has been proved, we have
  $
    r(l(R)) & =r(l(a_1 A+dots+a_s A))
              =r(l(a_1 A) inter dots inter l(a_s A)) \
            & =r(l(a_1 A))+dots+r(l(a_s A))=a_1 A+dots+a_s A=R.
  $

  We begin the final step of the proof with the observation that since
  $lmodule(A, A)$ is injective, Theorem @th:injective-direct-sum-summands
  implies that any direct summand of $lmodule(A, A)$ is injective. In
  particular, the left ideal $A e$ generated by a primitive idempotent $e$ is
  injective. Let $H$ be an irreducible submodule of $A e$. By Theorem
  @th:injective-hull-existence-uniqueness, $A e$ contains an injective hull
  $H^*$ of $H$. Then, by Theorem @th:injective-universal-direct-summand, $H^*$
  is a direct summand of $A e$. Since $A e$ is indecomposable, we see that $A e$
  is the injective hull of any one of its irreducible submodules $H$. By Theorem
  @th:injective-hull-existence-uniqueness again, $A e$ is a related extension of
  $H$, and it follows that $H$ is the unique minimal submodule of $A e$. Now let
  $A e_1$ and $A e_2$ be principal indecomposable modules with unique minimal
  submodules $H_1$ and $H_2$. Because of the uniqueness of the injective hull
  [Theorem @th:injective-hull-existence-uniqueness], $H_1 ≅ H_2$ if and only if
  $A e_1 ≅ A e_2$. Therefore there are as many non-isomorphic minimal left
  ideals in $A$ as there are non-isomorphic principal indecomposable modules,
  and, by Corollary @cor:principal-indecomposable-irreducible-correspondence, we
  conclude that every irreducible left $A$-module is $A$-isomorphic to some
  minimal left ideal in $A$.

  Now let $L$ be an arbitrary left ideal in $A$; then $L subset l(r(L))$, and we
  have to prove equality. Let us assume tentatively that the inclusion is
  proper. Then there exists a left ideal $L_0 subset l(r(L))$ such that
  $L_0 slash L$ is an irreducible left $A$-module. From what has been said,
  there exists a minimal left ideal $H$ of $A$ which is isomorphic to #source(
    413,
  )$L_0 slash L$; consequently there exists an $A$-homomorphism $zeta != 0$ of
  $L_0$ into $lmodule(A, A)$ such that $zeta(L)=0$. Then by Theorem
  @th:injective-left-ideal-extension-criterion, $zeta(x)=x c$, $x in L_0$, for a
  fixed $c in A$, and we have $L c=0$. Then $c in r(L)$ and
  $L_0 subset l(r(L)) subset l(c)$. Therefore $zeta(L_0)=L_0 c=0$ contrary to
  assumption. We conclude that $L=l(r(L))$, and Theorem
  @th:quasi-frobenius-equivalences is completely proved.
]

The next theorem states explicitly and somewhat more fully some properties of
quasi-Frobenius rings which have already made an appearance in the proof of
Theorem @th:quasi-frobenius-equivalences.

#theorem[
  Let $A$ be a quasi-Frobenius ring; let $N=rad A$. Then $l(N)=r(N)$, and
  consequently the left and right socles of $A$ are identical. Every principal
  indecomposable module $A e$ has a unique minimal submodule $l(N)e$. If $e$ and
  $f$ are primitive idempotents, then $l(N)e ≅ l(N)f$ if and only if
  $A e ≅ A f$.
]<th:quasi-frobenius-socle-indecomposables>

#proof[
  By Lemma @lem:idempotent-quotient-dual-annihilator and
  @case:quasi-frobenius-irreducible-duals of Theorem
  @th:quasi-frobenius-equivalences, we know that $e r(N)$ is an irreducible
  right $A$-module for every primitive idempotent $e$. Then $e r(N)N=0$ by
  Exercise @exc:completely-reducible-radical-annihilation, and, because the
  identity element $1$ is a sum of primitive idempotents, we have $r(N)N=0$.
  Therefore $r(N) subset l(N)$. The same argument with right and left modules
  interchanged shows that $l(N) subset r(N)$, and we conclude that $l(N)=r(N)$.
  By Lemma @lem:ring-socles-radical-annihilators, this implies that the left and
  right socles of $A$ are equal.

  Now let $A e$ be a principal indecomposable module. By
  @case:quasi-frobenius-irreducible-duals of Theorem
  @th:quasi-frobenius-equivalences and the counterpart of Lemma
  @lem:idempotent-quotient-dual-annihilator for right modules, $l(N)e$ is
  different from zero and is an irreducible submodule of $A e$. Because $A e$ is
  indecomposable and injective, it follows by the argument in the proof of
  Theorem @th:quasi-frobenius-equivalences that $l(N)e$ is the unique minimal
  submodule of $A e$, and that $A e$ is the injective hull of $l(N)e$. The last
  statement of the theorem is a consequence of the uniqueness of the injective
  hull.
]

In the case of a group algebra of a finite group, or more generally, if $A$ is a
symmetric algebra#idx("Symmetric algebra") (see §
@sec:centralizers-of-modules-over-symmetric-algebras), it can be proved that
$l(N)e ≅ A e slash N e$ for all primitive idempotents $e$. A proof of this fact
is outlined in Exercise @exc:symmetric-algebra-principal-indecomposable-socle.

#corollary[
  Let $A$ be a quasi-Frobenius ring. Then every irreducible left $A$-module is
  isomorphic to a left ideal in $A$.
]<cor:quasi-frobenius-irreducibles-left-ideals>

This result has already been proved in the derivation of Theorem
@th:quasi-frobenius-equivalences and follows from the last assertion of Theorem
@th:quasi-frobenius-socle-indecomposables because the number of distinct
irreducible $A$-modules is equal to the number of distinct principal
indecomposable modules.

#source(414)
#theorem[
  Let $M$ be a finitely generated module over a quasi-Frobenius ring $A$. Then
  $M$ is projective if and only if $M$ is injective.
]<th:quasi-frobenius-projective-injective>

#proof[
  By Theorem @th:quasi-frobenius-equivalences, $lmodule(A, A)$ is an injective
  module, hence any finitely generated free left $A$-module is injective. If $M$
  is projective, then $M$ is a direct summand of a free module, and is injective
  by Theorem @th:injective-direct-sum-summands. Conversely, suppose $M$ is an
  injective left $A$-module. Since $M$ is a direct sum of a finite number of
  indecomposable modules, it is sufficient to prove that an injective
  indecomposable module $M$ is projective. Let $M_1$ be an irreducible submodule
  of $M$. Then $M$ is the injective hull of $M_1$, whereas by Theorem
  @th:quasi-frobenius-socle-indecomposables and its corollary, $M_1$ is
  isomorphic to the unique minimal subideal of some principal indecomposable
  module $A e$. Since $A e$ is the injective hull of its unique minimal
  subideal, the uniqueness of the injective hull implies that $A e ≅ M$, proving
  that $M$ is projective. This completes the proof of Theorem
  @th:quasi-frobenius-projective-injective.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  In connection with Theorem @th:quasi-frobenius-equivalences, prove the
  implication @case:quasi-frobenius-irreducible-duals $arrow$
  @case:quasi-frobenius-annihilators as a direct application of Theorem
  @th:morita-tachikawa-pairing-duality using the pairing $(lmodule(A, A),A_A,f)$
  where $f(a,b)=a b$, $a,b in A$.
]<exc:quasi-frobenius-duality-annihilator-criterion>

#exercise[
  Prove that the following rings are quasi-Frobenius:
  #case-list(
    numbering: "(a)",
    [#case[A semi-simple ring with minimum condition.]
      <case:quasi-frobenius-semi-simple-ring>],
    [#case[The ring $A_n$ of all $n times n$ matrices with coefficients in a
      quasi-Frobenius ring $A$.]<case:quasi-frobenius-matrix-ring>],
    [#case[A proper homomorphic image of a commutative principal ideal domain
        $D$. In particular, if $M$ is a finite-dimensional vector space over a
        field $K$, and if $T$ is a linear transformation on $M$, the algebra
        $K[T]$ of all polynomials in $T$ is a quasi-Frobenius ring.]
      <case:quasi-frobenius-polynomial-transformation-ring>],
    [#case[The group ring $A G$ of a finite group $G$ with coefficients in a
      quasi-Frobenius ring $A$. In particular, the group algebra $K G$ of a
      finite group $G$ over a field $K$ is quasi-Frobenius.
      #hint[@exc:quasi-frobenius-ring-examples][
        $A G$ consists of all formal linear combinations $sum a_g g$,
        $a_g in A$, $g in G$. Define a pairing $f$ of $A G times A G arrow A$ by
        setting $f(sum a_g g,sum b_g g)=c$ where $c$ is the coefficient of $1$
        in the product $(sum a_g g)(sum b_g g)$. Prove that $f$ is a
        non-degenerate pairing of $A G times A G$ to $A$ where $A G$ is viewed
        as a left or right $A$-module. Apply the Morita-Tachikawa theorem
        @th:morita-tachikawa-pairing-duality to conclude that, for any left
        ideal $L$ or right ideal $R$ in $A G$, we have $(0:(0:L))=L$ and
        $(0:(0:R))=R$. Finally show that these relations imply that $l(r(L))=L$
        and $r(l(R))=R$.
      ]<hint:quasi-frobenius-ring-examples>
    ]<case:quasi-frobenius-group-ring>],
  )
]<exc:quasi-frobenius-ring-examples>

#exercise[
  Let $T$ be a linear transformation of a vector space $V$ over a field $K$, and
  let $K[T]$ be the subalgebra of $Hom_K lr((V,V))$ generated by $1$ and $T$.
  Then $K[T] ≅ K[X] slash (m(X))$ where $m(X)$ is a non-zero polynomial of least
  degree such that $m(T)=0$. It is an elementary result that there exists a
  vector $v in V$ #source(415)whose order ideal is $(m(X))$, and therefore
  $K[T]v ≅ K[T]$ as left $K[T]$-modules. By the result of Exercise
  @exc:quasi-frobenius-ring-examples
  @case:quasi-frobenius-polynomial-transformation-ring and Theorem
  @th:quasi-frobenius-equivalences, $K[T]$ is an injective $K[T]$-module: hence
  $K[T]v$ is a $K[T]$-direct summand of $V$. Apply this result to prove that the
  following statements are equivalent:
  #enum(
    numbering: "(a)",
    [$V$ is an indecomposable $K[T]$-module;],
    [$V$ is a cyclic $K[T]$-module; and the minimal polynomial $m(X)$ of $T$ is
      a prime power.],
  )
  From this result and the Krull-Schmidt theorem#idx("Krull-Schmidt theorem")
  follows the elementary divisor theorem#idx("Elementary divisor theorem"),
  namely, that $V$ is a direct sum of cyclic indecomposable $K[T]$-submodules
  $V_1,dots,V_r$, such that the minimal polynomials of the restrictions of $T$
  to the submodules $V_1,dots,V_r$ are uniquely determined prime powers, called
  the _elementary divisors_ of $T$. Then, as for finite abelian groups (§
  @sec:abelian-groups), it is easy to prove the invariant factor theorem#idx(
    "Invariant factor theorem",
  ), namely that $V$ is a direct sum of cyclic $K[T]$-submodules $W_1,dots,W_s$
  such that the minimal polynomials $d_i lr((X))$ of $T$ restricted to the
  spaces $W_i$ have the property that $d_i lr((X)) divides d_(i+1) lr((X))$,
  $i=1,2,dots$. (Curtis has given this approach to the elementary divisor theory
  of a single linear transformation in lectures at the University of Wisconsin;
  this idea has also been sketched by Brauer [@bib:Brauer1948].)
]<exc:linear-transformation-elementary-divisors>

#exercise[
  Is every homomorphic image of a quasi-Frobenius ring quasi-Frobenius? (see
  Nakayama [@bib:Nakayama1939, I].)
]<exc:quasi-frobenius-homomorphic-images>

#exercise[
  Prove that, if $A$ is a ring with $1$, satisfying the left and right minimum
  conditions, then $lmodule(A, A)$ is an injective left $A$-module if and only
  if $A_A$ is an injective right $A$-module.
]<exc:left-right-self-injective-ring>
