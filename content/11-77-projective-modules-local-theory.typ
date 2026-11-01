#import "main-defs.typ": *
#import "statements.typ": *
#import "diagrams/11-77-projective-modules-local-theory.typ": (
  projective-residue-kernel, projective-residue-lifting,
)

== Projective Modules: Local Theory <sec:projective-modules-local-theory>
#idx(
  "Local theory of projective modules",
  target: [@sec:projective-modules-local-theory],
)
#idx(
  "Projective module",
  "local theory",
  target: [@sec:projective-modules-local-theory],
)

We shall continue to use the notation and hypotheses introduced at the beginning
of the previous section. We have shown there that the behavior of a $G$-module
$M$ is in some sense determined by its behavior $mod P^k$ for sufficiently large
$k$. We wish to consider next the question of whether $M$ is a projective
$G$-module, and to show that the answer depends only upon what happens $mod P$.
The results of §@sec:projective-modules will be used freely.

#theorem[
  (Reiner [@bib:Reiner1956], Nakayama [@bib:Nakayama1956–@bib:Nakayama1957b]). A
  $G$-module $M$ is projective if and only if the associated
  $overline(G)$-module $overline(M)$ is projective, where $overline(M)=M\/P M$,
  $overline(G)=G\/P G$.
]<th:local-order-projectivity-reduction>
#idx(
  "Reiner-Nakayama theorem",
  target: [@th:local-order-projectivity-reduction],
)
#proof[
  If $M$ is projective, then $M$ is a direct summand of a free $G$-module. This
  clearly implies that $overline(M)$ is a direct summand of a free
  $overline(G)$-module, and so $overline(M)$ is also projective.

  Suppose conversely that $overline(M)$ is projective, and let us show that for
  each $G$-module $N$ we have $B(N,M) subset B'(N,M)$. This will imply that
  every exact sequence of $G$-modules
  $ 0->N->L->M->0 $
  #source(555)splits and hence that $M$ is projective. Let $F in B(N,M)$ be
  arbitrary, and set $V=(N,M;F)$, the module whose elements are ordered pairs
  $(n,m)$, $n in N$, $m in M$, where addition is componentwise and where
  $ g(n,m)=(g n+F(g)m,g m), quad g in G. $
  Then the associated $overline(G)$-module $overline(V)=V\/P V$ has the form
  $overline(V)=(overline(N),overline(M);overline(F))$ where $F$ induces the map
  $overline(F)$. Since $overline(M)$ is projective, there exists a homomorphism
  $overline(t)_0 in op("Hom")_(overline(K)) lr((overline(M),overline(N)))$
  such that
  $
    overline(F)(overline(g))=overline(g)overline(t)_0-overline(t)_0 overline(g),
    quad g in G.
  $
  Now it is easily verified that
  $
    overline(op("Hom")_R lr((M,N)))
    ≅op("Hom")_(overline(K)) lr((overline(M),overline(N))),
  $
  and so we may choose $t_0 in op("Hom")_R lr((M,N))$ whose image is
  $overline(t)_0$. Then for each $g in G$ the map
  $ F(g)-(g t_0-t_0 g) $
  carries $M$ into $pi N$, where $pi$ is such that $P=pi R$. Hence we may define
  $F_1$ by
  $ F_1 lr((g))=pi^(-1)lr({F(g)-(g t_0-t_0 g)}), quad g in G. $
  Since $F_1$ also satisfies condition @eq:order-binding-function-cocycle, we
  find that $F_1 in B(N,M)$, and so $(N,M;F_1)$ is also a $G$-module. Repeating
  the procedure, we may write
  $ F_2 lr((g))=pi^(-1)lr({F_1 lr((g))-(g t_1-t_1 g)}), quad g in G, $
  for some $t_1 in op("Hom")_R lr((M,N))$ and some $F_2 in B(N,M)$. Continuing
  in this way, we obtain
  $
    F(g) & =g(t_0+pi t_1+dots+pi^n t_n) \
         & quad -(t_0+pi t_1+dots+pi^n t_n)g+pi^(n+1)F_(n+1) lr((g)),
           quad g in G,
  $
  where each $t_i$ lies in $op("Hom")_R lr((M,N))$, and $F_(n+1) in B(N,M)$.
  Choose $n$ so large that $pi^(n+1)B(N,M) subset B'(N,M)$. Then the above
  equation shows that $F in B'(N,M)$. This completes the proof.
]

Along the same lines, we show next that a projective $G$-module is completely
determined by its behavior $mod P$.

#theorem[
  (Swan [@bib:Swan1959a], [@bib:Swan1959b], [@bib:Swan1960b]). Let $M$ and $N$
  be projective $G$-modules, and let bars denote passage to residues $mod P$.
  Then $M≅N$ if and only if $overline(M)≅overline(N)$.
]<th:swan-projective-reduction-isomorphism>
#idx("Swan theorem", target: [@th:swan-projective-reduction-isomorphism])
#idx(
  "Projective $G$-module, as determined by its behavior mod $p$",
  target: [@th:swan-projective-reduction-isomorphism],
)
#proof[
  Surely $M≅N$ implies $overline(M)≅overline(N)$, so that we need only consider
  the reverse implication. Let $theta:N->overline(M)$ be defined by #source(
    556,
  )$ N->N\/P N≅overline(M), $
  and regard $overline(M)$ as a $G$-module by means of
  $ g dot overline(m)=overline(g m), quad g in G. $
  (The condition that $overline(M)$ be $R$-torsion-free no longer holds, but it
  does not affect the proof.) We have a diagram
  $ #projective-residue-lifting() $
  where $t:M->overline(M)$ is the mapping $M->M\/P M$. Since $M$ is projective,
  there exists an $f in op("Hom")_G lr((M,N))$ making the diagram commutative,
  that is, $theta f=t$. We shall show that $f:M≅N$.

  For each $n in N$ we may choose an $m in M$ such that
  $ theta(n)=m+P M=t m=theta f(m). $
  Therefore $n-f(m) in P N$, and so we have proved that $N=P N+f(M)$. Hence
  $ N/f(M)=(P N+f(M))/f(M)=P dot N/f(M). $
  <eq:projective-reduction-cokernel-nakayama>
  If $N\/f(M)≠0$, it follows from the structure theory of modules over a
  principal ideal ring that $N\/f(M)$ is a finite direct sum of a free module
  with finite basis and modules of the form $R\/P^nu$, and clearly for any such
  sum, equation @eq:projective-reduction-cokernel-nakayama cannot
  hold.#footnote(numbering: _ => [†])[
    We have in fact proved: If $L$ is a finitely generated $R$-module such that
    $P L=L$, then $L=0$.
  ] Thus $f(M)=N$, and so $f$ is "onto."

  Next let $M'="kernel of" f$. Thus there exists an exact sequence
  $ #projective-residue-kernel() $
  But $N$ is projective, and so
  $ M≅M'∔N. $
  Therefore $overline(M)≅overline(M)'∔overline(N)$, which shows that
  $overline(M)'=0$ (since all the modules involved are vector spaces over
  $overline(K)$, and $overline(M)≅overline(N)$). This proves that $P M'=M'$, and
  so by the above argument $M'=0$. Therefore $M≅N$, and the result is proved.
]

It will now be necessary to work with the complete field $K^*$ rather #source(
  557,
)than with $K$. We have denoted by $R^*$ the ring of $P$-adic integers in $K^*$.
Then $R^*$ is a principal ideal domain, and torsion-free $R^*$-modules will have
$R^*$-bases. We shall discuss the method of "lifting idempotents," which will be
needed again in Chapter @ch:modular-representations.

Set $G^*=R^* G$, and topologize $G^*$ by saying that two elements $x,y in G^*$
are "close" if $x-y$ lies in a high power of the ideal $P^* G^*$. However, it is
easily verified that
$ (P^* G^*)^t=P^(*t)G^*, quad t=1,2,dots. $
Thus, for $x in G^*$, a complete system of neighborhoods of $x$ is given by
$ x+G^* supset x+P^* G^* supset x+P^(*2)G^* supset dots, $
whose intersection consists of the single element $x$. Indeed, for $y in G^*$,
$y≠x$, let $t$ be maximal such that $y in x+P^(*t)G^*$, and set
$rho(x, y)=2^(-t)$, $rho(x, x)=0$. Then $G^*$ is a metric space with distance
function $rho$.

Now let $lr({x_1,dots,x_m})$ be an $R^*$-basis of $G^*$. The preceding
discussion implies at once that given a sequence of elements of $G^*$, say
$
  sum_(i=1)^m alpha_i^((1))x_i, quad sum_(i=1)^m alpha_i^((2))x_i,
  quad dots, quad lr({alpha_i^((n))}) in R^*,
$
we have
$
  lim_(n->infinity)sum_(i=1)^m alpha_i^((n))x_i
  =sum_(i=1)^m lr((lim_(n->infinity)alpha_i^((n))))x_i,
$
the existence of either side implying the existence of the other.

The map $G^*->G^*\/P^* G^*=overline(G)$ is a ring homomorphism. For $x in G^*$,
let $overline(x)$ denote its image in $overline(G)$. We show that if $e in G^*$
is idempotent, so is $overline(e)$. Since $e^2=e$, clearly
$overline(e)^2=overline(e)$, and so we need show only that $overline(e)≠0$. But
if $overline(e)=0$ then $e in P^* G^*$, and thus
$ e^2 in (P^*)^2 G^*, quad e^3 in (P^*)^3 G^*, quad dots. $
This shows that $lim_(n->infinity)e^n=0$, which is impossible since
$e=e^2=e^3=dots$. Conversely, we have

#lemma[
  Let $epsilon in overline(G)$ be idempotent. Then there exists an idempotent
  $e in G^*$ such that $overline(e)=epsilon$.
]<lem:complete-order-idempotent-lifting>
#idx("Lifting idempotents", target: [@lem:complete-order-idempotent-lifting])
#proof[
  #case-list(
    numbering: "Step 1.",
    [#case[
      For each $n$, we have
      $ 1=(x+(1-x))^(2n)=sum_(j=0)^(2n)binom(2n, j)x^(2n-j)(1-x)^j. $
      Set #source(558)$
        f_n lr((x))=sum_(j=0)^n binom(2n, j)dot x^(2n-j)(1-x)^j.
      $
      <eq:idempotent-lifting-polynomial>
      Then $f_n lr((x)) in Z[x]$, and
      $
        f_n lr((x))≡0 quad (mod x^n),
        quad f_n lr((x))≡1 quad (mod (x-1)^n).
      $
      <eq:idempotent-lifting-polynomial-congruences>
      Since $f_n^2 lr((x))$ also satisfies the above congruences, we conclude
      that
      $ f_n^2 lr((x))≡f_n lr((x)) quad (mod x^n (x-1)^n). $
      <eq:idempotent-lifting-polynomial-idempotence>
      Replacing $n$ by $n-1$ in @eq:idempotent-lifting-polynomial-congruences
      further implies
      $ f_n lr((x))≡f_(n-1) lr((x)) quad (mod x^(n-1)(x-1)^(n-1)). $
      <eq:idempotent-lifting-polynomial-cauchy>
      Finally, direct computation shows
      $ f_1 lr((x))≡x quad (mod (x^2-x)). $
      <eq:idempotent-lifting-first-polynomial>
    ]<case:idempotent-lifting-polynomials>],
    [#case[
      Let $epsilon in overline(G)$ be idempotent, and choose $a in G^*$ such
      that $overline(a)=epsilon$. Then $overline(a^2-a)=epsilon^2-epsilon=0$, so
      $a^2-a in P^* G^*$. Therefore
      $ f_n lr((a))≡f_(n-1) lr((a)) quad (mod P^(*n-1)G^*), quad n≥2, $
      and so $lim_(n->infinity)f_n lr((a))=e$ exists in $R^* G$. Equation
      @eq:idempotent-lifting-polynomial-idempotence implies that $e^2=e$. On the
      other hand, we have
      $ f_n lr((x))≡x quad (mod (x^2-x)), quad n≥1, $
      so $e≡a$ $(mod P^* G^*)$; that is, $overline(e)=overline(a)=epsilon$. This
      completes the proof.
    ]<case:idempotent-lifting-limit>],
  )
]

#lemma[
  Let $epsilon_1,epsilon_2$ be orthogonal idempotents in $overline(G)$ (that is,
  $epsilon_1 epsilon_2=epsilon_2 epsilon_1=0$), and let $e in G^*$ be any
  idempotent such that $overline(e)=epsilon_1+epsilon_2$. Then there exist
  orthogonal idempotents $e_1,e_2 in G^*$ such that
  $ e=e_1+e_2, quad overline(e)_1=epsilon_1, quad overline(e)_2=epsilon_2. $
]<lem:orthogonal-idempotent-pair-lifting>
#proof[
  Choose $a in G^*$ such that $overline(a)=epsilon_1$, and set $b=e a e in G^*$.
  Then
  $
    overline(b)=overline(e)overline(a)overline(e)
    =(epsilon_1+epsilon_2)epsilon_1(epsilon_1+epsilon_2)=epsilon_1,
    quad b e=e b=b.
  $
  Therefore $b^2-b in P^* G^*$, whence $lr({f_n lr((b))})$ converges to an
  idempotent $e_1 in G^*$ such that
  $ overline(e)_1=overline(b)=epsilon_1, quad e_1 e=e e_1=e_1. $
  Setting $e_2=e-e_1$, we see that $e_2$ is idempotent, and
  $ e_1 e_2=e_2 e_1=0, quad overline(e)_2=overline(e)-overline(e)_1=epsilon_2. $
  This proves the result.
]

We have seen that there is a one-to-one correspondence between #source(
  559,
)decompositions of a group algebra into a direct sum of left ideals and
decompositions of $1$ into a sum of orthogonal idempotents. Let $1$ denote the
identity in $G^*$, $overline(1)$ in $overline(G)$.

#theorem[
  Let $overline(1)=epsilon_1+dots+epsilon_n$ be a decomposition into orthogonal
  idempotents in $overline(G)$. Then there exist orthogonal idempotents
  $e_1,dots,e_n$ in $G^*$ such that
  $ 1=e_1+dots+e_n, quad overline(e)_1=epsilon_1,dots,overline(e)_n=epsilon_n. $
]<th:orthogonal-idempotent-decomposition-lifting>
#proof[
  The result is trivial for $n=1$. Assume $n>1$ and that the result holds at
  $n-1$. Set $delta=epsilon_(n-1)+epsilon_n$. Then
  $ overline(1)=epsilon_1+dots+epsilon_(n-2)+delta $
  is an orthogonal decomposition, so by the induction hypothesis there exist
  orthogonal idempotents $e_1,dots,e_(n-2),e in R^* G$ such that
  $
    1=e_1+dots+e_(n-2)+e,
    quad overline(e)_1=epsilon_1,dots,overline(e)_(n-2)=epsilon_(n-2),
    quad overline(e)=delta.
  $
  Lemma @lem:orthogonal-idempotent-pair-lifting shows the existence of
  orthogonal idempotents $e',e'' in R^* G$ such that $e=e'+e''$,
  $overline(e)'=epsilon_(n-1)$, $overline(e)''=epsilon_n$. Then
  $1=e_1+dots+e_(n-2)+e'+e''$, and it is easily verified that this is an
  orthogonal decomposition. The result has thus been proved.
]

We now combine Swan's theorem @th:swan-projective-reduction-isomorphism with the
preceding theorem on lifting idempotents to obtain a characterization of the
projective $G^*$-modules.

Let
$ overline(G)=overline(G)epsilon_1⊕dots⊕overline(G)epsilon_m $
be a decomposition of the left regular module #lmodule(
  $overline(G)$,
  $overline(G)$,
) into indecomposable submodules, where
$ overline(1)=epsilon_1+dots+epsilon_m $
is the corresponding decomposition of $overline(1)$ into orthogonal idempotents
$lr({epsilon_i})$. These $lr({overline(G)epsilon_i})$ are then the principal
indecomposable modules of $overline(G)$, and we may suppose them indexed so that
no two of
$ overline(G)epsilon_1,dots,overline(G)epsilon_r $
are isomorphic, and each $overline(G)epsilon_j$, $r<j≤m$, is isomorphic to one
of the above.

By Theorem @th:orthogonal-idempotent-decomposition-lifting, there exist
orthogonal idempotents $lr({e_i})$ such that $overline(e)_i=epsilon_i$, $1≤i≤m$,
and
$ G^*=G^* e_1⊕dots⊕G^* e_m. $
Each $G^* e_i$ is projective, and we have
$overline(G^* e_i)=overline(G)epsilon_i$, $1≤i≤m$. From #source(560)Theorem
@th:swan-projective-reduction-isomorphism, we conclude that $G^* e_i≅G^* e_j$ if
and only if $overline(G)epsilon_i≅overline(G)epsilon_j$.

We now show

#theorem[
  #footnote(numbering: _ => [†])[
    The result can also be deduced readily from the Krull-Schmidt theorem
    @th:complete-order-krull-schmidt for $G^*$-modules. The relation between
    decompositions of $overline(G)$ and $G^*$ will be needed later on, however.
  ]Each projective $G^*$-module $M$ is of the form
  $ M≅a_1 lr((G^* e_1))∔dots∔a_r lr((G^* e_r)), quad a_i≥0, quad a_i in Z, $
  where the right-hand side denotes an external direct sum $a_1$ of whose
  summands are $G^* e_1,dots,a_r$ of whose summands are $G^* e_r$. The
  non-negative integers $lr({a_i})$ are uniquely determined by $M$.
]<th:complete-order-projective-classification>
#proof[
  From Theorem @th:local-order-projectivity-reduction, we know that
  $overline(M)$ is projective as $overline(G)$-module. By Theorem
  @th:projective-principal-indecomposable-equivalences, we may therefore write
  $
    overline(M)≅a_1 lr((overline(G)epsilon_1))
    ∔dots∔a_r lr((overline(G)epsilon_r)),
    quad a_i≥0, quad a_i in Z.
  $
  Set
  $ N=a_1 lr((G^* e_1))∔dots∔a_r lr((G^* e_r)). $
  Then $N$ is projective and $overline(M)≅overline(N)$, whence by Theorem
  @th:swan-projective-reduction-isomorphism also $M≅N$. This proves the result.
]

#corollary[
  Let $M$ be a projective $G^*$-module. Then $M$ is free if and only if
  $overline(M)$ is free.
]<cor:complete-order-projective-freeness-reduction>

We must now abandon our general approach and restrict ourselves to the case
$G=R H$, $H=$ finite group, $R=$ valuation ring in an algebraic number field
$K$. For this special case, we now prove a remarkable result which asserts that
a projective $G$-module is completely determined by its behavior over the field
$K$. To save space, we shall not give Swan's original proof, but rather shall
follow the method suggested by Rim (unpublished) and Giorgiutti
[@bib:Giorgiutti1960] (see also Bass [@bib:Bass1961]) which makes use of a
result that will be derived in Chapter @ch:modular-representations.

#theorem[
  (Swan [@bib:Swan1959a], [@bib:Swan1959b], [@bib:Swan1960b]). Let $M$ and $N$
  be projective $R H$-modules, where $H$ is a finite group. Then $M≅N$ if and
  only if $K M≅K N$, where as usual we have embedded $M$ in $K M=K⊗M$, and $N$
  in $K N$.
]<th:swan-projective-rational-isomorphism>
#idx("Swan theorem", target: [@th:swan-projective-rational-isomorphism])
#proof[
  We need prove only that $K M≅K N$ implies $M≅N$, the reverse implication being
  trivial. Choose a field $K'$ which is a finite extension of $K$ and which is a
  splitting field for $H$, and let #source(561)$R'$ be the valuation ring of
  $K'$ arising from any extension of the given valuation from $K$ to $K'$. Then
  $K M≅K N$ implies $K'M'≅K'N'$, where
  $ M'=R'M(=R'⊗_R M), quad N'=R'N. $
  Surely $M'$ and $N'$ are projective $R'H$-modules, and we shall show that if
  $K'M'≅K'N'$ then also $M'≅N'$. From Theorem
  @th:zassenhaus-reiner-local-extension-descent, it will follow that $M≅N$, and
  the theorem will be proved.

  Let $P'$ be the unique maximal ideal of $R'$, and set $overline(K)'=R'\/P'$,
  $overline(M)'=M'\/P'M'$, $overline(N)'=N'\/P'N'$. In Chapter
  @ch:modular-representations (Theorem
  @th:modular-reduction-composition-factor-independence) we shall show that the
  isomorphism $K'M'≅K'N'$ implies that $overline(M)'$ and $overline(N)'$ have
  the same composition factors. Let us write
  $ overline(K)'H=sum_(i=1)^m ⊕overline(K)'H dot epsilon_i, $
  a sum of indecomposable submodules, so numbered that those modules for $1≤i≤r$
  give all non-isomorphic modules among the above. Then we have, since
  $overline(M)'$ and $overline(N)'$ are projective,
  $
    overline(M)'=sum_(i=1)^r a_i lr((overline(K)'H dot epsilon_i)),
    quad overline(N)'=sum_(i=1)^r b_i lr((overline(K)'H dot epsilon_i)),
  $
  where the $lr({a_i})$ and $lr({b_i})$ are non-negative integers. With each
  principal indecomposable module $overline(K)'H dot epsilon_i$ is associated an
  irreducible module
  $
    F_i=(overline(K)'H dot epsilon_i)/((op("rad")overline(K)'H)epsilon_i),
    quad 1≤i≤r,
  $
  and we have shown in Chapter @ch:non-semi-simple-rings that $F_1,dots,F_r$ are
  a full set of irreducible $overline(K)'H$-modules. Set
  $ overline(K)'H dot epsilon_i≈sum_(j=1)^r c_(i j)F_j, quad 1≤i≤r, $
  the above indicating that each $F_j$ occurs $c_(i j)$ times as a composition
  factor of $overline(K)'H dot epsilon_i$. In Chapter
  @ch:modular-representations, we shall prove that the _Cartan matrix_
  $(c_(i j))$ is non-singular. Taking this for granted, we have
  $
    overline(M)'≈sum_(i,j)a_i c_(i j)F_j,
    quad overline(N)'≈sum_(i,j)b_i c_(i j)F_j.
  $
  Since $overline(M)'$ and $overline(N)'$ have the same composition factors,
  this gives
  $ sum_i (a_i-b_i)c_(i j)=0, quad 1≤j≤r. $
  Therefore $a_i=b_i$ for $1≤i≤r$ since $(c_(i j))$ is non-singular, and
  #source(562)consequently $overline(M)'≅overline(N)'$. Theorem
  @th:swan-projective-reduction-isomorphism now implies that $M'≅N'$, and so the
  result is established.
]

_Remark._ Swan's original proof of this theorem provides a new proof of the
non-singularity of the Cartan matrix $(c_(i j))$. His argument requires the
Artin induction theorem and some knowledge of Grothendieck rings. See also
Hattori [@bib:Hattori1965].
#idx("Non-singularity of the Cartan matrix")
#idx("Artin theorem of induced characters")
#idx("Grothendieck rings")

#heading(level: 3, numbering: none, outlined: false)[Exercise]

#exercise[
  Suppose that the center of $G^*$ maps onto the center of $overline(G)$. Let
  $epsilon$ be a central idempotent in $overline(G)$. Show that there exists a
  central idempotent $e in R^* G$ such that $overline(e)=epsilon$. Further, if
  $f in R^* G$ is any idempotent such that $overline(f)=epsilon$, prove that
  $f=e$.
]<exc:orthogonal-central-idempotent-lifting>
#hint[@exc:orthogonal-central-idempotent-lifting][
  In @case:idempotent-lifting-limit of the proof of Lemma
  @lem:complete-order-idempotent-lifting, show that if $epsilon$ is a central
  idempotent, the element $a in G^*$ such that $overline(a)=epsilon$ may be
  chosen from the center of $G^*$. Use this fact to conclude that the idempotent
  $e$ constructed in Lemma @lem:complete-order-idempotent-lifting is central.
  Then show that $f(1-e)$ and $e(1-f)$ are equal to their own squares, lie in
  $P^* G^*$, and hence are $0$.
]<hint:orthogonal-central-idempotent-lifting>
