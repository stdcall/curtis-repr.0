#import "main-defs.typ": *
#import "statements.typ": *

== Projective Modules: Global Theory
<sec:projective-modules-global-theory>
#idx(
  "Global theory of projective modules",
  target: [@sec:projective-modules-global-theory],
)
#idx(
  "Projective module",
  "global theory",
  target: [@sec:projective-modules-global-theory],
)

The following notations will be used throughout this section:
$H="finite group"$, $K="algebraic number field"$, $R="alg. int."{K}$,
$P="prime ideal in" R$, $R_P=P$-adic integers in $K$, $overline(K)=R\/P$. An
$R H$-module shall mean a left $R H$-module which, as $R$-module, is finitely
generated and torsion-free. (An $R_P H$-module is defined analogously, replacing
$R$ by $R_P$.) With each $R H$-module $M$ is associated the
$overline(K)H$-module $overline(M)=M\/P M$. If $M$ is projective, then $M$ is a
direct summand of a free $R H$-module, and consequently $overline(M)$ is a
direct summand of a free $overline(K)H$-module, which shows that $overline(M)$
is also projective. The following result shows that projectivity can be
characterized locally:

#theorem[
  (Reiner [@bib:Reiner1956], Nakayama [@bib:Nakayama1956–@bib:Nakayama1957b]).
  An $R H$-module $M$ is projective if and only if, for each $P$ dividing
  $[H:1]$, the associated module $overline(M)=M\/P M$ is
  $overline(K)H$-projective.
]<th:global-group-lattice-projectivity-reduction>
#proof[
  In view of the preceding remarks, it suffices to show that if for each $P$
  dividing $[H:1]$ the module $M\/P M$ is projective, then so is $M$. Now we
  note that $M$ is projective if and only if the $1$-cohomology group $C(N,M)=0$
  for each $R H$-module $N$, since this requirement is equivalent to the
  condition that every exact sequence
  $ 0->N->L->M->0 $
  #source(563)of $R H$-modules should split. Using Theorem
  @th:order-cohomology-primary-localization, we have
  $ C(N,M)≅sum_(P divides [H:1])⊕C(R_P N,R_P M). $
  Thus our result will be established once we show that if $M\/P M$ is
  projective, so is $R_P M$. But this is precisely what we showed in Theorem
  @th:local-order-projectivity-reduction, since $R_P\/P R_P≅overline(K)$, and so
  the theorem is proved.
]

We shall now prove the fundamental result that if $M$ is a projective
$R H$-module, then $K M$ is $K H$-free. An easy consequence of this fact is the
result that for each prime ideal $P$ of $R$, the module $M\/P M$ is free as
$(R\/P)H$-module.

As preliminary to the proof, we recall some concepts from
§@sec:induced-representations-and-modules. Let $L$ be an $R H$-module; an
element $l∈L$ was called _$H$-invariant_ if $h l=l$ for all $h∈H$. The set $L'$
of $H$-invariant elements of $L$ is an $R H$-submodule of $L$, and it is easily
verified that $L'$ is a pure $R$-submodule of $L$. Furthermore,
$ (L⊕M)'=L'⊕M', $
if $L$ and $M$ are arbitrary $R H$-modules.

A straightforward calculation shows that
$ (R H)'=R dot sum_(h∈H)h, $
so that
$ (R H:R)=[H:1]((R H)':R). $
Consequently
$ (L:R)=[H:1](L':R) $
for each free $R H$-module $L$. A corresponding formula holds when $R$ is
replaced by $R_P$.

Now let $L$ be an arbitrary $R H$-module, where $H=H_1×H_2$, and set
$ L_1={l∈L:h_1 l=l "for all" h_1∈H_1}. $
Then $L'$ is precisely the set of $H_2$-invariant elements of $L_1$. In the
special case where $L=R H$, we see easily that
$ L_1=R H_2 dot sum_(h∈H_1)h. $
Hence, more generally, whenever $L$ is $R H$-free, the module $L_1$ is
$R H_2$-free.

Returning to the general situation, suppose next that $L$ is a projective
$R H$-module, where $H=H_1×H_2$. Then $L$ is a direct summand of some free
$R H$-module $F$; let $F=L⊕M$ for some $R H$-module $M$. If $F_1$ denotes the
set of $H_1$-invariant elements of $F$, and #source(564)$M_1$ that of $M$, then
$F_1=L_1⊕M_1$. The argument in the preceding paragraph shows that $F_1$ is
$R H_2$-free, whence $L_1$ is $R H_2$-projective. We shall need this fact
presently.

One further preliminary is necessary.

#lemma[
  #case-list(
    numbering: "i)",
    [#case[Let $H_1$ be a $p$-group, let $P$ be a prime ideal of $R$ containing
      $p$, and set $overline(K)=R\/P$. If $M_1$ is a projective $R H_1$-module,
      then $overline(M)_1$ is
      $overline(K)H_1$-free.]<case:projective-p-group-reduction-free>],
    [#case[Let $M$ be $R H$-projective, where $H$ is an arbitrary group. Then
      $[H:1]$ divides $(M:R)$.]<case:projective-lattice-rank-divisibility>],
  )
]<lem:projective-group-lattice-rank-divisibility>
#proof[
  i) From Theorem @th:global-group-lattice-projectivity-reduction it follows
  that $overline(M)_1$ is $overline(K)H_1$-projective. But $H_1$ is a $p$-group,
  and $overline(K)$ has characteristic $p$, so by Exercise
  @exc:p-group-algebra-principal-indecomposable it follows that $overline(K)H_1$
  is indecomposable as left $overline(K)H_1$-module. Thus every projective
  $overline(K)H_1$-module is $overline(K)H_1$-free, proving (i). We deduce
  further that $[H_1:1] divides (M_1:R)$, since
  $(M_1:R)=(overline(M)_1:overline(K))$.

  ii) Now let $H$ be arbitrary, and let $M$ be a projective $R H$-module. In
  order to prove that $[H:1] divides (M:R)$, it suffices to show that for each
  $p$-Sylow subgroup $H_1$ of $H$, we have $[H_1:1] divides (M:R)$. Now $M$ is
  $R H$-projective, and $R H$ is free as $R H_1$-module, so that $M$ is also
  $R H_1$-projective. Therefore $[H_1:1] divides (M:R)$ by the last remark in
  part (i) of the proof. The lemma is therefore established.
]

We may now prove the following major result.

#theorem[
  (Swan [@bib:Swan1959a], [@bib:Swan1959b], [@bib:Swan1960b]). If $M$ is
  $R H$-projective, then $K M$ is $K H$-free.
]<th:swan-projective-group-lattice-rational-freeness>
#idx(
  "Swan theorem",
  target: [@th:swan-projective-group-lattice-rational-freeness],
)
#proof[
  #case-list(
    numbering: "Step 1.",
    [#case[
      Suppose the result established for cyclic groups, and let $H$ be an
      arbitrary group, $M$ a projective $R H$-module. If $mu$ is the character
      afforded by the $K H$-module $K M$ then by (ii) of
      @lem:projective-group-lattice-rank-divisibility we have
      $ mu(1)=(M:R)=r[H:1] $
      for some integer $r$. Next, let $h∈H$, $h≠1$, and let $H_1$ be the cyclic
      subgroup $[h]$ of $H$. Since $M$ is $R H$-projective, it is also
      $R H_1$-projective, and therefore $K M$ is $K H_1$-free (because we are
      assuming the theorem known for cyclic groups). Thus $mu$ vanishes on all
      of $H_1$ except the identity element, and so $mu(h)=0$.

      We may therefore conclude that $mu=r tau$, where $tau$ is the character
      afforded by the left regular module $K H$. Consequently $K M$ is
      isomorphic to the direct sum of $r$ copies of the left regular module, and
      so $K M$ is $K H$-free. Thus, if the theorem is valid for cyclic groups,
      it is valid in general.
    ]<case:swan-rational-freeness-cyclic-reduction>],
    [#case[
      We show next that if $M$ is $R H$-projective, and $N$ is any $R H$-module,
      then the $R H$-module $N⊗_R M$ is also $R H$-projective. #source(565)Since
      projective modules can be characterized as direct summands of free
      modules, it is enough to prove that $N⊗_R R H$ is projective. Let
      $overline(K)=R\/P$, where $P$ is a prime ideal of $R$. Then by
      @th:global-group-lattice-projectivity-reduction we need only show that
      $overline(N)⊗_(overline(K))overline(K)H$ is $overline(K)H$-projective.

      Now let ${x_1,…,x_k}$ be a $overline(K)$-basis for $overline(N)$. For
      $x∈overline(N)$, $h∈H$, we may write
      $ x⊗h=h dot (h^(-1)x⊗1)=h dot {(alpha_1 x_1+…+alpha_k x_k)⊗1} $
      for some $alpha$'s in $overline(K)$. Therefore
      $
        overline(N)⊗_(overline(K))overline(K)H
        =overline(K)H dot (x_1⊗1)⊕…⊕overline(K)H dot (x_k⊗1),
      $
      so in fact $overline(N)⊗_(overline(K))overline(K)H$ is a free
      $overline(K)H$-module. This completes
      @case:swan-rational-freeness-tensor-projectivity.
    ]<case:swan-rational-freeness-tensor-projectivity>],
    [#case[
      Now let $M$ be an $R H$-projective module, where $H$ is a cyclic group. By
      @lem:projective-group-lattice-rank-divisibility, part (ii), there exists a
      free $R H$-module $F$ of the same $R$-rank as $M$. To complete the proof
      of the theorem, we need only show that $K M≅K F$. In order to prove this,
      let us take an arbitrary irreducible $K H$-module $T$, and suppose that
      $T$ occurs with multiplicity $m$ in a decomposition of $K M$ into a direct
      sum of irreducible modules. For fixed $T$, we shall show that $m$ depends
      only upon the $R$-rank of the projective module $M$. It will then follow
      at once that $K M≅K F$, as desired.

      We observe that $Hom_(K H)lr((T,K M))$ is a direct sum of $m$ copies of
      $Hom_(K H)lr((T,T))$. Therefore
      $ m dot dim_K Hom_(K H)lr((T,T))=dim_K Hom_(K H)lr((T,K M)), $
      and it suffices to show that for fixed $T$, the right-hand expression
      depends only on $(M:R)$.

      Let $T^*$ denote the contragredient of $T$ (see
      @def:contragredient-module). By Theorem
      @th:intertwining-number-invariants,
      $ dim_K Hom_(K H)lr((T,K M))=dim_K (T^*⊗_K K M)', $
      where the superscript $'$ indicates the set of $H$-invariant elements of
      the module considered. Choose an $R H$-module $N$ such that $T^*=K N$.
      Then
      $ T^*⊗_K K M=K N⊗_K K M≅K(N⊗_R M). $
      If we set $L=N⊗_R M$, then by the preceding step $L$ is $R H$-projective.
      Furthermore,
      $ (L:R)=(N:R)(M:R)=(T:K)(M:R), $
      so we need only show that $dim_K (K L)'$ depends only upon $(L:R)$. Next
      we claim that
      $ ((K L)':K)=(L':R). $
      #source(566)For $L'$ is a pure $R$-submodule of $L$, and so $K L'$ can be
      considered as a subspace of $(K L)'$. On the other hand, let $x∈(K L)'$.
      Choose $a∈R$, $a≠0$, such that $a x∈L$. Since $x$ is $H$-invariant, so is
      $a x$, and therefore $a x∈L'$. This shows that $x∈K L'$, and thus
      $(K L)'=K L'$. But then
      $ ((K L)':K)=(K L':K)=(L':R), $
      as claimed.

      We have thus shown that
      $ dim_K Hom_(K H)lr((T,K M))=((K L)':K)=(L':R), $
      and we must prove that $(L':R)$ depends only upon $(L:R)$. For this it
      suffices to establish the following proposition:

      If $L$ is a projective $R H$-module, where $H$ is cyclic, then
      $(L:R)=[H:1](L':R)$.
    ]<case:swan-rational-freeness-invariant-rank>],
    [#case[
      We shall prove the above proposition by induction on $[H:1]$. Suppose
      first that $H$ is a cyclic $p$-group, and let $P$ be a prime ideal of $R$
      containing $p$, and set $overline(K)=R\/P$. If $L_P$ denotes the
      $R_P H$-module $R_P L$, then it is easily seen that $(L_P)'=(L')_P$. Since
      the passage from $R$ to $R_P$ does not affect ranks, it suffices to prove
      the above proposition for projective $R_P H$-modules. But $overline(L)$ is
      $overline(K)H$-free by @lem:projective-group-lattice-rank-divisibility,
      part (i), so by @th:swan-projective-reduction-isomorphism we may conclude
      that $L_P$ is $R_P H$-free. For free modules, we already have established
      the proposition, by means of the discussion preceding
      @lem:projective-group-lattice-rank-divisibility. Thus the proposition is
      valid when $H$ is a cyclic $p$-group.

      Suppose now that $H$ is a cyclic group which is not a $p$-group, and write
      $H=H_1×H_2$, where $H_1$ and $H_2$ are proper subgroups of $H$. As in the
      discussion preceding @lem:projective-group-lattice-rank-divisibility, let
      $L_1$ be the set of $H_1$-invariant elements of the projective
      $R H$-module $L$. Then by the induction hypothesis
      $ (L:R)=[H_1:1](L_1:R). $
      On the other hand, $L_1$ is $R H_2$-projective, and $L'$ is the set of
      $H_2$-invariant elements of $L_1$; thus, again using the induction
      hypothesis,
      $ (L_1:R)=[H_2:1](L':R). $
      Together these yield
      $ (L:R)=[H:1](L':R), $
      thereby proving both the proposition and Theorem
      @th:swan-projective-group-lattice-rational-freeness.
    ]<case:swan-rational-freeness-cyclic-induction>],
  )
]

#corollary(numbered: false)[
  Let $M$ be a projective $R H$-module, where $H$ is an arbitrary group, and let
  $P$ be any prime ideal in $R$. Then $R_P M$ is a free $R_P H$-module, and
  $M\/P M$ is a free $(R\/P)H$-module.
]<cor:global-projective-lattice-local-freeness>
#proof[
  We know that $R_P M$ is $R_P H$-projective, and that #source(
    567,
  )$K dot R_P M(=K M)$ is $K H$-free. By
  @th:swan-projective-rational-isomorphism we conclude that $R_P M$ is free.
  Then use @cor:complete-order-projective-freeness-reduction to conclude that
  $M\/P M$ is also free.
]

We recall some results on $R$-modules, all of which are assumed finitely
generated. For an $R$-module $M$, we define
$ op("ann") M={alpha∈R:alpha M=0}. $
If $M⊃N$ are $R$-modules, we then have
$ op("ann") (M\/N)={alpha∈R:alpha M⊂N}. $

#lemma[
  Let $M⊃N$ be $R$-modules and $I$ any ideal of $R$. The following statements
  are equivalent:
  #case-list(
    numbering: "(i)",
    [#case[The map $N\/I N->M\/I M$ induced by the embedding of $N$ in $M$ is an
        isomorphism of $N\/I N$ onto $M\/I M$.]
      <case:annihilator-reduction-isomorphism>],
    [#case[$I(M\/N)=M\/N$.]<case:annihilator-ideal-divisibility>],
    [#case[$I+op("ann") (M\/N)=R$.]<case:annihilator-comaximality>],
  )
]<lem:annihilator-reduction-isomorphism>
#proof[
  From (i) we deduce that every residue class in $M\/I M$ contains an element of
  $N$; that is, $M=N+I M$. This at once implies (ii). Next suppose (ii) holds,
  and exclude the trivial cases $I=0$ and $I=R$. Then $M\/N$ is a torsion
  module, and so $M\/N$ is a finite-direct sum of modules of the form $R\/J_t$,
  $J_t$ a non-zero ideal in $R$. From (ii) we deduce that $I+J_t=R$ for each
  $t$, and, since $op("ann") (M\/N)=inter.big_t J_t$, we conclude that (iii) is
  valid. Suppose finally that (iii) holds. Then we have $M=I M+N$, since
  $ M/N=(I+op("ann") (M\/N)) dot M/N=I dot M/N=(I M+N)/N. $
  Further, $I M∩N=I N$, since the quotient $(I M∩N)\/I N$ is annihilated by both
  $I$ and $op("ann") (M\/N)$, hence by $R$. Together these imply (i).
]

#theorem[
  (Swan). Let $M$ be a projective $R H$-module, and let $I$ be a given non-zero
  ideal in $R$. Then there exists a free $R H$-module $F$ contained in $M$, of
  the same $R$-rank as $M$, such that
  $ I+op("ann") (M\/F)=R. $
]<th:swan-free-sublattice-prescribed-primes>
#proof[
  We first dispose of the case in which $I=R$ by showing that any projective
  $R H$-module $M$ contains a free $R H$-module. Since $K M$ is $K H$-free
  [Theorem @th:swan-projective-group-lattice-rational-freeness], there exists a
  $K H$-isomorphism $theta:K X->K M$, where $X$ is a free $R H$-module of the
  same $R$-rank as $M$. Then $theta(X)$ is a finitely generated free
  $R H$-module contained in $K M$, and there exists a non-zero $alpha∈R$ such
  that $alpha dot theta(X)⊂M$. Clearly, $alpha dot theta(X)$ is a free
  $R H$-module.

  #source(568)We turn next to the case where $I≠R$, and let $P$ be a prime ideal
  dividing $I$. Since $K M$ is $K H$-free, it follows at once that $R_P M$ is
  $R_P H$-free by @th:swan-projective-rational-isomorphism. This shows that
  $M\/P M$ is $(R\/P)H$-free for each $P$ dividing $I$ (in fact, for each prime
  ideal $P$ in $R$).

  Let us write
  $ I=product_(i=1)^k P_i^(n_i), quad {P_i} "distinct prime ideals." $
  Then for each $i$, $1≤i≤k$, there exist elements $m_(1 i),…,m_(q i)∈M$ such
  that
  $ M\/P_i M=sum_(j=1)^q ⊕(R\/P_i)H dot overline(m)_(j i), $
  and clearly $q[H:1]=R$-rank of $M=(K M:K)$, so that $q$ is independent of $i$.
  Choose elements $alpha_1,…,alpha_k∈R$ such that
  $ alpha_i≡delta_(i j) quad (mod P_j), quad 1≤i,j≤k. $
  Set
  $ x_j=alpha_1 m_(j 1)+…+alpha_k m_(j k), quad 1≤j≤q, $
  $ F=R H dot x_1+…+R H dot x_q. $
  Then surely $F$ is an $R H$-submodule of $M$, which must be $R H$-free since
  any non-trivial relation
  $ sum_(i,j) alpha_(i j)h_j x_i=0, quad {alpha_(i j)}∈R, {h_j}∈H, $
  would imply that $(K F:K)<q[H:1]$, contradicting the fact that $F\/P F$ has
  dimension $q[H:1]$ for any $P$ dividing $I$.

  By construction, we have
  $ F\/P F≅M\/P M quad "for" P "dividing" I. $
  From Lemma @lem:annihilator-reduction-isomorphism, we conclude that
  $ P+op("ann") (M\/F)=R $
  for each $P$ dividing $I$, whence also
  $ I+op("ann") (M\/F)=R. $
  This proves the theorem.
]

#corollary[
  Let $M$ be a projective $R H$-module and $I$ a given non-zero ideal in $R$.
  Then there exists a free $R H$-module $F'$ containing $M$ such that
  $ I+op("ann") (F'\/M)=R. $
]<cor:swan-free-overlattice-prescribed-primes>
#proof[
  #source(569)When $I=R$, we first choose a free module $F$ contained in $M$
  having the same $R$-rank as $M$, which is possible by the beginning remarks in
  the preceding proof. Since $M$ is finitely generated, there exists an $a∈R$
  such that $a M⊂F$, and then $M⊂a^(-1)F$, giving the desired result.

  Suppose now that $I≠R$, and choose a free $F$ contained in $M$ as in the
  preceding theorem, so that
  $ I+op("ann") (M\/F)=R. $
  Then there exist $alpha∈I$ and $beta∈op("ann") (M\/F)$ such that
  $alpha+beta=1$, $beta≠0$. Then $beta M⊂F$, so $M⊂beta^(-1)F=F'$, say. We have
  $beta∈op("ann") (F'\/M)$, and thus
  $ I+op("ann") (F'\/M)=R. $
  This completes the proof.
]

#lemma[
  Let $M$ be a left ideal in $R H$ such that
  $ [H:1]R+op("ann") (R H\/M)=R. $
  Then $M$ is $R H$-projective.
]<lem:comaximal-group-order-projective-ideal>
#proof[
  The hypothesis implies, using Lemma @lem:annihilator-reduction-isomorphism,
  that $M\/P M≅(R\/P)H$ for each prime ideal $P$ dividing $[H:1]$. Now use
  Theorem @th:global-group-lattice-projectivity-reduction to complete the proof.
]

#lemma[
  Let $M$ be a projective $R H$-module, and let $I$ be a non-zero ideal in $R$.
  Then there exists a finite set of left ideals ${M_i}$ of $R H$, which are
  projective $R H$-modules satisfying
  $ I+op("ann") (R H\/M_i)=R quad "for each" i, $
  such that
  $ M≅sum_i ⊕M_i. $
]<lem:projective-lattice-sum-comaximal-ideals>
#proof[
  By @cor:swan-free-overlattice-prescribed-primes there exists a free
  $R H$-module $F'$ containing $M$ such that
  $ [H:1]I+op("ann") (F'\/M)=R. $
  Let $F'$ be a direct sum of $k$ copies of $R H$, and let $theta:F'->R H$ be
  the projection of $F'$ onto the first summand. This map carries $M$ onto a
  left ideal $M_1$ of $R H$. If $alpha F'⊂M$, then $alpha dot R H⊂M_1$, so that
  $ op("ann") (F'\/M)⊂op("ann") (R H\/M_1). $
  Consequently
  $ [H:1]I+op("ann") (R H\/M_1)=R, $
  #source(570)so that
  $ [H:1]R+op("ann") (R H\/M_1)=R, quad I+op("ann") (R H\/M_1)=R. $
  The first of these equations implies that $M_1$ is projective, by virtue of
  Lemma @lem:comaximal-group-order-projective-ideal.

  But now we may write an exact sequence
  $ 0->N->M->M_1->0 $
  where $N={x∈M:theta x=0}$. Since $M_1$ is projective the sequence splits, and
  so $M≅M_1∔N$, and also $N$ is projective [by Theorem
  @th:projective-direct-sum-summands]. Now repeat the argument on $N$, and
  observe that this procedure terminates because the $R$-rank of $N$ is less
  than that of $M$. This completes the proof.
]

We may now prove Swan's main result.

#theorem[
  (Swan [@bib:Swan1959a], [@bib:Swan1959b], [@bib:Swan1960b]). Let $M$ be a
  non-zero projective $R H$-module, and let $I$ be a non-zero ideal in $R$. Then
  there exists a free $R H$-module $F$ and a projective left ideal $M_0$ of
  $R H$ such that
  $ M≅F∔M_0, quad I+op("ann") (R H\/M_0)=R. $
]<th:swan-projective-lattice-free-plus-ideal>
#idx("Swan theorem", target: [@th:swan-projective-lattice-free-plus-ideal])
#proof[
  In view of the result in Lemma @lem:projective-lattice-sum-comaximal-ideals,
  it suffices to show that, if $M_1$ and $M_2$ are non-zero projective left
  ideals in $R H$ such that
  $ I+op("ann") (R H\/M_i)=R, quad i=1,2, $
  then there exists a projective left ideal $M_3$ in $R H$ such that
  $ I+op("ann") (R H\/M_3)=R, quad M_1∔M_2≅R H∔M_3. $
  Let us set $J=op("ann") (R H\/M_1)$. By Lemma
  @lem:projective-lattice-sum-comaximal-ideals, there exists a projective left
  ideal $M'_2$ in $R H$ such that
  $ M_2≅M'_2, quad I J+op("ann") (R H\/M'_2)=R. $
  Clearly $M_1∔M_2≅M_1∔M'_2$, and we can choose
  $ alpha∈op("ann") (R H\/M_1), quad beta∈op("ann") (R H\/M'_2) $
  such that $alpha+beta=1$.

  Now let ${e_1,e_2}$ be an $R H$-basis for the free module
  $ F=R H dot e_1+R H dot e_2. $
  Then $N=M_1 e_1+M'_2 e_2≅M_1∔M'_2$, and $op("ann") (F\/N)+I=R$. Set
  $ e'_1=alpha e_1+beta e_2, quad e'_2=e_1-e_2. $
  Then ${e'_1,e'_2}$ is also an $R H$-basis for $F$, since we can solve for
  $e_1,e_2$ #source(571)in terms of $e'_1,e'_2$ by using the relation
  $alpha+beta=1$. Since $alpha∈M_1$ (because $alpha dot R H⊂M_1$) and
  $beta∈M'_2$, we have $e'_1∈N$. Hence
  $ N=R H dot e'_1+M_3 dot e'_2 $
  where
  $ M_3={x∈R H:x e'_2∈N}. $
  Clearly $M_3$ is a projective left ideal in $R H$ for which
  $M_1∔M'_2≅N≅R H∔M_3$. Further, $op("ann") (R H\/M_3)=op("ann") (F\/N)$, so
  $I+op("ann") (R H\/M_3)=R$. This completes the proof.
]

_Remarks._
#enum(
  numbering: "(1)",
  [The reader should compare these results with those obtained in
    §@sec:modules-over-dedekind-domains on modules over Dedekind rings. Setting
    $H={1}$ in the above theorems yields many of the results of
    §@sec:modules-over-dedekind-domains.],
  [Swan's theorem @th:swan-projective-lattice-free-plus-ideal shows that a
    non-zero projective $R H$-module is not too far removed from a free
    $R H$-module, and in fact is of the form $F∔M_0$, where $F$ is free and
    $M_0$ is a projective left ideal in $R H$. Concerning such an ideal $M_0$,
    we know that for each prime ideal $P$ in $R$, the module $M_0\/P M_0$ is
    free as $(R\/P)H$-module. Furthermore, we know that $K M_0=K H$. By the
    Jordan-Zassenhaus theorem (§@sec:the-jordan-zassenhaus-theorem), there are
    only a finite number of non-isomorphic $R H$-modules $M_0$ such that
    $K M_0=K H$, and thus there exist a finite number of projective left ideals
    $M_i$ of $R H$ such that every non-zero projective $R H$-module is of the
    form $F∔M_i$ for some free module $F$ and some $i$. (In the terminology of
    Rim [@bib:Rim1959], [@bib:Rim1961], the projective class group#idx(
      "Projective class group",
    ) of $R H$-modules is finite.)],
  [Swan [@bib:Swan1962] has shown that for $H$ the generalized quaternion group
    of order $32$, there exists a projective left ideal $M$ in $Z H$ such that
    $M$ is not free, and for which
    $ M∔Z H≅Z H∔Z H. $],
  [The problem of classifying projective modules over a $Z$-order can often be
    reduced to a corresponding problem for commutative rings. In this
    connection, see Eichler [@bib:Eichler1938a], [@bib:Eichler1938b], Swan
    [@bib:Swan1962], Takahashi [@bib:Takahashi1959].],
)

To conclude this section, we list the following interesting result:

#claim[
  The group ring $R H$ contains no idempotents except $1$.
]<prop:integer-group-ring-no-nontrivial-idempotents>
#proof[
  This is an immediate corollary of Theorem
  @th:swan-projective-group-lattice-rational-freeness. The following independent
  proof, due to Takahashi [@bib:TakahashiUndatedB], is of interest:

  Let $Z_1,…,Z_s$ be a full set of inequivalent irreducible complex
  representations of $H$, and let $zeta^((i))$ denote the character of $Z_i$.
  Let #source(572)$a∈R H$ be idempotent, and set $b=1-a$. Then $b$ is also
  idempotent, and $a+b=1$. From the equations
  $ Z_i lr((a))=Z_i lr((a^2))={Z_i lr((a))}^2, quad 1≤i≤s, $
  we may conclude that all eigenvalues of each $Z_i lr((a))$ are $0$'s and
  $1$'s, and thus each $zeta^((i))(a)$ is a non-negative rational integer. The
  same holds for each $zeta^((i))(b)$.

  We may write
  $
    a=sum_(h∈H)alpha_h h, quad b=sum_(h∈H)beta_h h,
    quad alpha_h,beta_h∈R.
  $
  Define
  $
    S=[H:1]^(-1)sum_(i=1)^s zeta^((i))(a)zeta^((i))(1)
    =[H:1]^(-1)sum_(i,h)alpha_h zeta^((i))(h)zeta^((i))(1).
  $
  By @eq:second-character-orthogonality we have
  $
    [H:1]^(-1)sum_i zeta^((i))(h)zeta^((i))(1)
    =cases(0 quad h≠1, 1 quad h=1.).
  $
  Consequently we find that $S=alpha_1$, and if we write $z_i=zeta^((i))(1)$,
  the above becomes
  $ alpha_1=[H:1]^(-1)sum_i zeta^((i))(a)z_i. $
  <eq:group-ring-idempotent-identity-coefficient>
  But $0≤zeta^((i))(a)≤z_i$ for each $i$, since $zeta^((i))(a)$ is a sum of at
  most $z_i$ $1$'s. Hence [by @eq:character-degrees-square-sum] we have
  $0≤alpha_1≤1$. Similarly, $0≤beta_1≤1$. However, the above shows that both
  $alpha_1$ and $beta_1$ are rational numbers; since both lie in $R$, it follows
  that each is $0$ or $1$. On the other hand, from $1=a+b$, we conclude that
  $1=alpha_1+beta_1$, and thus one of $alpha_1,beta_1$ is $1$, the other $0$;
  suppose $alpha_1=1$. Then from @eq:group-ring-idempotent-identity-coefficient
  we conclude that $zeta^((i))(a)=z_i$ for each $i$. By Exercise
  @exc:character-degree-identity-matrix, it follows that $Z_i lr((a))$ must be
  the identity map for each $i$. But this means that $a→1$ in every irreducible
  representation of $H$, and so $a→1$ in the left regular representation of
  $K H$. Since $K H$ is faithful as left $K H$-module, we conclude that $a=1$,
  and the proof is complete.
]
