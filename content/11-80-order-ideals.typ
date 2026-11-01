#import "main-defs.typ": *
#import "statements.typ": *

== Order Ideals <sec:order-ideals>
#idx("Order ideal", target: [@sec:order-ideals])

Let $R$ be a Dedekind domain with quotient field $K$. The term “$R$-module”
shall mean, throughout this section, a finitely generated left $R$-module. We
devote this section to a discussion of order ideals of $R$-modules, and assume
that the reader is familiar with the results in
§@sec:modules-over-dedekind-domains.

#source(578)We called an element $m$ of an $R$-module $M$ #idx(
  "Torsion-free element of $R$-module",
  "definition of",
)_torsion-free_ if $m≠0$ and if $alpha m=0$, $alpha∈R$, implies that $alpha=0$.
A #idx("Torsion module")_torsion module_ is one which contains no torsion-free
elements. We saw that every $R$-module $M$ is expressible as a direct sum of
fractional ideals in $K$ and torsion modules of the form $R\/I$ where $I$ is a
non-zero integral ideal [see Corollary
@cor:dedekind-finitely-generated-structure].

If $M$ is not a torsion module, that is, if $M$ contains torsion-free elements,
we define the _order ideal_ of $M$ as $op("ord")(M)=0$. On the other hand, if
$M$ is a torsion module we may write
$ M≅R/A_1∔…∔R/A_k $<eq:order-ideal-cyclic-decomposition>
where the ${A_i}$ are (non-zero) integral ideals in $R$. These ideals are not in
general uniquely determined by $M$, and in fact we know that
$ R/(A B)≅R/A∔R/B $
whenever $A+B=R$. We have shown in §@sec:modules-over-dedekind-domains that
these ideals ${A_i}$ are uniquely determined if we impose the added condition
that for each $i$, $A_i divides A_(i+1)$. From this remark, or alternately from
@case:dedekind-invariant-factor-uniqueness of the proof of Theorem
@th:dedekind-invariant-factors, it follows that the product $A_1⋯A_k$ is
uniquely determined by $M$. We now define the _order ideal_ of $M$ to be
$ op("ord") M=A_1⋯A_k. $<eq:order-ideal-product>
#idx("Order ideal", "of $M$, definition of", target: [@eq:order-ideal-product])

Let $B$ be an ideal in $R$ which is relatively prime to each $A_i$. From
$B+A_i=R$ we deduce easily that
$ B dot (R\/A_i)=R dot (R\/A_i)=R\/A_i $
for each $i$, and thus $B M=M$ where $M$ is given by
@eq:order-ideal-cyclic-decomposition. This shows at once that a prime ideal $P$
is a divisor of $op("ord") M$ if and only if $P M≠M$. (The same result of course
holds when $op("ord") M=0$.)

Let us obtain another characterization of the order ideal of a torsion module
$M$, where $M$ is given by @eq:order-ideal-cyclic-decomposition. The
$R$-submodules of $R\/A_i$ are of the form $B\/A_i$ where $B$ is an ideal such
that $A_i⊂B⊂R$. Since $R$ is a Dedekind domain, there are only finitely many
such $B$'s. Therefore $R\/A_i$ satisfies both chain conditions, and so
@eq:order-ideal-cyclic-decomposition implies that the $R$-module $M$ satisfies
both chain conditions. Consequently, $M$ possesses a composition series
$ M=M_1⊃M_2⊃…⊃M_n⊃M_(n+1)=(0), $
#source(579)with composition factors ${M_i\/M_(i+1):1≤i≤n}$ which are uniquely
determined up to $R$-isomorphism and order of occurrence. Let
$B_i="annihilator of" M_i\/M_(i+1)$; that is,
$ B_i={alpha∈R:alpha M_i⊂M_(i+1)}. $
Then we claim that
$ B_1 B_2⋯B_n=op("ord") M. $<eq:order-ideal-composition-factor-product>
We may prove this by exhibiting one specific composition series for $M$ such
that @eq:order-ideal-composition-factor-product holds. Such a series is given by
$
  M & ⊃P_1\/A_1∔R\/A_2∔…∔R\/A_k
      ⊃P_1 P_2\/A_1∔R\/A_2∔…∔R\/A_k⊃ \
    & …⊃P_1 P_2⋯P_l\/A_1∔R\/A_2∔…∔R\/A_k \
    & =R\/A_2∔…∔R\/A_k⊃Q_1\/A_2∔R\/A_3∔…∔R\/A_k⊃…⊃(0),
$
where $A_1=P_1 P_2⋯P_l$, ${P_i}$ prime ideals, $A_2=Q_1⋯Q_s$, ${Q_i}$ prime
ideals, and so on. The annihilators of the composition factors are successively
$P_1,P_2,…,P_l,Q_1,…$, and their product is $A_1 A_2⋯A_k$.

Now let $M⊃N$ be $R$-modules, and define the _order ideal_ $op("ord")(M:N)$ by
$ op("ord")(M:N)=op("ord")(M\/N). $
Then, from the characterization of order ideals in terms of composition series,
we see that
$ op("ord")(M:N)op("ord")N=op("ord")M. $
<eq:order-ideal-short-exact-multiplicativity>

Another obvious result is the following: Let $M$ be a torsion-free $R$-module
and $B$ a non-zero ideal in $R$. Then $op("ord")(M:B M)=B^t$, where $t$ is the
$R$-rank of $M$. To prove this, note that we may write
$ M=A_1∔…∔A_t, quad A_i="ideal in" R, A_i≠(0). $
Then $B M=B A_1∔…∔B A_t$, and
$ M\/B M≅A_1\/B A_1∔…∔A_t\/B A_t. $
However, we may construct a composition series for $M\/B M$ by the method used
above, which shows that $op("ord")(M\/B M)=B^t$.

Suppose now that $M,N$ are torsion-free $R$-modules, and embed them in the
$K$-spaces $K M,K N$, as in §@sec:modules-over-orders. Then any
$T∈Hom_R lr((M,N))$ can be extended to a map (also denoted by $T$) in
$Hom_K lr((K M,K N))$, given by
$ T(alpha m)=alpha T(m), quad alpha∈K,m∈M. $
#source(580)The extended map is uniquely determined by the original $T$ [see the
discussion preceding Lemma @lem:ideal-isomorphism-class]. Similarly, if $R_S$
denotes the ring of all elements of $K$ which are integral at all primes in the
finite collection $S$ of prime ideals, the above procedure extends $T$ to a map
$T∈Hom_(R_S)lr((R_S M,R_S N))$. We may therefore write
$ M⊂R_S M⊂K M, quad N⊂R_S N⊂K N, $
$
  Hom_R lr((M,N)) & ⊂R_S dot Hom_R lr((M,N))
                    =Hom_(R_S)lr((R_S M,R_S N)) \
                  & ⊂K dot Hom_R lr((M,N))=Hom_K lr((K M,K N)).
$

We now introduce an ideal which plays the role of the determinant of a linear
transformation. For $M,N$ a pair of torsion-free $R$-modules, and for
$T∈Hom_R lr((M,N))$, define the #idx("Determinant ideal")_determinant ideal of
$T$_ by
$ delta(T)=op("ord")(N:T M). $
Then certainly we have $delta(T)N⊂T M$, from the definition of order ideal.
Viewing $T$ as element of $Hom_K lr((K M,K N))$, define its determinant ideal as
$ delta_K lr((T))=op("ord")(K N:T(K M)). $
If $M,N$ have the same rank, we can represent $T$ by a $K$-matrix, and in that
case
$ delta_K lr((T))=K dot det T. $<eq:determinant-ideal-over-field>

Furthermore, in the general case we may view $T$ as element of
$Hom_(R_S)lr((R_S M,R_S N))$, with determinant ideal defined by
$ delta_(R_S)lr((T))=op("ord")(R_S N:T(R_S M)). $
We easily see that
$
  delta_K lr((T))=K dot delta(T), quad
  delta_(R_S)lr((T))=R_S dot delta(T).
$
<eq:determinant-ideal-localization>
We omit the proofs.

Suppose now that $M,N$ have the same $R$-rank. From
@eq:determinant-ideal-over-field and @eq:determinant-ideal-localization, we see
that $T$ is a one-to-one mapping of $M$ into $N$ if and only if $delta(T)≠(0)$.
Furthermore, $T M=N$ if and only if $delta(T)=R$. Thus, if $M,N$ have the same
$R$-rank, it follows that $T$ is an isomorphism of $M$ onto $N$ if and only if
$delta(T)=R$.

Let $B$ be an ideal in $R$, and let $T,U∈Hom_R lr((M,N))$. The notation
$T≡U(mod B)$ shall be used to denote the fact that
$ T(m)-U(m)∈B N, quad m∈M. $
We now establish

#source(581)
#lemma[
  Let $M,N$ be torsion-free $R$-modules, let $T,U∈Hom_R lr((M,N))$, and suppose
  that there exists an ideal $B$ in $R$ for which $T≡U(mod B)$. Then
  $delta(T)+B=R$ implies $delta(U)+B=R$.
]<lem:congruent-maps-comaximal-determinant-ideals>
#proof[
  Since the result is obviously true when $B=(0)$, assume for the rest of the
  proof that $B≠(0)$. Then from $delta(T)+B=R$ we conclude that
  $ N=R N=delta(T)N+B N⊂T M+B N, $
  so that in fact $N=T M+B N$. However, $T≡U(mod B)$ then shows that
  $N=U M+B N$, whence $N≡B N(mod U M)$. Suppose there exists a prime ideal $P$
  dividing both $delta(U)$ and $B$. Since $P divides delta(U)$, that is,
  $P divides op("ord")(N\/U M)$, the remark made at the beginning of this
  section shows that $P(N\/U M)$ is properly contained in $N\/U M$, and so
  $P N≢N(mod U M)$. However, $P divides B$ implies that $P N⊃B N$, and so
  certainly $B N≢N(mod U M)$. This gives a contradiction, and so no such prime
  $P$ exists; that is, $B+delta(U)=R$. This completes the proof.
]
