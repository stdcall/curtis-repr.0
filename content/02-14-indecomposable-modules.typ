#import "main-defs.typ": *
#import "statements.typ": *

== Indecomposable Modules <sec:indecomposable-modules>

#idx("Indecomposable modules", target: [@sec:indecomposable-modules])
#idx("Modules", "indecomposable", target: [@sec:indecomposable-modules])
#idx(
  "Decomposable module",
  "definition of",
  target: [@def:indecomposable-module],
)
#definition[
  An $R$-module $M$ is said to be _indecomposable_#idx("Indecomposability")#idx(
    "Indecomposable modules",
    "definition of",
  ) if $M != (0)$ and if it is impossible to express $M$ as a direct sum of two
  non-trivial submodules.
]<def:indecomposable-module>

The importance of indecomposable modules lies in the fact that any module
satisfying both chain conditions is a direct sum of indecomposable modules, and
these modules are uniquely determined up to isomorphism. The purpose of this
section is to prove these results.

#theorem[
  If the submodules of $M$ satisfy the D.C.C., then $M$ can be expressed as a
  direct sum of a finite number of indecomposable modules.
]<th:indecomposable-decomposition-existence>

#proof[
  Let $S$ be the set of non-zero submodules of $M$ which cannot be expressed as
  direct sums of finite sets of indecomposable submodules of $M$. Suppose that
  $S$ is non-empty. Then by Theorem @th:descending-chain-minimum, $S$ contains a
  minimal element $M'$. Clearly $M' != 0$, and $M'$ cannot be indecomposable.
  Therefore $M'=M_1⊕M_2$, where $M_1$ and $M_2$ are proper submodules of $M'$.
  Neither $M_1$ nor $M_2$ can lie in $S$, and so each is a direct sum of
  indecomposable submodules of $M$. Therefore $M'$ is also such a sum, and we
  have reached a contradiction. Therefore $S$ is empty, and all submodules of
  $M$, including $M$ itself, can be expressed as finite direct sums of
  indecomposable modules.
]

Before proceeding, it is necessary to recall from § @ss:module-homomorphisms
that the existence of a direct sum decomposition

$ M=M_1⊕dots.c⊕M_k $

is equivalent to the existence of a set of projections $pi_1,dots.c,pi_k$ in
$Hom_R lr((M,M))$ such that

$
  1=pi_1+dots.c+pi_k, \
  pi_i^2=pi_i, quad 1<=i<=k, quad pi_i pi_j=pi_j pi_i=0, quad i != j,
$

and

$ pi_i lr((M))=M_i, quad 1<=i<=k. $

#source(94)
Now we shall establish some lemmas preliminary to the proof of the uniqueness
theorem for direct decompositions into indecomposable modules.

#lemma[
  Let $M$ be an indecomposable $R$-module, and let $N$ be a non-zero $R$-module.
  Suppose there exist maps $theta in Hom_R lr((N,M))$ and
  $pi in Hom_R lr((M,N))$ such that $theta$ is an isomorphism, $pi$ maps $M$
  onto $N$, and $pi theta$ is an $R$-automorphism of $N$. Then $theta$ is an
  isomorphism of $N$ onto $M$, and $pi$ is an isomorphism of $M$ onto $N$.
]<lem:indecomposable-retraction-isomorphism>

#proof[
  Let $M_1$ be the kernel of $pi$; then $M_1$ is a submodule of $M$. We now
  prove that $M=theta N⊕M_1$. If $m in M$, then $pi m in N$, and so there exists
  an element $n in N$ such that $pi m=(pi theta)n$. Therefore
  $m-theta n in M_1$, and so $m=theta n+"element of" M_1$. Furthermore, let
  $m in theta N inter M_1$; then on the one hand $pi m=0$, and on the other
  $m=theta n$ for some $n in N$. Thus $0=pi m=pi theta n$, and so $n=0$. This
  shows that $M=theta N⊕M_1$.

  However, the indecomposability of $M$ implies that either $theta N=0$ or
  $M_1=0$. Now $N=pi theta N != 0$, so $theta N != 0$. Thus $M_1=0$ and
  $M=theta N$, which proves the lemma.
]

#lemma[
  Let $M$ be a non-zero indecomposable $R$-module whose submodules satisfy both
  chain conditions. Let $tau_1,dots.c,tau_r in Hom_R lr((M,M))$ be such that
  $tau_1+dots.c+tau_r$ is an automorphism#footnote(
    numbering: _ => "*",
  )[“Automorphism” of course means “$R$-automorphism.”] of $M$. Then at least
  one $tau_i$ is an automorphism of $M$.
]<lem:indecomposable-sum-automorphism>

#proof[
  It suffices to prove the lemma when $r=2$, since if the result is established
  for that case, then from

  $ tau_1+(tau_2+dots.c+tau_r)="automorphism of" M $

  we could deduce that either $tau_1$ is an automorphism of $M$ (in which case
  we are through) or $(tau_2+dots.c+tau_r)$ is an automorphism of $M$ (in which
  case we repeat the argument).

  Now let $tau_1+tau_2=psi$ be an automorphism of $M$; letting
  $phi_i=tau_i psi^(-1)$, we have

  $ phi_1+phi_2=1, quad phi_i in Hom_R lr((M,M)), $

  and it suffices to show that either $phi_1$ or $phi_2$ is an automorphism of
  $M$. Since $phi_2=1-phi_1$, we see that $phi_1$ and $phi_2$ commute, and so
  for each positive integer $k$ we have

  $ 1=(phi_1+phi_2)^k=sum_(n=0)^k binom(k, n)phi_1^n phi_2^(k-n). $

  #source(95)
  If both $phi_1$ and $phi_2$ were nilpotent (that is, if there existed positive
  integers $n_1,n_2$ such that $phi_1^(n_1)=0$, $phi_2^(n_2)=0$), then choosing
  $k=n_1+n_2$ we would have $1=(phi_1+phi_2)^k=0$, which is impossible.
  Therefore not both $phi_1$ and $phi_2$ are nilpotent. Suppose $phi_1$ is not
  nilpotent; we shall prove that $phi_1$ is an automorphism of $M$.

  Set

  $ N_j={m in M:phi_1^j m=0} $

  Then $N_j$ is a submodule of $M$, and we have two chains of submodules

  $
    N_1 subset N_2 subset dots.c, quad
    M supset phi_1 M supset phi_1^2 M supset dots.c.
  $

  Since the submodules of $M$ are assumed to satisfy both chain conditions, both
  chains terminate, and so there exists a positive integer $t$ such that

  $ N_t=N_(t+1)=dots.c, quad phi_1^t M=phi_1^(t+1) M=dots.c. $

  Set $mu=phi_1^t in Hom_R lr((M,M))$; then $mu != 0$ since $phi_1$ is not
  nilpotent.

  We shall now apply Lemma @lem:indecomposable-retraction-isomorphism with
  $N=mu M$, where $theta: N -> M$ is the injection map and where $pi=mu$. In
  order for the lemma to be applicable, we must verify that $pi theta$ is an
  automorphism of $N$, that is, that $mu$ is an automorphism of $mu M$. We have

  $ mu(mu M)=phi_1^(2t) M=phi_1^t M=mu M, $

  so $mu$ maps $mu M$ onto itself. Further, if $m in M$ is such that
  $mu(mu m)=0$, then $m in N_(2t)$; but $N_(2t)=N_t$, so $mu m=0$. Therefore,
  $mu$ is an automorphism of $mu M$. We may therefore use Lemma
  @lem:indecomposable-retraction-isomorphism to deduce that $M$ coincides with
  $mu M$ and that $mu$ is an automorphism of $M$. Since $phi_1^t$ is an
  automorphism of $M$, obviously so is $phi_1$.
]

We may now prove the following basic result:

#idx("Krull-Schmidt theorem", target: [@th:krull-schmidt])
#theorem(title: [Krull-Schmidt])[
  Let $M$ be an $R$-module whose submodules satisfy both chain conditions, and
  let

  $ M=M_1⊕dots.c⊕M_h=N_1⊕dots.c⊕N_k $

  be two decompositions of $M$ into direct sums of non-zero indecomposable
  submodules. Then $h=k$, and there exists a permutation ${j_1,dots.c,j_h}$ of
  ${1,dots.c,h}$ such that

  $ M_1 ≅ N_(j_1),dots.c,M_h ≅ N_(j_h). $
]<th:krull-schmidt>

#proof[
  We use induction on $h$; the result is trivial for $h=1$. Suppose it proved
  for modules possessing a direct sum decomposition into fewer than $h$
  indecomposable submodules. We proceed to prove
  #source(96)
  the result for the module $M$ given above.

  Let $mu_i: M -> M_i$, $nu_j: M -> N_j$ be the projections associated with the
  above decompositions. Then we have

  $
    1=mu_1+dots.c+mu_h=nu_1+dots.c+nu_k,
    \ mu_i mu_j=nu_i nu_j=0 quad (i != j).
  $

  Therefore

  $ mu_1=mu_1 nu_1+mu_1 nu_2+dots.c+mu_1 nu_k. $

  If we restrict the operators $mu_1 nu_j$ to $M_1$, the above equation becomes

  $ 1=mu_1 nu_1+dots.c+mu_1 nu_k quad "on" M_1, $

  and here each $mu_1 nu_j in Hom_R lr((M_1,M_1))$. Since $M_1$ is
  indecomposable, we deduce from Lemma @lem:indecomposable-sum-automorphism that
  some $mu_1 nu_j$ is an automorphism of $M_1$. Suppose $mu_1 nu_1$ is an
  automorphism of $M_1$; then we have

  $ M_1 arrow.r.long^(nu_1) N_1 arrow.r.long^(mu_1) M_1 $

  so that $nu_1$ is an isomorphism and $mu_1$ is “onto.” We may therefore use
  Lemma @lem:indecomposable-retraction-isomorphism to deduce that both $nu_1$
  and $mu_1$ are isomorphisms “onto.”

  We now show that the sum $N_1+M_2+dots.c+M_h$ is direct; for let
  $n_1+m_2+dots.c+m_h=0$, and apply $mu_1$ to both sides. This gives
  $mu_1 n_1=0$, whence (since $mu_1$ is an isomorphism) also $n_1=0$. Therefore
  $m_2+dots.c+m_h=0$, and so $m_2=dots.c=m_h=0$. Set

  $ M'=N_1⊕M_2⊕dots.c⊕M_h subset M, $

  and define $rho in Hom_R lr((M,M))$ by

  $ rho=nu_1 mu_1+mu_2+dots.c+mu_h. $

  It is then easy to see that $rho$ is an isomorphism of $M$ onto $M'$ which
  maps $M_1$ onto $N_1$. We claim that in fact $M'=M$; for the chain

  $ M supset rho M supset rho^2 M supset dots.c $

  terminates, so

  $ rho^a M=rho^(a+1) M=dots.c $

  for some positive integer $a$. Therefore to each $m in M$ corresponds an
  element $m^* in M$ such that $rho^a m=rho^(a+1)m^*$. In that case,
  $rho^a lr((m-rho m^*))=0$, so $m=rho m^*$. This shows that $M=rho M=M'$.

  We have therefore obtained an automorphism $rho$ of $M$ which maps $M_1$
  isomorphically onto $N_1$. Consequently

  $ M slash M_1 ≅ rho M slash rho M_1=M slash N_1; $

  #source(97)
  that is,

  $ M_2⊕dots.c⊕M_h ≅ N_2⊕dots.c⊕N_k. $

  Let $M_i -> M'_i$ in the above isomorphism. Then $M_i ≅ M'_i$, and

  $ M'_2⊕dots.c⊕M'_h=N_2⊕dots.c⊕N_k. $

  By the induction hypothesis, the ${M'_i}$ are isomorphic to the
  ${N_j:j=2,dots.c,k}$ in some order. This proves the theorem.
]

#corollary[
  Let $M$ be an $R$-module whose submodules satisfy both chain conditions, and
  let $M=M_1⊕dots.c⊕M_k$ be a decomposition of $M$ into a direct sum of non-zero
  indecomposable submodules. Then any submodule $N$ of $M$ which is a direct
  summand of $M$ is isomorphic to a direct sum of a subset of the modules
  $M_1,dots.c,M_k$.
]<cor:krull-schmidt-direct-summand>

#proof[
  Since $N$ is a direct summand of $M$, there exists a submodule $N'$ such that

  $ M=N⊕N'. $

  By Theorem @th:indecomposable-decomposition-existence, both $N$ and $N'$ can
  be expressed as direct sums of non-zero indecomposable submodules of $M$, say

  $ N=N_1⊕dots.c⊕N_t, quad N'=N_(t+1)⊕dots.c⊕N_u. $

  Then $M=N_1⊕dots.c⊕N_u$ gives a direct sum decomposition of $M$ into non-zero
  indecomposable submodules. By the Krull-Schmidt theorem, the ${N_i}$ are the
  same as the ${M_j}$ up to isomorphism and order of occurrence.
]

We may ask whether in a direct sum decomposition of $M$ into non-zero
indecomposable submodules, the individual summands are in fact unique. The
Krull-Schmidt theorem asserts that the summands are unique up to operator
isomorphism and order of occurrence, provided that the submodules of $M$ satisfy
both chain conditions. We may see from an example that the summands need not be
unique; for let $R$ be a field and $M$ a finite-dimensional vector space over
$R$. Then if ${m_1,dots.c,m_k}$ is any $R$-basis of $M$, we have
$M=R m_1⊕dots.c⊕R m_k$. Other choices of bases give decompositions with other
summands.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Is the converse of Theorem @th:indecomposable-decomposition-existence true?
]<exc:indecomposable-decomposition-converse>

#exercise[
  Verify the statement which precedes Lemma
  @lem:indecomposable-retraction-isomorphism.
]<exc:direct-sum-projection-equivalence>

#exercise[
  #source(98)
  Let $M$ be an $R$-module, and let $phi in Hom_R lr((M,M))$. Suppose there
  exists a positive integer $k$ such that $phi^k$ is an automorphism of $M$.
  Prove that $phi$ is also an automorphism of $M$.
]<exc:automorphism-power>

#exercise[
  Let $R$ be the group ring $K G$ where $[G:1]>1$ and $K$ is the rational field.
  Set

  $ e_1=[G:1]^(-1) sum_(x in G) x, $

  and $e_2=1-e_1$, where $1$ is the identity element of $G$. Prove that
  $e_1^2=e_1$, $e_2^2=e_2$, $e_1 e_2=e_2 e_1=0$ and that

  $ R=R e_1⊕R e_2 $

  gives a decomposition of $R$ as a sum of two-sided ideals.
]<exc:group-ring-two-sided-summands>

#exercise[
  Let $R$ be a ring with unity element $1$, and let $e_1,dots.c,e_n$ be elements
  of the center of $R$ such that

  $ 1=e_1+dots.c+e_n, quad e_i^2=e_i, quad e_i e_j=0 quad (i != j). $

  Show that

  $ R=R e_1⊕dots.c⊕R e_n $

  and that each $R e_i$ is a two-sided ideal in $R$.
]<exc:central-idempotent-ring-decomposition>
