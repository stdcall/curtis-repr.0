#import "main-defs.typ": *
#import "statements.typ": *

== Modules over Dedekind Domains <sec:modules-over-dedekind-domains>

In this section, $R$ denotes always a Dedekind domain. From §@sec:ideals we
recall that $R$ is an integral domain such that
#enum(
  numbering: "(i)",
  [$R$ is noetherian (that is, the ideals of $R$ satisfy the A.C.C.).],
  [Every prime ideal $P != 0$ in $R$ is maximal.],
  [$R$ is integrally closed in its quotient field $K$ (that is, if $r in K$ and
    if $R[r]$ is a finitely generated $R$-module, then $r in R$).],
)
By an $R$-module we shall understand always a left $R$-module on which the
identity element 1 of $R$ acts as identity operator. We recall that an
$R$-module $M$ is _torsion-free_ if $alpha m = 0$, $alpha in R$, $m in M$
implies either $alpha = 0$ or $m = 0$. #idx(
  "Modules",
  "over Dedekind domains",
)#idx("Dedekind domain", "modules over")

We prove first that any torsion-free $R$-module $M$ can be embedded in a vector
space $K M$ over the quotient field $K$ of $R$. The space $K M$ can be defined
by exactly the same construction used to construct the quotient field of an
integral domain, as follows: We consider the set $S$ of all pairs $(m, alpha)$,
$m in M$, $alpha in R$, $alpha != 0$, and define the equivalence relation on $S$
suggested by thinking of $(m, alpha)$ as $alpha^(-1) m$, namely,
$
  (m_1, alpha_1) ∼ (m_2, alpha_2) quad "if and only if"
  quad alpha_2 m_1 = alpha_1 m_2.
$
That this relation is reflexive and symmetric is immediate; transitivity follows
from the assumption that $M$ is torsion-free. We may thus partition $S$ into
disjoint equivalence classes, and denote by $[m, alpha]$ the class in which
$(m, alpha)$ lies. Define addition of classes by
$
  [m_1, alpha_1] + [m_2, alpha_2]
  = [alpha_2 m_1 + alpha_1 m_2, alpha_1 alpha_2],
$
and verify at once that the sum of classes does not depend on the choice of
representatives from those classes. The collection of #source(157)classes forms
an additive abelian group with respect to this operation, with zero element
$[0, 1]$. Now define the action of $K$ on this group by means of
$ beta/gamma dot [m, alpha] = [beta m, gamma alpha], quad gamma != 0. $
This definition is meaningful since, if $beta' slash gamma' = beta slash
gamma$ and $(m', alpha') ∼ (m, alpha)$, then
$(beta' m', gamma' alpha') ∼ (beta m, gamma alpha)$. The collection of
equivalence classes thus becomes a vector space over $K$, denoted by $K M$. If
$M$ is a finitely generated $R$-module, it is easily seen that $K M$ is a
finite-dimensional vector space over $K$. Further, if $M$ has an $R$-basis
${m_1, dots, m_t}$, the elements $[m_1, 1], dots, [m_t, 1]$ form a $K$-basis for
$K M$.

The mapping $m -> [m, 1]$ is obviously an $R$-isomorphism of $M$ into $K M$. We
shall usually regard $M$ as embedded in $K M$ by means of this mapping and shall
denote $[m, 1]$ briefly by $m$. Since
$ [m, alpha] = alpha^(-1) [m, 1] = alpha^(-1) m, $
the elements of $K M$ can be thought of as $K$-multiples of the elements of $M$,
and we have, for $m_1, m_2 in M$,
$
  alpha/beta m_1 + gamma/delta m_2
  = (beta delta)^(-1) (delta alpha m_1 + beta gamma m_2).
$
If $M = sum R m_i$, $m_i in M$, we have $K M = sum K m_i$; furthermore,
$M = sum ⊕ R m_i$ implies $K M = sum ⊕ K m_i$.

A more sophisticated approach to these matters can be given using the concept of
tensor product introduced in §@sec:tensor-products. There it was shown how to
make $K ⊗_R M$ into a vector space over $K$, and it is easily checked that
$sum xi_i ⊗ m_i -> sum xi_i [m_i, 1]$, $xi_i in K$, $m_i in M$, is a
$K$-isomorphism of $K ⊗_R M$ onto $K M$. The remarks about bases in $K M$, etc.,
can also be proved using the theorems of §@sec:tensor-products.

By the _R-rank_ of the torsion-free $R$-module $M$ we shall mean the dimension
$(K M: K)$; we have already shown that a finitely generated $R$-module has
finite rank. When $R != K$, the converse is false, as is evident from the
example $M = K$. It may be shown that the rank of $M$ is equal to the maximal
number of $R$-free elements in $M$. We shall often denote the rank of $M$ by
$(M: R)$.
#idx("Rank of a module")

Now let $M$, $N$ be two torsion-free $R$-modules, and let $theta: M -> N$ be an
$R$-isomorphism of $M$ onto $N$. It is straightforward to verify (and immediate
from the theory of tensor products) that $theta$ can be extended to a
$K$-isomorphism $theta'$ of $K M$ onto $K N$, given by #source(158)$
  theta' [m, alpha] = [theta m, alpha],
  quad m in M, alpha in R, alpha != 0.
$
This implies in particular that, for $m in M$ and $xi in K$,
$ theta'(xi m) = xi theta'(m) = xi theta(m). $
Hence, if $m in M$ and $xi in K$ are such that also $xi m in M$, we have
$ theta(xi m) = xi theta(m). $<eq:module-isomorphism-scalar-extension>
As an application of the above remarks, we prove

#lemma[
  The fractional ideals $M$, $N$ are $R$-isomorphic if and only if they are in
  the same ideal class.
]<lem:ideal-isomorphism-class>

#proof[
  If $M$, $N$ are in the same class, there exists $alpha in K$ such that
  $M = alpha N$, and obviously $M ≅ N$ as $R$-modules. Conversely, let
  $theta: M ≅ N$ be an $R$-isomorphism, and extend it to a $K$-isomorphism
  $theta': K M ≅ K N$. Then we have
  $ theta'(xi m) = xi theta'(m), quad m in K M, xi in K. $
  In particular, take $m = 1$, and restrict $xi$ to lie in $M$. Then we have
  $ theta(xi) = theta'(xi) = xi theta'(1), quad xi in M. $
  Therefore $theta$ is given by multiplication by $theta'(1)$, which shows that
  $N = M theta'(1)$, as we wished to prove.
]

In this section, we shall classify all finitely generated $R$-modules and shall
develop a theory of invariant factors analogous to that obtained for modules
over principal ideal rings. The $R$-ideals in $K$ (fractional ideals) will play
an important role. One thing to remember is that the fractional ideals are the
non-zero _finitely generated_ $R$-submodules of $K$.
#idx("Fractional ideal")

#lemma[
  Every finitely generated torsion-free $R$-module $M$ of rank 1 is
  $R$-isomorphic to an $R$-ideal in $K$.
]<lem:rank-one-module-ideal>

#proof[
  From the hypothesis, we see that $K M$ is a one-dimensional vector space $K m$
  where we may take $m in M$, $m != 0$. Let
  $ I = {alpha in K: alpha m in M}. $
  Then $I$ is an $R$-submodule of $K$, and the map $alpha -> alpha m$ gives an
  $R$-isomorphism of $I$ onto $M$. Since $M$ is finitely generated, so is $I$,
  and thus $I$ is an $R$-ideal in $K$. This completes the proof.
]

#lemma[
  Let $M$ be a non-zero finitely generated torsion-free $R$-module, and embed
  $M$ in $K M$. If $alpha in K$ is such that $alpha M subset M$, then
  $alpha in R$.
]<lem:finite-module-scalar-integral>

#proof[
  #source(159)Choose $m in M$, $m != 0$, and set
  $ I = {beta in K: beta m in M}. $
  As above, $I$ is a fractional ideal in $K$, and clearly $I supset R$. Now
  suppose $alpha in K$ is such that $alpha M subset M$; then $alpha in I$, so
  $R[alpha] subset I$. Since $I$ is finitely generated and $R$ is noetherian,
  also $R[alpha]$ is finitely generated. But $R$ is integrally closed, so we
  conclude that $alpha in R$.
]

In §@ss:pure-submodules we had introduced the concept of a pure submodule of a
module. The concept is of importance in our discussion of modules over Dedekind
domains. Let $N$ be a submodule of the $R$-module $M$. We called $N$ a _pure
submodule_ of $M$ if, for each $alpha in R$, $alpha N = N inter alpha M$. If $M$
is $R$-torsion-free, then $N$ is pure if and only if, for each non-zero
$alpha in R$ and each $m in M$, $alpha m in N$ implies $m in N$. We showed that
any direct summand is pure, that a submodule $N$ of a torsion-free module $M$ is
pure if and only if $M slash N$ is torsion-free, and that every subset of $M$
generates a uniquely determined pure submodule of $M$. The result
@prop:subspace-lattice-pure remains valid and asserts that if ${v_1, dots, v_n}$
is a $K$-basis of a vector space $V_0$, and if we set
$V = R v_1 ⊕ dots ⊕ R v_n$, then for any $K$-subspace $W_0$ of $V_0$ the module
$W_0 inter V$ is a pure submodule of $V$.

If $I_1, dots, I_n$ are $R$-ideals in $K$, the external direct sum
$I_1 ∔ dots ∔ I_n$ is a finitely generated torsion-free $R$-module of rank $n$.
We now prove the converse.

#theorem[
  Every finitely generated torsion-free $R$-module $M$ of rank $n$ is isomorphic
  to an external direct sum of $n$ fractional ideals.
]<th:dedekind-torsion-free-ideal-sum>

#proof[
  We use induction on $n$. In Lemma~@lem:rank-one-module-ideal, we have
  established the result for $n = 1$. Let $n >= 2$, and suppose the result is
  proved for modules of rank $n - 1$. Let us embed $M$ in the vector space $K M$
  over $K$. Choose $m in M$, $m != 0$, and let $N = K m inter M$ be the pure
  submodule of $M$ generated by $m$. Then $M slash N$ is $R$-torsion-free,
  finitely generated, and of rank $n - 1$. It follows from the induction
  hypothesis that there exist fractional ideals $I_1, dots, I_(n-1)$ in $K$ such
  that
  $ M slash N ≅ I_1 ∔ dots ∔ I_(n-1). $<eq:dedekind-rank-reduction>
  At this point it will suffice to prove that $N$ is an $R$-direct summand of
  $M$. For if we show that $M = N ⊕ T$ for some $R$-submodule $T$, then, on the
  one hand, we will have #source(160)$ T ≅ M slash N ≅ I_1 ∔ dots ∔ I_(n-1), $
  and, on the other hand, $N$ will be a torsion-free $R$-module of rank 1, and
  so $N ≅$ fractional ideal by @lem:rank-one-module-ideal. This will yield the
  desired result.

  The essential step in the next part of the argument amounts to showing (in the
  terminology of Chapter~@ch:non-semi-simple-rings) that the fractional ideals
  are projective $R$-modules.
  #idx("Projective module")

  Because of @eq:dedekind-rank-reduction, there exists an $R$-homomorphism $phi$
  of $M$ onto $I_1 ∔ dots ∔ I_(n-1)$ with kernel $N$. For each $j$, let
  $M_j = phi^(-1)(I_j)$, and set $phi_j = phi bar.v M_j$. Then $phi_j$ is a
  homomorphism of $M_j$ onto $I_j$ with kernel $N$. We shall deduce from this
  that $N$ is a direct summand of each $M_j$. Since $I_j^(-1) I_j = R$, there
  exist elements $alpha_1, dots, alpha_t in I_j^(-1)$ and
  $beta_1, dots, beta_t in I_j$ such that
  $ alpha_1 beta_1 + dots + alpha_t beta_t = 1. $
  Choose elements $x_1, dots, x_t in M_j$ such that $phi_j lr((x_i)) = beta_i$,
  $1 <= i <= t$, and let $gamma$ be a fixed non-zero element of $I_j$. Then each
  $gamma alpha_i in R$, and
  $ z = (gamma alpha_1) x_1 + dots + (gamma alpha_t) x_t $
  is some fixed element of $M_j$. We then have
  $
    phi(z) = sum (gamma alpha_i) phi(x_i) = gamma sum alpha_i beta_i
    = gamma.
  $
  Now let
  $ T_j = K z inter M_j $
  be the pure submodule of $M_j$ generated by $z$. We shall prove that
  $ M_j = T_j ⊕ N $<eq:ideal-projection-splitting>
  and begin by showing that $T_j inter N = 0$. For if $xi z in N$ where
  $xi in K$, then by @eq:module-isomorphism-scalar-extension we have
  $ 0 = phi(xi z) = xi phi(z) = xi gamma. $
  But this implies $xi = 0$ since $gamma$ is a non-zero element of $I_j$.
  Suppose now that $x$ is any element of $M_j$, and set
  $phi_j lr((x)) = xi in I_j$. Then each $xi alpha_i in R$, and so
  $ w = (xi alpha_1) x_1 + dots + (xi alpha_t) x_t in M_j. $
  But $w = xi gamma^(-1) z in K z$, so $w in K z inter M_j$, that is,
  $w in T_j$. Also
  $ phi(w) = xi gamma^(-1) phi(z) = xi $
  shows that $x - w in N$, and we have $x = w + (x - w)$. This proves that
  @eq:ideal-projection-splitting holds.

  #source(161)In each $M_j$ we have thus found a pure submodule $T_j$ such that
  $M_j = T_j ⊕ N$, and $phi(T_j) = phi(M_j) = I_j$. We shall now show that
  $ M = (T_1 + dots + T_(n-1)) ⊕ N. $<eq:dedekind-rank-one-complement>
  Clearly, $M = T_1 + dots + T_(n-1) + N$ since
  $phi(T_1 + dots + T_(n-1)) = I_1 ∔ dots ∔ I_(n-1)$. If
  $t_1 + dots + t_(n-1) in N$ where each $t_i in T_i$, then
  $ phi(t_1) + dots + phi(t_(n-1)) = 0. $
  However, each $phi(t_i) in I_i$ and hence is 0. Thus each $t_i = 0$, which
  completes the proof that @eq:dedekind-rank-one-complement holds. As we have
  observed, this also finishes the proof of the theorem.
]

Suppose now that
$ M ≅ I_1 ∔ dots ∔ I_n $<eq:dedekind-external-ideal-sum>
where the ${I_j}$ are non-zero fractional ideals in $K$. We may find non-zero
elements $alpha_1, dots, alpha_n in K$ such that each $alpha_j I_j supset R$.
Further, $I_j ≅ alpha_j I_j$ implies that
$ M ≅ alpha_1 I_1 ∔ dots ∔ alpha_n I_n. $
This shows that, by multiplying the ${I_j}$ in @eq:dedekind-external-ideal-sum
by non-zero elements of $K$, we may assume hereafter that each $I_j supset R$.
Now choose $m_j in M$ so that $m_j$ maps onto $1 in I_j$ in the isomorphism
$psi$ [in @eq:dedekind-external-ideal-sum]. Then we have, applying
@eq:module-isomorphism-scalar-extension to the inverse of $psi$,
$ M = I_1 m_1 ⊕ dots ⊕ I_n m_n. $<eq:dedekind-internal-ideal-sum>
Thus, ${m_1, dots, m_n}$ forms a “basis” for $M$ in the sense that every element
$m in M$ is expressible in the form
$ m = lambda_1 m_1 + dots + lambda_n m_n, quad lambda_j in I_j, $
and $sum lambda_j m_j = sum lambda'_j m_j$, $lambda_j, lambda'_j in I_j$,
implies $lambda_j = lambda'_j$, $1 <= j <= n$.

#theorem[
  Let $M = I_1 ∔ dots ∔ I_m$, $N = J_1 ∔ dots ∔ J_n$ be external direct sums of
  $R$-ideals in $K$. Then $M ≅ N$ if and only if $m = n$ and the products
  $I_1 dots I_m$ and $J_1 dots J_m$ are in the same ideal class.
]<th:ideal-sums-isomorphism-classification>

#proof[
  Assume first that $M ≅ N$; then $m = (M: R) = (N: R) = n$. Further, we may
  assume that each $I_k$ and each $J_k$ contains $R$, since we may achieve this
  state of affairs by replacing them by ideals in their classes, and this
  replacement does not affect the ideal class of the products $product I_k$,
  $product J_k$.

  Let $theta: M ≅ N$, and let $theta$ map $1 in I_k$ onto
  $(alpha_(k 1), dots, alpha_(k m))$ where $alpha_(k l) in J_l$. Then, by
  @eq:module-isomorphism-scalar-extension, $M$ maps onto #source(162)$
    (sum_k alpha_(k 1) I_k, dots, sum_k alpha_(k m) I_k)
  $
  so that
  $
    J_l = alpha_(1 l) I_1 + dots + alpha_(m l) I_m,
    quad l = 1, dots, m.
  $
  Therefore the product $J_1 dots J_m$ contains all the ideals
  $ alpha_(1 i_1) dots alpha_(m i_m) I_1 dots I_m $
  where $(i_1, dots, i_m)$ is any permutation of $(1, dots, m)$. If
  $delta = det(alpha_(i j))$, then $delta$ is a sum of such products
  $product alpha_(j i_j)$ and their negatives, and so
  $ J_1 dots J_m supset delta I_1 dots I_m. $
  On the other hand, we may find elements $beta_(l k) in I_k$ such that
  $theta(beta_(l 1), dots, beta_(l m)) = 1 in J_l$. Then
  $(beta_(i j))(alpha_(i j))$ is the identity matrix, and so
  $det(beta_(i j)) = delta^(-1)$. The above reasoning similarly shows that
  $ I_1 dots I_m supset delta^(-1) J_1 dots J_m. $
  Therefore $delta I_1 dots I_m = J_1 dots J_m$, which completes the first half
  of the proof.

  To prove the converse, it suffices to show that, if $I_1$ and $I_2$ are
  fractional ideals, then
  $ I_1 ∔ I_2 ≅ R ∔ I_1 I_2. $
  Since we may replace $I_1$ and $I_2$ by ideals in their classes, we may show
  (Exercise~@exc:coprime-ideal-class-representatives) that we may assume
  $I_1 + I_2 = R$ (sum of ideals in $K$). Choose $alpha_1 in I_1$,
  $alpha_2 in I_2$ such that $alpha_1 - alpha_2 = 1$. Let
  $
    phi(beta_1, beta_2) = (beta_1 + beta_2, alpha_1 beta_2 + alpha_2 beta_1),
    quad beta_1 in I_1, beta_2 in I_2.
  $
  Then $phi: I_1 ∔ I_2 -> R ∔ I_1 I_2$ is an $R$-homomorphism. We now prove that
  $phi$ is an isomorphism “onto.” Let $alpha in R$, $gamma in I_1 I_2$; set
  $beta_1 = alpha_1 alpha - gamma$,
  $beta_2 = alpha - beta_1 = gamma - alpha_2 alpha$. We find readily that
  $(beta_1, beta_2)$ is the unique element of $I_1 ∔ I_2$ such that
  $phi(beta_1, beta_2) = (alpha, gamma)$. This completes the proof of the
  theorem.
]

#corollary(numbered: false)[
  If $I_1, dots, I_n$ are fractional ideals, then
  $I_1 ∔ dots ∔ I_n ≅ R ∔ dots ∔ R ∔ (I_1 dots I_n)$ where there are $(n - 1)$
  $R$'s on the right-hand side.
]<cor:dedekind-ideal-product-normal-form>

We are now ready to prove the invariant factor theorem for finitely generated
torsion-free $R$-modules. We shall follow the treatment given by Chevalley
[@bib:Chevalley1936].

#theorem(title: emph[Invariant Factor Theorem])[
  Let $M$, $N$ be finitely generated torsion-free $R$-modules of the same rank
  $k$, such that #source(163)$N subset K M$. Then there exist elements
  $m_1, dots, m_k in M$ and fractional ideals $I_1, dots, I_k$, $E_1, dots, E_k$
  such that $E_j supset E_(j+1)$ $(j = 1, dots, k - 1)$ and such that
  $
    M = I_1 m_1 ⊕ dots ⊕ I_k m_k, quad
    N = E_1 I_1 m_1 ⊕ dots ⊕ E_k I_k m_k.
  $<eq:dedekind-invariant-factor-decomposition>
  The ideals $E_1, dots, E_k$ are uniquely determined by the pair $M$, $N$ and
  are called the _invariant factors_ of $N$ in $M$.
  #idx(target: [@th:dedekind-invariant-factors], "Invariant factor theorem")
  #idx("Invariant factors")
]<th:dedekind-invariant-factors>

#proof[
  The case $k = 0$ is immediate.
  #case-list(
    numbering: "Step 1.",
    [#case[Assume that $k >= 1$ and that the result has been proved for modules
      of rank $k - 1$. By virtue of the hypothesis, we may regard both $M$ and
      $N$ as embedded in a common $k$-dimensional vector space $K M (= K N)$.
      Thus, for any $m in M$, there exists a non-zero $alpha in R$ such that
      $alpha m in N$. Since $M$ is finitely generated, this implies the
      existence of $gamma in R$, $gamma != 0$, such that
      $ gamma M subset N. $]<case:dedekind-invariant-factor-common-multiple>],
    [#case[Let
        $ E' = {alpha in K: alpha N subset M}. $
        Obviously $E'$ is a non-zero $R$-submodule of $K$. Further,
        $alpha in E'$ implies $alpha N subset M subset gamma^(-1) N$, and so
        $gamma alpha N subset N$. From Lemma~@lem:finite-module-scalar-integral,
        we deduce that $gamma alpha in R$, or $alpha in gamma^(-1) R$. Therefore
        $E'$ is a submodule of $gamma^(-1) R$ and so is a fractional ideal in
        $K$. From its definition, $E'$ is the largest ideal such that
        $E' N subset M$. Setting $E = (E')^(-1)$, we deduce that $E$ is the
        unique minimal fractional ideal such that
        $ N subset E M. $
        For any proper integral ideal $P$, we therefore have
        $N subset.not P E M$.

        Let $P_1, dots, P_s$ be the distinct prime ideals which either contain
        the principal ideal $gamma R$ or occur with negative exponent in the
        factorization of $E$ into powers of prime ideals. For each $i$,
        $1 <= i <= s$, choose $n_i in N$ such that $n_i in.not P_i E M$. Then
        choose $mu_i in R$ such that
        $
          mu_i ≡ 0 quad (mod product_(j != i) P_j),
          quad mu_i ≢ 0 quad (mod P_i),
        $
        and set
        $ n = sum_(i=1)^s mu_i n_i in N. $
        If $s = 0$, choose any non-zero $n in N$ instead. We claim
        $n in.not P_i E M$ for any $i$; suppose, for example, $n in P_1 E M$.
        Then $mu_i n_i in P_1 N subset P_1 E M$ for $i != 1$, and hence
        $mu_1 n_1 in P_1 E M$. Since #source(164)$P_1$ is a maximal ideal, we
        can choose $mu in R$, $p in P_1$ such that $p + mu mu_1 = 1$. Then
        $ n_1 = p n_1 + mu mu_1 n_1 in P_1 E M, $
        which is impossible. We have thus obtained an element $n in N$ such that
        $n in.not P_i E M$ for $i = 1, dots, s$.]
      <case:dedekind-invariant-factor-minimal-ideal>],
    [#case[The module $K n inter N$ is a pure submodule of $N$ of rank 1;
        similarly, $K n inter M$ is a pure submodule of $M$ of rank 1. An
        argument similar to the proof of Lemma~@lem:rank-one-module-ideal shows
        that there exist fractional ideals $A$, $B$ such that
        $ K n inter N = A n, quad K n inter M = B n. $
        Then $E' A n subset E' N subset M$ implies $E' A subset B$, so that
        $B = C' E' A$ where $C'$ is the inverse of an integral ideal $C$. Next,
        we have $gamma B n subset gamma M subset N$, and so $gamma B subset A$,
        or $gamma in A B^(-1) = C E$. Therefore $C E$ contains the principal
        ideal $gamma R$, so that every prime ideal factor of $C$ either contains
        $gamma R$ or occurs in the “denominator” of $E$. Hence the prime ideal
        divisors of $C$ are among $P_1, dots, P_s$. On the other hand, if
        $P_i supset C$, then
        $ n in A n = C E B n subset C E M subset P_i E M, $
        which is impossible. Therefore $C = R$, and $B = E' A$.]
      <case:dedekind-invariant-factor-rank-one-ideals>],
    [#case[Set $N_1 = A n$, $M_1 = E' A n$; we have shown that $N_1$, $M_1$ are
      pure submodules of rank 1 of $N$, $M$, respectively. The proof of
      Theorem~@th:dedekind-torsion-free-ideal-sum then implies that $M_1$ is an
      $R$-direct summand of $M$; that is, there exists a complementary submodule
      $M'_1$ of $M$ such that
      $ M = M_1 ⊕ M'_1. $
      We claim then that
      $ N = N_1 ⊕ N'_1, quad N'_1 = K M'_1 inter N. $
      Obviously $K N'_1 = K M'_1$ so that
      $
        N_1 inter N'_1 subset K N_1 inter K N'_1
        = K M_1 inter K M'_1 = (0).
      $
      Further, if $x in N$, we may write
      $ x = alpha n + y, quad alpha in K, y in K M'_1, $
      Then $E' x = E' alpha n + E' y$; however, $E' x subset M$,
      $E' alpha n subset K M_1$, $E' y subset K M'_1$ imply that
      $E' alpha n subset M_1$. Therefore $alpha n in E M_1 = N_1$, and hence
      $y in K M'_1 inter N = N'_1$. We have thus shown that #source(165)$
        M = B n ⊕ M'_1, quad N = E B n ⊕ N'_1,
        quad K M'_1 = K N'_1.
      $]<case:dedekind-invariant-factor-direct-splitting>],
    [#case[Choose $b in B$, $b != 0$, and take $b n in M$ as the last generator,
      replacing $B$ by $b^(-1) B$; the ideal $E$ is unchanged. If $k = 1$, the
      existence assertion is now proved. Otherwise we apply the induction
      hypothesis to $M'_1$, $N'_1$ to deduce the existence of elements
      $m_1, dots, m_(k-1) in M'_1$ and ideals $A_1, dots, A_(k-1)$,
      $E_1, dots, E_(k-1)$ in $K$ such that $E_j supset E_(j+1)$
      $(j = 1, dots, k - 2)$ and such that
      $ M'_1 = A_1 m_1 ⊕ dots ⊕ A_(k-1) m_(k-1), $
      $ N'_1 = E_1 A_1 m_1 ⊕ dots ⊕ E_(k-1) A_(k-1) m_(k-1). $
      To complete the proof of the first part of the theorem, it is sufficient
      to prove that $E supset E_1$. It is immediate that $E_1$ is characterized
      as the unique minimal $R$-ideal in $K$ such that $E_1 M'_1 supset N'_1$.
      But we have $E M'_1 supset N'_1$ so that $E supset E_1$, as we wish to
      prove.]<case:dedekind-invariant-factor-induction>],
    [#case[We have to prove finally that the ideals $E_1, dots, E_k$ in
        @eq:dedekind-invariant-factor-decomposition are uniquely determined. By
        replacing $M$ by $E_1 M$ if necessary, we may assume all the ideals
        ${E_i}$ are integral ideals in $R$. Then, by
        Corollary~@cor:ideal-quotient-additive-isomorphism and
        Exercise~@exc:fractional-ideal-quotient-isomorphism, we have
        $
          M slash N ≅ I_1 slash E_1 I_1 ∔ dots ∔ I_k slash E_k I_k
          ≅ R slash E_1 ∔ dots ∔ R slash E_k.
        $
        The modules ${R slash E_i}$ are cyclic $R$-modules with annihilating
        ideals ${E_i}$, $1 <= i <= k$. Moreover, each module $R slash E_i$
        satisfies both chain conditions for submodules because there are at most
        a finite number of ideals between $E_i$ and $R$. Therefore $M slash N$
        has a composition series. The rest of the proof of the uniqueness of the
        ${E_i}$ is entirely analogous to the proof of
        Theorem~@th:module-invariant-factors and will be left as an exercise for
        the reader.]
      <case:dedekind-invariant-factor-uniqueness>],
  )
]

#smallcaps[Remarks.]
#enum(
  numbering: "(1)",
  [If, in the above theorem, we assume also that $N subset M$, obviously each
    $E_i$ is an integral ideal.],
  [Since the elements $m_1, dots, m_k$ all lie in $M$, it follows that each
    $I_j$ contains 1, and hence each $I_j supset R$.],
)

A slight modification of the proof of the previous theorem establishes the
following more general result.

#corollary[
  Let $M$ and $N$ be finitely generated torsion-free $R$-modules such that
  $N subset K M$, and let $M$ have rank $k$. Then there exist elements
  $m_1, dots, m_k$ in $M$ and fractional ideals $I_1, dots, I_k$,
  $E_1, dots, E_l$ [where $l = (N: R)$] such that $E_i supset E_(i+1)$ for
  $1 <= i <= l - 1$, and
  $
    M = I_1 m_1 ⊕ dots ⊕ I_k m_k, quad
    N = E_1 I_1 m_1 ⊕ dots ⊕ E_l I_l m_l.
  $
  If $N subset M$, each $E_i$ is an integral ideal.
]<cor:dedekind-invariant-factors-unequal-rank>

#corollary[
  #source(166)Let $M$ be a finitely generated torsion-free $R$-module over a
  Dedekind domain $R$. Then a submodule $N$ of $M$ is pure if and only if $N$ is
  a direct summand of $M$.
]<cor:dedekind-pure-direct-summand>

#proof[
  This result follows immediately from
  @cor:dedekind-invariant-factors-unequal-rank and from the fact that $N$ is
  pure if and only if $M slash N$ is torsion-free.
]

#corollary[
  Every finitely generated $R$-module is isomorphic to an external direct sum of
  fractional ideals in $K$ and $R$-modules of the form $R slash I$ where $I$ is
  an integral ideal.
]<cor:dedekind-finitely-generated-structure>

The proof is similar to the proof of
Theorem~@th:pid-finitely-generated-structure in that $M$ is first represented as
a homomorphic image of a free $R$-module on a finite basis. Then
Corollary~@cor:dedekind-invariant-factors-unequal-rank is applied, and the
conclusion of @cor:dedekind-finitely-generated-structure follows from the
observation that
$ I_j m_j slash E_j I_j m_j ≅ I_j slash E_j I_j ≅ R slash E_j $
by Exercise~@exc:fractional-ideal-quotient-isomorphism.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

$R$ denotes always a Dedekind ring with quotient field $K$.

#exercise[
  Let $M$ be the left $R$-module $lmodule(R, R)$. Show that $K M ≅ K$.
]<exc:regular-module-quotient-field>

#exercise[
  Let $V_0$ be a vector space over $K$, and let $V$ be an $R$-submodule of
  $V_0$. Let $M$ be a torsion-free $R$-module for which there exists an
  $R$-isomorphism $theta: V ≅ M$. If $K V$ denotes the $K$-subspace of $V_0$
  generated by the elements of $V$, prove that $theta$ may be extended to a
  $K$-isomorphism $theta: K V ≅ K M$.
]<exc:quotient-field-extension-isomorphism>

#exercise[
  Show that the $R$-rank $(M: R)$ of the torsion-free $R$-module $M$ equals the
  maximal number of $R$-free elements of $M$.
]<exc:module-rank-independent-elements>

#exercise[
  If $I$ and $J$ are fractional ideals in $K$, show that there exist non-zero
  elements $alpha, beta in K$ such that $alpha I$ and $beta J$ are relatively
  prime integral ideals. #hint[@exc:coprime-ideal-class-representatives][
    Choose non-zero $beta, gamma in K$ such that $beta J$ and $gamma I^(-1)$ are
    integral ideals. Choose $F$ integral such that $F dot gamma I^(-1)$ is
    principal and $F + beta J = R$. Then $F = alpha I$ for some $alpha in K$
  ]<hint:coprime-ideal-class-representatives>. [#emph[Remark:] In the above
  hint, $F$ could have been chosen so as to be relatively prime to any
  preassigned integral ideal $C$ as well as to $beta J$].
]<exc:coprime-ideal-class-representatives>

#exercise[
  Let $I_1$ and $I_2$ be fractional ideals, $E_1$ and $E_2$ integral ideals such
  that $E_2 subset E_1$. Prove that there exists an isomorphism of $I_1 ∔ I_2$
  onto $R ∔ I_1 I_2$ which carries $E_1 I_1 ∔ E_2 I_2$ onto $E_1 ∔ E_2 I_1 I_2$.
  #hint[@exc:ideal-sum-invariant-factor-isomorphism][
    After replacing $I_1$ and $I_2$ by equivalent ideals, we may assume (by the
    preceding exercise) that $I_1$ and $I_2$ are integral ideals such that
    $I_1 + E_2 I_2 = R$. Now choose $alpha_1 in I_1$, $alpha_2 in E_2 I_2$ such
    that $alpha_1 - alpha_2 = 1$, and proceed as in the latter half of the proof
    of Theorem~@th:ideal-sums-isomorphism-classification
  ]<hint:ideal-sum-invariant-factor-isomorphism>.
]<exc:ideal-sum-invariant-factor-isomorphism>

#exercise[
  Let $M$ be a finitely generated torsion-free $R$-module of rank $k >= 1$, $N$
  a submodule of $M$ of rank $l$, and $E_1, dots, E_l$ the invariant factors of
  $N$ in $M$. If $l < k$, assume in addition that $K N inter M$ is free. Show
  that there exists a fractional ideal $I$ and an isomorphism #source(167)$
    theta: M ≅ R ∔ dots ∔ R ∔ I quad (k "summands")
  $
  such that
  $
    theta(N) = cases(
      E_1 ∔ dots ∔ E_l quad l < k,
      E_1 ∔ dots ∔ E_(k-1) ∔ E_k I quad l = k.,
    )
  $
]<exc:dedekind-invariant-factor-normal-form>

#exercise[
  Using the notation of §@ss:further-ideal-classes, show that $R'$ is a
  torsion-free finitely generated $R$-module of rank $n = (K': K)$. Hence we may
  write
  $ R' = B_1 x_1 ⊕ dots ⊕ B_n x_n $
  with $x_1, dots, x_n in K'$, and the ${B_i}$ $R$-ideals in $K$. If $A$ is any
  non-zero ideal in $R$, prove that
  $ (R')/(A R') ≅ B_1/(A B_1) ∔ dots ∔ B_n/(A B_n) $
  as $R$-modules. Using @cor:ideal-quotient-additive-isomorphism, prove from
  this that
  $ N(A R') = {N(A)}^n. $
  [Compare with @eq:extended-ideal-norm.]
]<exc:extension-norm-without-normality>
