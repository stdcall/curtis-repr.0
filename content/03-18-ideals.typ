#import "main-defs.typ": *
#import "statements.typ": *

== Ideals <sec:ideals>

To begin with we fix an algebraic number field $K$, and let $R$ be the ring of
all algebraic integers in $K$.
#idx("Ideals")

#definition[
  An _ideal in K_ (or _fractional ideal_) is a non-zero finitely generated
  $R$-submodule of $K$. An _integral ideal_ is an ideal which is contained in
  $R$. #idx("Ideal in an algebraic number field")#idx("Fractional ideal") #idx(
    "Ideals",
    "fractional",
  )#idx("Integral ideal")
]<def:fractional-integral-ideal>

#definition[
  A _prime ideal_ $P$ is a (non-zero) integral ideal properly contained in $R$
  such that
  $
    alpha, beta in R, alpha, beta in.not P quad "imply"
    quad alpha beta in.not P.
  $
  #idx("Prime ideal")#idx("Ideals", "prime")
]<def:prime-ideal>

A _maximal ideal_ in $R$ is a proper ideal in $R$ not properly contained in any
proper ideal in $R$. It is immediate that every maximal ideal is prime. We show
that, because of the special properties of $R$, the converse is also true. #idx(
  "Maximal ideal",
)#idx("Ideals", "maximal")

#theorem[
  Every prime ideal in $R$ is maximal.
]<th:number-integers-prime-maximal>

#proof[
  Let $P$ be a prime ideal in $R$, and consider $P inter Z$. Since $P != (0)$,
  there exists an element $alpha in P$, $alpha != 0$. Let
  $
    op("Irr")(alpha, Q) = x^m + a_1 x^(m-1) + dots + a_m,
    quad a_i in Z.
  $
  Then $a_m != 0$, and
  $
    a_m = -(alpha^m + a_1 alpha^(m-1) + dots + a_(m-1) alpha)
    in P inter Z.
  $
  #source(120)Hence $P inter Z != (0)$. Clearly, $P inter Z$ is a prime ideal of
  $Z$, for $P inter Z != Z$ because $1 in.not P$. Therefore $P inter Z = p Z$
  for some rational prime $p$. We may remark that $P$ cannot contain two
  distinct rational primes $p$, $q$, for, if so, we could choose $a, b in Z$
  such that $1 = a p + b q in P$, which is impossible.

  Now let $A$ be an integral ideal such that
  $ P subset A subset R $
  where each inclusion is proper. Then $A inter Z$ is an ideal in $Z$ which
  contains $P inter Z$; furthermore, $1 in.not A$ implies $1 in.not A inter Z$.
  Therefore we have (since $p Z$ is a maximal ideal in $Z$) $A inter Z = p Z$.
  Choose $beta in A$, $beta in.not P$, and let
  $
    op("Irr")(beta, Q) = x^n + b_1 x^(n-1) + dots + b_n,
    quad b_i in Z.
  $
  As above, $b_n in A inter Z = P inter Z$, so
  $ beta(beta^(n-1) + b_1 beta^(n-2) + dots + b_(n-1)) in P. $
  Since $beta in.not P$ and $P$ is prime, this implies
  $ beta^(n-1) + b_1 beta^(n-2) + dots + b_(n-1) in P. $
  As above, we then have $b_(n-1) in A inter Z = P inter Z$, and so on, until we
  find that $beta in P$. This yields a contradiction, and so no such $A$ can
  exist. This completes the proof.
]

Combining this theorem with the results of the preceding section, we have now
shown:
#enum(
  numbering: "(i)",
  [$R$ is a noetherian ring; that is, the ideals of $R$ satisfy the A.C.C.],
  [Every prime ideal in $R$ is maximal.#footnote(numbering: _ => "†")[
      In accordance with Definition~@def:prime-ideal, the term “prime ideal”
      will always mean “non-zero prime ideal” throughout this chapter.
    ]],
  [$R$ is integrally closed in its quotient field $K$; that is, if $r in K$ is
    such that $R[r]$ is a finitely generated $R$-module, then $r in R$.],
)

#definition[
  A _Dedekind domain_ is an integral domain $R$ satisfying conditions (i)
  through (iii).
  #idx("Dedekind domain")
]<def:dedekind-domain>

For the remainder of this section, let $R$ denote a Dedekind domain with
quotient field $K$. Since $R$ is noetherian, the ideals in $R$ satisfy the
A.C.C. and are finitely generated $R$-modules, a fact which we shall use
repeatedly. By a _proper ideal_ we shall mean here a (non-zero) ideal properly
contained in $R$. In this section we shall show that “classical ideal theory” is
valid for $R$; that is, every proper #source(121)ideal is uniquely expressible
as a product of prime ideals. #idx("Proper ideal")#idx("Ideals", "proper")

#definition[
  The _sum_ $A + B$ of two fractional ideals $A$, $B$ is given by
  $ A + B = {alpha + beta: alpha in A, beta in B}. $
  The _product_ $A B$ is given by
  $ A B = {sum alpha_i beta_i: alpha_i in A, beta_i in B} $
  and consists of all finite sums of products of elements of $A$ by those in
  $B$. The sum and product of fractional ideals are again fractional ideals.
  Addition (and multiplication) of ideals is commutative and associative. #idx(
    "Sum of ideals",
  )#idx("Ideals", "sum of") #idx("Product of ideals")#idx(
    "Ideals",
    "product of",
  )
]<def:ideal-sum-product>

#lemma[
  Every integral ideal contains a product of prime ideals.
]<lem:ideal-contains-prime-product>

#proof[
  Consider the set $S$ of integral ideals for which this statement is false. If
  $S$ were non-empty, then, since $R$ is noetherian, $S$ would contain a maximal
  element $A$. Obviously $A$ is a proper ideal which is not prime, and every
  integral ideal properly containing $A$ must contain a product of prime ideals.
  Since $A$ is not prime, there exist $alpha, beta in R$ such that
  $alpha, beta in.not A$ but $alpha beta in A$. The ideals $A + alpha R$,
  $A + beta R$ both properly contain $A$ and hence contain products of prime
  ideals. However,
  $
    (A + alpha R)(A + beta R) subset
    A dot A + alpha A + beta A + alpha beta R subset A,
  $
  so $A$ also contains a product of prime ideals. This is a contradiction, and
  therefore $S$ is empty. This proves @lem:ideal-contains-prime-product.
]

#definition[
  For an integral ideal $A$, define
  $ A^(-1) = {alpha in K: alpha A subset R}. $
  #idx("Inverse ideal")#idx("Ideals", "inverse")
]<def:inverse-ideal>

If $x in A$, $x != 0$, then $alpha x in R$ implies $alpha in R x^(-1)$.
Therefore $A^(-1)$ is an $R$-submodule of the finitely generated $R$-module
$R x^(-1)$, and $A^(-1)$ is also a finitely generated $R$-module. Thus $A^(-1)$
is a fractional ideal, and clearly $A^(-1) supset R$. Furthermore, $R^(-1) = R$,
since, if $alpha in K$ is such that $alpha R subset R$, then $alpha dot 1 in R$.
We note also that $A supset B$ implies $A^(-1) subset B^(-1)$.

#lemma[
  If $A$ is a proper ideal, then $A^(-1)$ properly contains $R$.
]<lem:proper-ideal-inverse-larger>

#proof[
  By hypothesis, $A$ is an ideal properly contained in $R$, and obviously
  $A^(-1) supset R$. We must show that this latter inclusion is proper. Choose
  $alpha in A$, $alpha != 0$; by Lemma~@lem:ideal-contains-prime-product we can
  find prime #source(122)ideals $P_1, dots, P_n$ such that
  $ P_1 dots P_n subset alpha R subset A. $
  Choose such a set of prime ideals with minimal possible $n$. Since $A != R$,
  the fact that the ideals of $R$ satisfy the A.C.C. implies that $A$ is
  contained in some maximal ideal $P$. Thus
  $ P_1 dots P_n subset P. $
  If no $P_i = P$, each $P_i$ contains an element $alpha_i in.not P$, and
  $alpha_1 dots alpha_n in P$, which is impossible. Therefore $P$ coincides with
  some $P_i$, say $P = P_1$. We now have
  $ P P_2 dots P_n subset alpha R subset A subset P. $

  By the minimality of $n$, we know that $P_2 dots P_n subset.not alpha R$.
  Choose $beta in P_2 dots P_n$ such that $beta in.not alpha R$, and set
  $lambda = alpha^(-1) beta$. Then $lambda in.not R$, and we have
  $
    lambda A = alpha^(-1) beta A subset alpha^(-1) beta P
    subset alpha^(-1) P P_2 dots P_n subset R,
  $
  so $lambda in A^(-1)$.
]

#lemma[
  If $A$ is an integral ideal, then $A^(-1) A = R$.
]<lem:ideal-inverse-product>

#proof[
  Set $B = A^(-1) A$; certainly $B$ is an integral ideal. Therefore
  $A A^(-1) B^(-1) = B B^(-1) subset R$, so $A^(-1) B^(-1) subset A^(-1)$. Hence
  for any $beta in B^(-1)$ we have $A^(-1) beta subset A^(-1)$, and so
  $A^(-1) beta^m subset A^(-1)$ for all $m$. But then $A^(-1)[beta]$ is an
  $R$-submodule of $A^(-1)$ and is therefore finitely generated. However
  $R[beta]$, being a submodule of $A^(-1)[beta]$, is also finitely generated.
  Because $R$ is integrally closed, it follows that $beta in R$. This shows that
  $B^(-1) subset R$, and consequently $B^(-1) = R$. Using
  Lemma~@lem:proper-ideal-inverse-larger, we have $B = R$ as required.
]

#theorem[
  #footnote(numbering: _ => "†")[The reader should convince himself that any
    integral domain for which this theorem holds must be a Dedekind domain.]
  Every proper ideal $A$ is a product of prime ideals. If
  $A = X_1 dots X_k = Y_1 dots Y_m$ are two expressions for $A$ as a product of
  prime ideals, then $k = m$, and the ${X_i}$ are a rearrangement of the
  ${Y_j}$.
]<th:dedekind-prime-factorization>

#proof[
  By Lemma~@lem:ideal-contains-prime-product, $A$ contains a product of prime
  ideals,
  $ P_1 dots P_n subset A. $
  Choose a maximal ideal $P$ such that $A subset P$. As in the proof of
  Lemma~@lem:proper-ideal-inverse-larger, $P$ coincides with some $P_i$, say
  $P = P_1$. Then
  $ P^(-1) dot P P_2 dots P_n = P_2 dots P_n subset P^(-1) A subset R. $
  #source(123)Suppose we have shown that an integral ideal which contains a
  product of fewer than $n$ prime ideals is expressible as a product of prime
  ideals (a fact which is trivially true for $n = 2$ because prime ideals are
  maximal). We then deduce that
  $ P^(-1) A = Q_1 dots Q_r, quad Q_j "prime", $
  whence
  $ A = P P^(-1) A = P Q_1 dots Q_r. $
  The principle of mathematical induction completes the first part of the proof.

  To prove uniqueness of the factorization, we establish a slightly more general
  result.
]

#lemma[
  Let $P_1 dots P_n subset Q_1 dots Q_m$ where the ${P_i}$ and ${Q_j}$ are prime
  ideals. Then $m <= n$, and the ${Q_j}$ are a rearrangement of a subset of the
  ${P_i}$.
]<lem:prime-product-containment>

#proof[
  We have $P_1 dots P_n subset Q_1 dots Q_m subset Q_1$ whence, as in
  Lemma~@lem:proper-ideal-inverse-larger, $Q_1$ must equal some $P_i$, say
  $Q_1 = P_1$. Then
  $ P_1^(-1) dot P_1 dots P_n subset Q_1^(-1) Q_1 dots Q_m, $
  so $P_2 dots P_n subset Q_2 dots Q_m$, and so on.
]

#corollary[
  If $A$ and $B$ are integral ideals, then $A subset B$ if and only if there
  exists an integral ideal $C$ such that $A = B C$.
]<cor:ideal-containment-divisibility>

Now let $A$ be an ideal in $K$. Since $A$ is a finitely generated $R$-module, we
may write $A = R alpha_1 + dots + R alpha_n$, $alpha_i in A$. Choose $beta in R$
such that $beta alpha_1, dots,
beta alpha_n$ all lie in $R$; this is possible since $K$ is the quotient field
of $R$. We then have $beta A subset R$, and we may express $beta A$ as a product
of prime ideals#footnote(numbering: _ => "†")[
  If it happens that $beta A = R$, set $n = 0$, and interpret a vacuous product
  of prime ideals as being equal to $R$.
]
$ beta A = P_1 dots P_n. $
If $beta R = Q_1 dots Q_m$ with the ${Q_i}$ prime ideals, we have
$ A = beta^(-1) P_1 dots P_n = P_1 dots P_n Q_1^(-1) dots Q_m^(-1). $
Hence every fractional ideal can be expressed as a product of prime ideals and
inverses of prime ideals. Furthermore, if we define $A^(-1)$ [as in
Definition~@def:inverse-ideal] for any ideal, whether integral or not, we find
at once that $A^(-1) = P_1^(-1) dots P_n^(-1) Q_1 dots Q_m$. Finally, the
expression of $A$ in the form $A = P_1 dots P_n Q_1^(-1) dots Q_m^(-1)$, where
the ${P_i}$ and the #source(124)${Q_j}$ are disjoint sets of prime ideals, is
unique up to the order of occurrence of the factors. We have proved

#theorem[
  Under the product operation the ideals in $K$ form an abelian multiplicative
  group with identity element $R$, and in which the inverse of $A$ is given by
  $A^(-1) = {alpha in K: alpha A subset R}$.
]<th:fractional-ideals-group>

The next result shows the striking similarity between prime factorization of
ideals and prime factorization of rational integers.

#theorem[
  Let $A$, $B$ be integral ideals, and let
  $
    A = P_1^(a_1) dots P_n^(a_n), quad B = P_1^(b_1) dots P_n^(b_n),
    quad a_i, b_i in Z, a_i, b_i >= 0.
  $
  where the ${P_i}$ are distinct prime ideals, and $P_i^0$ is taken to be $R$.
  Then
  $
    A + B = product_(i=1)^n P_i^(min(a_i, b_i)), quad
    A inter B = product_(i=1)^n P_i^(max(a_i, b_i)).
  $
]<th:ideal-sum-intersection-factors>

#proof[
  The ideal $A + B$ is the smallest ideal containing both $A$ and $B$, and hence
  by @cor:ideal-containment-divisibility it is the smallest ideal which is an
  integral ideal divisor of both $A$ and $B$. This fact, combined with
  Theorem~@th:dedekind-prime-factorization, proves the first assertion. A
  similar argument proves the formula for $A inter B$.
]

As a corollary we have $A B = (A + B)(A inter B)$.

#definition[
  Two integral ideals $A$ and $B$ are _relatively prime_ if $A + B = R$. The
  integral ideals ${A_1, dots, A_n}$ are _pairwise relatively prime_ if
  $A_i + A_j = R$, $i != j$. #idx("Relatively prime")#idx(
    "Pairwise relatively prime",
  )
  #idx("Pairwise relatively prime integral ideals")
]<def:relatively-prime-ideals>

Another immediate consequence of @th:ideal-sum-intersection-factors is

#claim[
  Two integral ideals $A$ and $B$ are relatively prime if and only if they have
  no common prime factor. Further, if $A + B = R$, then $A B = A inter B$.
]<prop:coprime-ideal-product-intersection>

From @prop:coprime-ideal-product-intersection we obtain at once

#claim[
  The integral ideals $A_1, dots, A_n$ are pairwise relatively prime if and only
  if
  $ A_i + product_(j != i) A_j = R, quad 1 <= i <= n. $
]<prop:pairwise-coprime-complement-product>

#theorem(title: emph[Chinese Remainder Theorem])[
  Let ${A_1, dots, A_n}$ be a set of pairwise relatively prime integral ideals,
  and let ${alpha_1, dots, alpha_n}$ be an arbitrary set of elements in $R$.
  Then there exists an element $alpha in R$ such that #source(125)$
    alpha ≡ alpha_i quad (mod A_i), quad 1 <= i <= n.
    #footnote(numbering: _ => "†")[We use the congruence notation
      $a ≡ b quad (mod A)$ for the statement that $a - b in A$.]
  $
  The element $alpha$ is uniquely determined mod $A_1 dots A_n$.
  #idx("Chinese remainder theorem")
]<th:ideal-chinese-remainder>

#proof[
  By @prop:pairwise-coprime-complement-product there exist elements
  ${beta_i} in A_i$, ${beta'_i} in product_(j != i) A_j$, such that
  $beta_i + beta'_i = 1$, $1 <= i <= n$. Set
  $ alpha = beta'_1 alpha_1 + dots + beta'_n alpha_n; $
  then $alpha ≡ beta'_i alpha_i (mod A_i)$. Since $beta_i + beta'_i = 1$, we
  have $beta'_i ≡ 1 (mod A_i)$. Combining these results, we have
  $alpha ≡ alpha_i (mod A_i)$ as required. Now suppose $alpha'$ is another
  solution of the congruences; then
  $ alpha - alpha' in A_1 inter dots inter A_n = A_1 dots A_n, $
  by @prop:pairwise-coprime-complement-product and
  @prop:coprime-ideal-product-intersection.
]

#corollary[
  Let ${A_1, dots, A_n}$ satisfy the hypotheses of @th:ideal-chinese-remainder.
  Then there exists a ring isomorphism
  $ R slash (A_1 dots A_n) ≅ R slash A_1 ∔ dots ∔ R slash A_n. $
]<cor:ideal-chinese-remainder-rings>

#proof[
  Define a ring homomorphism by
  $
    phi: alpha -> (phi_1 lr((alpha)), dots, phi_n lr((alpha))),
    quad alpha in R,
  $
  where $phi_i$ is the natural homomorphism of $R -> R slash A_i$,
  $1 <= i <= n$. The kernel of this map is $A_1 inter dots inter A_n$, which is
  equal to $A_1 dots A_n$ by @prop:coprime-ideal-product-intersection. The
  mapping is onto by @th:ideal-chinese-remainder. This completes the proof of
  the corollary.
]

We conclude this section with several interesting results which will be needed
later.

#theorem[
  Let $A$, $B$ be integral ideals. Then there exists an integral ideal $C$ which
  is relatively prime to $B$ such that $A C$ is a principal ideal.
  #idx("Principal ideal")
]<th:ideal-coprime-principal-multiple>

#proof[
  (See Hecke [@bib:Hecke1923], p. 97.) Let us set
  $
    A = P_1^(a_1) dots P_n^(a_n), quad B = P_1^(b_1) dots P_n^(b_n),
    quad a_i >= 0, b_i >= 0,
  $
  where $P_1, dots, P_n$ are distinct primes. Choose $alpha_i in P_i^(a_i)$ such
  that $alpha_i in.not P_i^(a_i+1)$. By Theorem~@th:ideal-chinese-remainder we
  can find $alpha in R$ such that
  $ alpha ≡ alpha_i quad (mod P_i^(a_i+1)), quad 1 <= i <= n. $
  Then $alpha in P_i^(a_i)$, $alpha in.not P_i^(a_i+1)$, $1 <= i <= n$.
  Therefore $alpha$ lies in the intersection of the ideals
  $P_1^(a_1), dots, P_n^(a_n)$, and thus $alpha in A$. Further, we #source(
    126,
  )have, from Theorem~@th:ideal-sum-intersection-factors,
  $ alpha R + A B = A. $<eq:principal-plus-ideal-product>
  Since $alpha R subset A$, there exists by @cor:ideal-containment-divisibility
  an integral ideal $C$ such that $alpha R = A C$. Substituting in
  @eq:principal-plus-ideal-product, we have
  $ A C + A B = A, $
  and multiplying by $A^(-1)$ yields $C + B = R$. This completes the proof of
  the theorem.
]

#corollary[
  Let $A$ be an integral ideal. Then there exist elements $rho$, $sigma$ in $R$
  such that $A = rho R + sigma R$.
]<cor:ideal-two-generators>

#proof[
  Let $rho$ be any non-zero element of $A$, and choose an integral ideal $B$
  relatively prime to $rho R$ such that $A B$ is principal, say $A B = sigma R$.
  Then
  $ rho R + sigma R = rho R + A B subset A. $
  On the other hand, we may write $1 = beta + rho alpha$, $beta in B$,
  $alpha in R$ since $B + rho R = R$. Therefore, for each $a in A$, we have
  $ a = a rho alpha + a beta in rho R + A B, $
  and thus $A subset rho R + sigma R$. This completes the proof.
]

#corollary[
  Let ${P_1, dots, P_n}$ be any set of distinct prime ideals and
  ${a_1, dots, a_n}$ a set of non-negative integers. Then there exists
  $alpha in R$ and an integral ideal $B$ prime to every $P_i$ such that
  $alpha R = P_1^(a_1) dots P_n^(a_n) B$.
]<cor:prescribed-prime-ideal-exponents>

#corollary[
  Let $A$, $B$ be integral ideals. Then the additive groups $R slash A$ and
  $B slash A B$ are isomorphic.
]<cor:ideal-quotient-additive-isomorphism>

#proof[
  By Theorem~@th:ideal-coprime-principal-multiple we may find an integral ideal
  $C$ prime to $A$ such that $B C$ is a principal ideal, say $B C = rho R$. Then
  $ phi: alpha -> rho alpha + A B, quad alpha in R, $
  is a group homomorphism of $R$ onto $B slash A B$, since
  $ rho R + A B = C B + A B = (C + A) B = R B = B. $
  It remains to determine the kernel of $phi$. Let $rho alpha in A B$. Then
  $rho alpha C subset A B C = rho A$, and we have $alpha C subset A$. Because
  $A + C = R$, however, it follows that $alpha_0 + r = 1$ for some
  $alpha_0 in A$, $r in C$. Then
  $ alpha = alpha alpha_0 + alpha r in A. $
  Conversely, $alpha in A$ implies $phi(alpha) = rho alpha + A B = A B$. Thus
  the kernel #source(127)of $phi$ is $A$, and
  Corollary~@cor:ideal-quotient-additive-isomorphism is proved.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

$R$ denotes a Dedekind domain throughout, with quotient field $K$.

#exercise[
  Prove that a fractional ideal can be expressed as a product of prime ideals
  and their inverses in only one way. In other words, if
  $
    P_1 dots P_m Q_1^(-1) dots Q_n^(-1)
    = A_1 dots A_r B_1^(-1) dots B_s^(-1),
  $
  all denoting prime ideals, and if no $Q_i$ is a $P_j$ and if no $B_i$ is an
  $A_j$, then the ${P_i}$ are a rearrangement of the ${A_j}$, the ${Q_i}$ of the
  ${B_j}$.
]<exc:fractional-factorization-uniqueness>

#exercise[
  If $A$, $B$, $C$ are integral ideals such that $A$ is relatively prime to both
  $B$ and $C$, then $A$ is relatively prime to $B C$. (Prove directly from the
  definition without using factorization into prime ideals.)
]<exc:coprime-ideal-product-direct>

#exercise[
  If ${A_1, dots, A_n}$ is a set of pairwise relatively prime ideals and if we
  set $B_i = product_(j != i) A_j$, then $B_1 + dots + B_n = R$.
]<exc:complement-products-generate-ring>

#exercise[
  If $A$, $B$ are relatively prime integral ideals, show that $A^2$ and $B^2$
  are also relatively prime, without using factorization into prime ideals.
]<exc:coprime-ideal-squares>

#exercise[
  Let $A$ be an ideal in $K$. Prove that ${alpha in K: alpha A subset A} = R$.
]<exc:ideal-multiplier-ring>

#exercise[
  Show that the statement in Corollary~@cor:prescribed-prime-ideal-exponents is
  valid even when some of the integers ${a_1, dots, a_n}$ are negative, provided
  that we change the assertion from “$alpha in R$” to “$alpha in K$.”
]<exc:prescribed-negative-ideal-exponents>

#exercise[
  Using the result of Problem~@exc:prescribed-negative-ideal-exponents, show
  that Corollary~@cor:ideal-quotient-additive-isomorphism of
  Theorem~@th:ideal-coprime-principal-multiple holds even when the ideal $B$ is
  fractional.
]<exc:fractional-ideal-quotient-isomorphism>

#exercise[
  Prove that if $A$ is an integral ideal in $R$, then $R slash A$ satisfies the
  D.C.C. for ideals.
]<exc:ideal-quotient-artinian>
