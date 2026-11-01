#import "main-defs.typ": *
#import "statements.typ": *

== Cyclotomic Fields <sec:cyclotomic-fields>

Let $K$ be a field of characteristic $p$ where $p >= 0$, and let $X$ denote an
indeterminate over $K$. The splitting field of the polynomial $X^n - 1$ over $K$
is then uniquely determined (up to $K$-isomorphism). We call this splitting
field the _cyclotomic field of order n_ over $K$ and denote it by
$K(root(n, 1))$. Since $K(root(n, 1))$ is obtained from $K$ by adjoining all
roots of $X^n = 1$, it is clearly a normal finite algebraic extension of $K$.
Our ultimate objective is to determine explicitly the algebraic integers in
$Q(root(n, 1))$.
#idx("Cyclotomic fields")

Suppose for the moment that $p != 0$, and write $n = p^a m$ where
$p divides.not m$. Then we have
$ X^n - 1 = (X^m - 1)^(p^a), $
which shows that
$ K(root(n, 1)) = K(root(m, 1)). $
Hence, in our discussion of cyclotomic fields of order $n$, we may #source(
  148,
)restrict our attention to the case where $p divides.not n$.

Now let $L = K(root(n, 1))$ where $p divides.not n$ (if $p != 0$). Then
$X^n - 1$ has no multiple zeros in any extension field of $K$, and so $L$
contains precisely $n$ distinct $n$th roots of 1, say, $omega_1, dots, omega_n$.
We then have
$ X^n - 1 = product_(i=1)^n (X - omega_i). $
Call $omega in L$ a _primitive nth root of 1_ if $omega^n = 1$ but
$omega^k != 1$ for $0 < k < n$. The geometrical representation of roots of unity
shows the existence of primitive $n$th roots of 1 when $K$ is the field of
rational numbers. The proof of their existence in the general case, however, is
more complicated and depends on some number-theoretic results which we shall
derive.
#idx("Primitive nth root of 1")

We begin by defining the Möbius $mu$-function on the positive rational integers.
Let $p_1, dots, p_r$ denote primes, and set
$
  mu(1) = 1, quad mu(p_1 dots p_r) = cases(
    (-1)^r quad "if the" {p_i} "are distinct primes"\,,
    0 quad "otherwise".,
  )
$
It is easily verified (Exercise~@exc:mobius-function-identities) that
$mu(a b) = mu(a) mu(b)$ if $(a, b) = 1$, and
$
  sum_(d divides n) mu(d) = cases(1 quad n = 1, 0 quad n > 1.).
$<eq:mobius-divisor-sum>
#idx("Mobius μ-function")

Starting with a function $f$, we define its “Möbius transform” $g$ by
$
  g(n) = sum_(d divides n) mu(n/d) f(d)
  = sum_(d divides n) mu(d) f(n/d).
$<eq:mobius-transform>
Then we have
$
  sum_(n divides t) g(n) = sum_(n divides t) sum_(d divides n) mu(n/d) f(d)
  = sum_(d divides t) {sum_n mu(n/d)} f(d),
$
where, in the sum in braces, $n$ ranges over all divisors of $t$ which are
multiples of $d$. In that case, $n slash d$ ranges over all divisors of
$t slash d$ so that, by @eq:mobius-divisor-sum, the sum in braces vanishes
except when $d = t$, in which case it is 1. Therefore we have shown that
$ f(t) = sum_(n divides t) g(n). $<eq:mobius-transform-inverse>
Formulas~@eq:mobius-transform and @eq:mobius-transform-inverse are the Möbius
inversion formulas. The latter formula expresses $f$ in terms of its Möbius
transform. Conversely, from @eq:mobius-transform-inverse, it is easy to deduce
that $g$ is given by @eq:mobius-transform. #idx("Mobius transform")#idx(
  "Mobius inversion formulas",
)

#source(149)In particular, let $phi$ be the Euler function. Then, by definition,
$phi(n)$ is the number of positive integers less than or equal to $n$ which are
relatively prime to $n$. Using the fact that $phi(a b) = phi(a) phi(b)$ when
$(a, b) = 1$, which is a consequence of @th:ideal-chinese-remainder, one obtains
the well-known formula
$
  phi(n) = n product_(p divides n) (1 - 1/p)
  = n sum_(d divides n) mu(d)/d = sum_(d divides n) mu(d) dot n/d
$
where the first product is taken over the distinct primes dividing $n$. Thus,
$phi$ is the Möbius transform of the identity function. Formula
@eq:mobius-transform-inverse then yields
$ t = sum_(n divides t) phi(n). $<eq:euler-divisor-sum>

#theorem[
  Let $L = K(root(n, 1))$ where $char(K) divides.not n$. Then $L$ contains
  precisely $phi(n)$ primitive $n$th roots of 1.
]<th:primitive-roots-count>

#proof[
  The result is trivial for $n = 1$. Let $n > 1$, and suppose the result holds
  for $K(root(d, 1))$ where $d$ is any proper divisor of $n$. Each $n$th root of
  1 in $L$ is a primitive $d$th root of 1 for some divisor $d$ of $n$. Of the
  $n$ $n$th roots, only those are primitive $n$th roots which are not primitive
  $d$th roots for some proper divisor $d$ of $n$. Hence, using the induction
  hypothesis, $L$ contains
  $ n - sum_(d divides n, d != n) phi(d) $
  primitive $n$th roots of 1. By @eq:euler-divisor-sum, this number is exactly
  $phi(n)$, and Theorem~@th:primitive-roots-count is proved.
]

Let us define the _cyclotomic polynomial of order d_ as
$ Phi_d lr((X)) = product_omega (X - omega) $
where $omega$ ranges over all primitive $d$th roots of 1 in $K(root(d, 1))$. By
the above reasoning, we see that $Phi_d lr((X))$ is of degree $phi(d)$ and that
$ X^n - 1 = product_(d divides n) Phi_d lr((X)). $
From the Möbius inversion formula (written multiplicatively), we then have
$
  Phi_n lr((X)) = product_(d divides n) (X^d - 1)^(mu(n slash d)).
$<eq:cyclotomic-mobius-product>
#idx("Cyclotomic polynomial")#idx("Order of cyclotomic polynomial")

#source(150)Hence each $Phi_n lr((X))$ can be calculated by working in the ring
$K[X]$. The polynomials $Phi_n lr((X))$ need not be irreducible in $K[X]$. For
example, let $K$ be the finite field with seven elements. Then, by
formula~@eq:cyclotomic-mobius-product, we obtain
$
  Phi_3(X) = (X - 1)^(mu(3)) (X^3 - 1)^(mu(1))
  = X^2 + X + 1 = (X - 2)(X + 3).
$
If $omega$ denotes a specific primitive $n$th root of 1 over $K$, then
$omega, omega^2, dots, omega^n$ are all the $n$th roots in $K(root(n, 1))$, and
so we have
$ X^n - 1 = product_(k=1)^n (X - omega^k). $
Furthermore, $omega^k$ is a primitive $n$th root of 1 if and only if
$(k, n) = 1$. Hence, as $k$ ranges over all positive integers less than or equal
to $n$ and relatively prime to $n$, $omega^k$ ranges over all primitive $n$th
roots of 1. Thus
$ Phi_n lr((X)) = product_(1 <= k <= n, (k,n) = 1) (X - omega^k). $
This shows that
$ K(root(n, 1)) = K(omega), quad (K(root(n, 1)): K) <= phi(n). $
We are now going to restrict ourselves to algebraic number fields and shall
begin with a calculation involving the cyclotomic polynomial
$ Phi_(p^n) lr((X)), quad p "prime", n > 0. $
Set $M = phi(p^n)$, and let $zeta_1, dots, zeta_M$ be the primitive $p^n$th
roots of 1 over $Q$. By the above we have
$
  Phi_(p^n) lr((X)) = product_(i=1)^M (X - zeta_i).
$<eq:prime-power-cyclotomic-roots>
But by @eq:cyclotomic-mobius-product
$
  Phi_(p^n) lr((X)) = (X^(p^n) - 1) slash (X^(p^(n-1)) - 1)
$<eq:prime-power-cyclotomic-quotient>
$ = sum_(r=0)^(p-1) X^(r dot p^(n-1)), $<eq:prime-power-cyclotomic-sum>
so that (setting $X = 1$)
$ p = product_(i=1)^M (1 - zeta_i). $<eq:prime-cyclotomic-value-one>

#source(151)To simplify the notation, set $zeta_1 = zeta$, a fixed primitive
$p^n$th root of 1 over $Q$, and let $i$ be any index between 1 and $M$. On the
one hand, $zeta_i$ is a power of $zeta$ so that
$ (1 - zeta_i) slash (1 - zeta) in Z[zeta], $
whereas, on the other hand, $zeta$ is a power of $zeta_i$ so that
$ (1 - zeta) slash (1 - zeta_i) in Z[zeta_i] = Z[zeta]. $
Thus
$ 1 - zeta_i = epsilon_i (1 - zeta), quad 1 <= i <= M, $
where each $epsilon_i$ is a unit in $Z[zeta]$. Substitution in
@eq:prime-cyclotomic-value-one then yields
$ p = (1 - zeta)^M dot ("unit in" Z[zeta]). $<eq:prime-cyclotomic-uniformizer>
We shall use this result presently.

Next we deduce from @eq:prime-power-cyclotomic-quotient that, for
$1 <= i <= M$,#footnote(numbering: _ => "†")[
  We use $Phi'$ to denote the derivative of $Phi$.
]
$
  product_(j != i) (zeta_i - zeta_j) = Phi'_(p^n) lr((zeta_i))
  = p^n zeta_i^(-1) slash (zeta_i^(p^(n-1)) - 1).
$
Consequently,
$
  ± product_(1 <= i < j <= M) (zeta_i - zeta_j)^2
  = product_(i=1)^M Phi'_(p^n) lr((zeta_i))
  = p^(n M) product_(i=1)^M zeta_i^(-1) slash
  (zeta_i^(p^(n-1)) - 1).
$
Now (Exercise~@exc:primitive-roots-product)
$ product_(i=1)^M zeta_i = ±1. $
Furthermore, as $zeta_i$ ranges over the $p^(n-1)(p - 1)$ primitive $p^n$th
roots of 1, the expression
$ zeta_i^(p^(n-1)) $
ranges over the primitive $p$th roots of 1, say $lambda_1, dots,
lambda_(p-1)$, each $lambda_k$ occurring $p^(n-1)$ times. Therefore,
$
  product_(i=1)^M (zeta_i^(p^(n-1)) - 1)
  = {product_(k=1)^(p-1) (lambda_k - 1)}^(p^(n-1)).
$
We have, however, from @eq:prime-cyclotomic-value-one (with $n = 1$)
$ p = ± product_(k=1)^(p-1) (lambda_k - 1), $
#source(152)which proves that
$
  product_(1 <= i < j <= M) (zeta_i - zeta_j)^2
  = ±p^(n M - p^(n-1)).
$<eq:prime-power-cyclotomic-discriminant>
We shall use this result in establishing the main theorem of this section.

#theorem[
  For each $N$, the cyclotomic polynomial $Phi_N lr((X))$ is irreducible over
  $Q$. If $theta$ is a primitive $N$th root of 1 over $Q$, then
  $(Q(theta): Q) = phi(N)$, and $Z[theta] = op("alg. int."){Q(theta)}$.
]<th:cyclotomic-integers>

#proof[
  Use induction on the number of distinct prime divisors of $N$, remarking first
  that the result is trivial when $N = 1$. suppose next that $N = p^n$, $p$
  prime, $n > 0$, and let $zeta$ be a primitive $p^n$th root of 1 over $Q$. Then
  $Q(zeta)$ is normal over $Q$, and
  $ (Q(zeta): Q) <= M = phi(p^n). $
  But @eq:prime-cyclotomic-uniformizer states that
  $ p = (1 - zeta)^M dot "unit in" Z[zeta], $
  so that by @prop:ramification-power-degree-bound we have
  $ M <= (Q(zeta): Q). $
  Together these show that $(Q(zeta): Q) = M$ and thus that $Phi_(p^n) lr((X))$
  is irreducible over $Q$. [The irreducibility of $Phi_p lr((X))$ is an easy
  consequence of the Eisenstein criterion; the difficulty comes in the case
  $n > 1$.]
  #idx("Eisenstein criterion")

  Now let $R = op("alg. int."){Q(zeta)}$. By
  @prop:discriminant-clears-denominators we conclude that
  $ {product_(1 <= i < j <= M) (zeta_i - zeta_j)^2} dot R subset Z[zeta], $
  and so, if we set $b = n M - p^(n-1)$ and use
  @eq:prime-power-cyclotomic-discriminant, we obtain
  $ p^b R subset Z[zeta]. $<eq:prime-power-integers-denominators>
  We are trying to show that indeed $R = Z[zeta]$. From
  @eq:prime-cyclotomic-uniformizer, we may write
  $ p R = {(1 - zeta) R}^M $
  so that by taking norms we have
  $ p^M = {"norm" (1 - zeta) R}^M, $
  which shows that
  $ "norm" (1 - zeta) R = p. $
  #source(153)Therefore $(1 - zeta) R$ is a prime ideal in $R$; let $nu$ be the
  “additive valuation” associated with this prime ideal. Then the above implies
  at once that
  $
    nu(1 - zeta) = 1, quad nu(p) = M,
    quad nu(a) ≡ 0 quad (mod M) quad "for all" a in Z, a != 0.
  $
  The case $alpha = 0$ is immediate, so assume $alpha != 0$. By
  @eq:prime-power-integers-denominators each $alpha in R$ may be expressed as
  $ alpha = p^(-b) sum_(j=0)^(M-1) y_j zeta^j, quad y_j in Z, $
  and thus also as
  $ alpha = p^(-b) sum_(j=0)^(M-1) x_j (1 - zeta)^j, quad x_j in Z. $
  Therefore
  $ -p^b alpha + sum_(j=0)^(M-1) x_j (1 - zeta)^j = 0. $
  However, for $x_j != 0$, we observe that
  $ nu(x_j (1 - zeta)^j) = j + nu(x_j) ≡ j quad (mod M), $
  and so the values
  $ {nu(x_j (1 - zeta)^j): 0 <= j <= M - 1, x_j != 0} $
  are all distinct. It follows at once from
  Exercise~@exc:zero-sum-valuation-minimum that there exists an index $j_0$ such
  that
  $
    nu(p^b alpha) = nu(x_(j_0) (1 - zeta)^(j_0))
    = min_(0 <= j <= M-1) nu(x_j (1 - zeta)^j).
  $
  Therefore we have
  $ M b <= nu(p^b alpha) <= j + nu(x_j), quad 0 <= j <= M - 1. $
  Since $nu(x_j) ≡ 0 (mod M)$ for each non-zero $x_j$, this implies at once that
  $nu(x_j) >= M b$ for each $j$, and hence each $x_j$ is a multiple of $p^b$.
  Therefore $alpha in Z[zeta]$, and so $R = Z[zeta]$.

  The theorem has thus been established for the case where $N$ is a prime power.
  Now let us write
  $ N = p^n t, quad t > 1, p divides.not t, $
  and assume the result known for $t$. In other words, we assume that if $omega$
  is a primitive $t$th root of 1 over $Q$, then
  $ (Q(omega): Q) = phi(t) = h quad ("say"), $
  #source(154)and
  $ op("alg. int."){Q(omega)} = Z[omega] = R quad ("say"). $
  We shall show first that $p R$ is not divisible by the square of any prime
  ideal in $R$. For any $alpha in R$ we may write
  $ alpha = n_0 + n_1 omega + dots + n_(h-1) omega^(h-1), quad n_i in Z. $
  Therefore
  $
    alpha^(p^h) ≡ n_0^(p^h) + n_1^(p^h) omega^(p^h) + dots
    + n_(h-1)^(p^h) omega^((h-1) p^h) quad (mod p R).
  $
  But by the Euler-Fermat theorem,
  $ n^(p^h) ≡ n quad (mod p), quad n in Z, $
  and $p^h ≡ 1 (mod t)$. Since $omega^t = 1$, this latter congruence implies
  $omega^(p^h) = omega$, and thus
  $ alpha^(p^h) ≡ alpha quad (mod p R). $<eq:cyclotomic-frobenius-congruence>

  Now suppose there exists a prime ideal $P$ in $R$ such that $P^2 divides p R$,
  and choose $alpha in R$ so that $nu_P lr((alpha)) = 1$. Then
  @eq:cyclotomic-frobenius-congruence implies
  $ nu_P lr((alpha^(p^h) - alpha)) >= 2, $
  and, since
  $ nu_P lr((alpha^(p^h))) = p^h >= 2, $
  we would have $nu_P lr((alpha)) >= 2$. This is impossible, and shows that
  $p R$ is not divisible by the square of any prime ideal of $R$.

  Let $P$ be any prime ideal of $R$ which divides $p R$; we have just shown that
  $nu_P lr((p)) = 1$. Let $zeta$ denote a primitive $p^n$th root of 1 over $Q$,
  and set $M = phi(p^n)$. Then, on the one hand,
  $ (Q(omega)(zeta): Q(omega)) <= M, $
  although, on the other hand, using @eq:prime-cyclotomic-uniformizer and
  @prop:ramification-power-degree-bound,
  $ (Q(omega)(zeta): Q(omega)) >= M. $
  This shows that
  $ (Q(omega)(zeta): Q(omega)) = M, $
  and thus #source(155)$
    (Q(omega)(zeta): Q) = M dot h = phi(p^n) phi(t) = phi(N).
  $
  However, $theta = omega zeta$ is clearly a primitive $N$th root of 1, and
  $Q(omega)(zeta) = Q(theta)$, so we have shown that $(Q(theta): Q) = phi(N)$.
  This proves that $Phi_N lr((X))$ is irreducible over $Q$. The above also shows
  that $Phi_(p^n) lr((X))$ is irreducible over $Q(omega)$.

  Finally, let $R' = op("alg. int."){Q(theta)}$. Each $alpha in R'$ is
  expressible as
  $ alpha = sum_(i=0)^(M-1) x_i zeta^i, quad x_i in Q(omega). $
  The argument which proved @prop:discriminant-clears-denominators then shows
  that
  $ p^b R' subset Z[omega][zeta] = Z[theta] $
  where again $b = n M - p^(n-1)$. However, if $q$ is any prime divisor of $t$,
  an analogous argument shows
  $ q^c R' subset Z[theta] $
  for some positive integer $c$. Since $p^b$ and $q^c$ are relatively prime, we
  conclude that $R' subset Z[theta]$. Hence $R' = Z[theta]$, and the theorem is
  proved.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  If $mu$ is the Möbius $mu$-function, prove that $mu(a b) = mu(a) mu(b)$ if
  $(a, b) = 1$, and verify Formula~@eq:mobius-divisor-sum.
]<exc:mobius-function-identities>

#exercise[
  Show that formula~@eq:mobius-transform-inverse implies @eq:mobius-transform.
]<exc:mobius-inversion-converse>

#exercise[
  If $theta_i$ is a primitive $N_i$th root of 1, $1 <= i <= k$, where
  ${N_1, dots, N_k}$ are pairwise relatively prime, show that
  $theta_1 dots theta_k$ is a primitive $(N_1 dots N_k)$-th root of 1.
]<exc:coprime-roots-product>

#exercise[
  Give an example of a field $K$ of characteristic 0 such that $Phi_3(X)$ is
  reducible over $K[X]$.
]<exc:cyclotomic-reducibility-characteristic-zero>

#exercise[
  Compute the product of the primitive $N$th roots of 1.
]<exc:primitive-roots-product>

#exercise[
  Let $R = op("alg. int."){K}$, and let ${alpha_1, dots, alpha_n}$ be a
  $Z$-basis of $R$. Let ${alpha_i^((j)): j = 1, dots, n}$ denote the conjugates
  of $alpha_i$ in some normal extension of $Q$ which contains $K$. Let
  $D = {det(alpha_i^((j)))}^2$; then $D$ is the _discriminant_ of the field $K$.
  Prove that the value of $D$ is independent of the choice of $Z$-basis of $R$.
  #idx("Discriminant of a field")
]<exc:field-discriminant-independence>

#exercise[
  Let $N = p_1^(a_1) dots p_k^(a_k)$ be the factorization of $N$ into powers of
  distinct primes, and let $theta_i$ be a primitive $p_i^(a_i)$th root of 1. As
  each exponent $n_i$ ranges over the set of $phi(p_i^(a_i))$ positive integers
  which are less than $p_i^(a_i)$ and relatively prime to $p_i$, show that
  $theta_1^(n_1) dots
  theta_k^(n_k)$ ranges over all $phi(N)$ distinct primitive $N$th roots of 1.
]<exc:primitive-roots-prime-power-products>

#exercise[
  #source(156)Let $zeta_1, dots, zeta_t$ be roots of unity over $Q$. Prove that
  $ abs(zeta_1 + dots + zeta_t) <= t, $
  with equality if and only if $zeta_1 = dots = zeta_t$. Deduce from this that
  if
  $ omega = zeta_1 + dots + zeta_t $
  and if $abs(omega) < t$, then also $abs(omega^*) < t$, where $omega^*$ is any
  algebraic conjugate of $omega$ relative to $Q$.
]<exc:roots-unity-sum-conjugates>

#exercise[
  Let $K$ be a field of characteristic 0, and let $omega$ be a primitive $n$th
  root of 1 over $K$. Set $G =$ Galois group of $K(omega)$ over $K$. Prove that
  $G$ is isomorphic to a subgroup of $G(n)$, where $G(n)$ is the multiplicative
  group of the residue classes in $Z slash n Z$ which are relatively prime to
  $n$.
]<exc:cyclotomic-galois-unit-subgroup>
