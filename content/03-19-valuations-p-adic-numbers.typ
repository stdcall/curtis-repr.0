#import "main-defs.typ": *
#import "statements.typ": *

== Valuations; $P$-adic Numbers <sec:valuations-p-adic-numbers>

We assume, throughout this section, that $R$ is the ring of all algebraic
integers in an algebraic number field $K$. Let $P$ be a prime ideal in $R$. If
$alpha in K$, $alpha != 0$, we may factor the principal ideal $alpha R$ into a
product of positive and negative powers of prime ideals. Let $nu_P lr((alpha))$
denote the exponent to which $P$ occurs in this factorization; if $P$ does not
occur, set $nu_P lr((alpha)) = 0$. When there is no danger of confusion, we
shall write $nu(alpha)$ instead of $nu_P lr((alpha))$. Let us set
$nu(0) = +infinity$. For $alpha in R$, $alpha != 0$, we may characterize
$nu(alpha)$ by
$ alpha in P^(nu(alpha)), quad alpha in.not P^(nu(alpha)+1). $
We have at once
$
  nu(alpha beta) = nu(alpha) + nu(beta), quad
  nu(alpha slash beta) = nu(alpha) - nu(beta),
$<eq:prime-valuation-product>
where $beta != 0$ in the latter equation. #idx("Valuation")#idx(
  "Valuation",
  "P-adic numbers",
)
#idx("P-adic numbers, valuations")

#source(128)If $A$ is a non-zero ideal in $K$, we similarly define
$nu_P lr((A))$ as the exponent to which $P$ occurs in the factorization of $A$
into powers of prime ideals, and denote it by $nu(A)$ for brevity. Set
$nu(0) = +infinity$. We may observe that $nu(alpha) = nu(alpha R)$ for
$alpha in K$ and that, if $A$, $B$ are ideals such that $A subset B$, then
$A = B C$ for some integral ideal $C$, and so $nu(A) >= nu(B)$. Hence, if $A$ is
any ideal, then $alpha in A$ implies $alpha R subset A$ so that
$nu(alpha) >= nu(A)$. On the other hand, we may find an integral ideal $C$ prime
to $P$ such that $A C = beta R$ is principal; then $beta in A$, and
$nu(beta) = nu(A)$. We have thus shown
$ nu(A) = min_(alpha in A) nu(alpha). $<eq:ideal-valuation-minimum>
We next prove that
$ nu(alpha + beta) >= min(nu(alpha), nu(beta)), $<eq:prime-valuation-sum>
with equality when $nu(alpha) != nu(beta)$. Let $r = min(nu(alpha), nu(beta))$.
Then $P^r$ occurs as a factor of both $alpha R$ and $beta R$ and hence of
$alpha R + beta R$. Since $(alpha + beta) in alpha R + beta R$, this shows that
$nu(alpha + beta) >= nu(alpha R + beta R) >= r$. Furthermore, suppose
$nu(alpha) != nu(beta)$ and, say, $r = nu(alpha) < nu(beta)$. Then
$
  r = nu(alpha) = nu((alpha + beta) - beta)
  >= min(nu(alpha + beta), nu(beta)),
$
whence $nu(alpha + beta) = r$.

#definition[
  A _valuation_ of a field $K$ is a mapping which assigns to each $alpha in K$ a
  non-negative real number $abs(alpha)$ such that
  #enum(
    numbering: "(i)",
    [$abs(alpha) = 0$ if and only if $alpha = 0$.],
    [$abs(alpha beta) = abs(alpha) abs(beta)$.],
    [$abs(alpha + beta) <= abs(alpha) + abs(beta)$.],
  )
  If the valuation satisfies the stronger condition
  #enum(
    numbering: "(i)",
    start: 4,
    [$abs(alpha + beta) <= max(abs(alpha), abs(beta))$,],
  )
  call it _non-Archimedean_. The set of real numbers
  $ {abs(alpha): alpha in K, alpha != 0} $
  is called the _value group_ associated with the valuation. If the value group
  is an infinite cyclic group, we say that the valuation is _discrete_. #idx(
    "Non-Archimedean valuation",
  )#idx("Value group of a valuation")
  #idx("Discrete valuation")
]<def:valuation>

We may define the _P-adic valuation_ of the algebraic number field $K$ by means
of
$ abs(alpha) = {N(P)}^(-nu_P lr((alpha))), quad alpha in K, alpha != 0, $
and $abs(0) = 0$. Here, $N(P) = [R: P]$ is the _norm_ of the prime ideal $P$
(see §@sec:norms-of-ideals-ideal-classes) and is a rational integer greater
than 1. This $P$-adic valuation is then easily seen to be a discrete
non-Archimedean valua#source(129)tion of $K$. (If instead of $N(P)$ we had
chosen a real number $t > 1$ and had set $abs(alpha)' = t^(-nu_P lr((alpha)))$,
the valuation $abs(quad)'$ would have been _equivalent_ to the valuation
$abs(quad)$ in the sense that $abs(alpha)' <= 1$ if and only if
$abs(alpha) <= 1$.) #idx("P-adic valuation", "definition of")#idx(
  "Equivalent valuations",
)

With the $P$-adic valuation is associated a _valuation ring_ $R^*$ defined by
$ R^* = {alpha in K: abs(alpha) <= 1}. $
The elements of $R^*$ are called the _P-adic integers_ in $K$ or the _P-integral
elements_ of $K$. In $R^*$ we single out the ideal
$ P^* = {alpha in K: abs(alpha) < 1}, $
which is obviously a prime ideal in $R^*$. We have $R subset R^*$, and
$P subset P^*$. #idx("Valuation ring")#idx("P-adic integers")
#idx("P-integral elements of a field")

#theorem[
  The ideals $R^*$, $P^*$, $P^(*2)$, $P^(*3)$, $dots$ are the only non-zero
  ideals in $R^*$. Consequently, $P^*$ is a maximal ideal in $R^*$. Further, the
  fields $R^* slash P^*$ and $R slash P$ are isomorphic.
]<th:prime-valuation-ring-ideals>

#proof[
  Let $A^*$ be a non-zero ideal in $R^*$, and let $alpha in A^*$, $alpha != 0$.
  If $abs(beta) <= abs(alpha)$, then $beta slash alpha in R^*$, and so
  $beta = alpha(beta slash alpha) in A^*$. Thus, every ideal in $R^*$ is a
  principal ideal, generated by an element of maximal absolute value. Choose
  $pi in P$ such that $pi in.not P^2$; every ideal in $R^*$ is of the form
  $pi^r R^* = (pi R^*)^r$ for some non-negative integer $r$. Thus
  $P^* = pi R^*$, and $P^*$ is a maximal ideal in $R^*$.

  We now show that $R^* slash P^* ≅ R slash P$. Let $theta: R -> R^* slash P^*$
  be gotten by first mapping $R$ into $R^*$ (by the inclusion map) and then
  mapping $R^*$ onto $R^* slash P^*$ (canonically). If $alpha in R$ is such that
  $theta(alpha) = 0$, then $alpha = pi beta$, $beta in R^*$. Therefore,
  $abs(alpha) = abs(pi) abs(beta) <= abs(pi)$, and so $alpha in P$. This shows
  that the kernel of $theta$ is $P$.

  Finally, we must show that $theta(R) = R^* slash P^*$. If $beta in R^*$, we
  wish to prove the existence of an element $alpha in R$ such that
  $alpha - beta in P^*$. If $beta in P^*$, take $alpha = 0$. Suppose hereafter
  that $beta in.not P^*$. Then $abs(beta) = 1$ so that we may write
  $beta = gamma slash delta$, $gamma, delta in R$, $abs(gamma) = abs(delta)$.
  Therefore $abs(delta gamma^(-1)) = 1$, and by
  @th:ideal-sum-intersection-factors
  $ delta gamma^(-1) R + P supset R. $
  Hence there exist $lambda in R$ and $p in P$ such that
  $
    lambda delta gamma^(-1) + p = 1, quad "or" quad
    lambda delta + p gamma = gamma.
  $
  Therefore
  $
    abs(lambda - beta) = abs(lambda - gamma delta^(-1))
    = abs(lambda delta - gamma) slash abs(delta)
    = abs(p gamma) slash abs(delta) < 1,
  $
  and so we have an element $lambda in R$ such that $lambda - beta in P^*$. This
  com#source(130)pletes the proof.
]

To every $R$-ideal $A$ in $K$ there corresponds an $R^*$-ideal $A^*$ in $K$,
defined by
$ A^* = A R^* = {sum alpha_i beta_i: alpha_i in A, beta_i in R^*}. $
If $A subset R$, then $A^* subset R^*$. Further, it is easily verified that, if
we let $nu_P lr((A))$ denote the exponent to which $P$ occurs in the
factorization of $A$ into powers of prime ideals, then
$ A^* = {P^*}^(nu_P lr((A))) = pi^(nu_P lr((A))) R^* $
where $P^* = P dot R^*$ and $pi$ denotes some element of $P$ for which
$nu_P lr((pi)) = 1$. We often use the following consequence of the above
formula.

_If $A$ and $B$ are $R$-ideals in $K$, then $nu_P lr((A)) = nu_P lr((B))$ if and
only if $A^* = B^*$._

We finally observe (proof omitted) that, if $A$ is any non-zero $R$-ideal in
$K$, then
$ {alpha in K: alpha A^* subset R^*} = A^(-1) R^*. $
As an immediate application of the above concepts, we prove a basic result on
contents of polynomials.

#definition[
  Let $f(x) = a_0 x^n + a_1 x^(n-1) + dots + a_n in K[x]$, and let
  $R = op("alg. int."){K}$. We set
  $ italic("content of") f(x) = a_0 R + a_1 R + dots + a_n R, $
  the ideal generated by the coefficients of $f(x)$. #idx(
    "Content of a polynomial",
  )#idx("Polynomial, content of")
]<def:polynomial-ideal-content>

We are now ready to prove

#theorem[
  Let $f(x)$ and $g(x) in K[x]$. Then
  $
    ("content of" f(x)) ("content of" g(x))
    = "content of" f(x) g(x).
  $<eq:ideal-content-product>
]<th:ideal-content-multiplicative>

#proof[
  Let $P$ be any prime ideal of $R$, and let $R^*$ be the ring of $P$-integral
  elements of $K$. It suffices to prove the above for the ring $R^*$ instead of
  $R$, since this will imply that $P$ occurs to the same exponent on both sides
  of equation~@eq:ideal-content-product. Keeping the earlier notation, we choose
  $pi in P$ so that $pi in.not P^2$, and let $P^* = pi R^*$ be the unique
  maximal ideal in $R^*$. We may write
  $ f(x) = pi^a f_0(x), quad g(x) = pi^b g_0(x), $
  with $f_0(x), g_0(x) in R^*[x]$ such that (relative to $R^*$)
  $ "content of" f_0(x) = "content of" g_0(x) = R^*. $
  #source(131)If bars denote passage to the residue class field $R^* slash P^*$,
  then $overline(f_0(x))$ and $overline(g_0(x))$ are non-zero polynomials over
  $R^* slash P^*$. Hence $overline(f_0(x) g_0(x)) != 0$, so that the content of
  $f_0(x) g_0(x)$ is $R^*$. Therefore (relative to $R^*$),
  $ "content of" f(x) g(x) = pi^(a+b) R^*, $
  which establishes the theorem.
]

Now let $S$ be a finite set of distinct prime ideals ${P_1, dots, P_r}$ of $R$,
and define
$
  R_S = {alpha in K: nu_(P_1) lr((alpha)) >= 0, dots,
    nu_(P_r) lr((alpha)) >= 0}.
$
Then $R_S$ is a subring of $K$, the ring of _S-integral elements_ of $K$, and
clearly $R_S supset R$. It is easily verified that $R_S$ is a principal ideal
ring; in fact, if ${a_1, dots, a_r}$ is any set of integers, then
$
  {beta in K: nu_(P_1) lr((beta)) >= a_1, dots,
    nu_(P_r) lr((beta)) >= a_r}
$
defines an $R_S$-ideal in $K$, and every $R_S$-ideal in $K$ is of this form. If
we choose, for each $i$, $1 <= i <= r$, an element $pi_i in P_i$ such that
$pi_i in.not P_i^2$, $pi_i in.not P_j$ $(j != i)$, the above ideal is given by
$ pi_1^(a_1) dots pi_r^(a_r) R_S. $
The ideal lies in $R_S$ if and only if each $a_i >= 0$. If $A$ is any $R$-ideal
in $K$, there corresponds to it an $R_S$-ideal in $K$ given by
$
  A_S = A R_S = pi_1^(nu_(P_1) lr((A))) dots
  pi_r^(nu_(P_r) lr((A))) R_S.
$
In particular, if $A$, $B$ are $R$-ideals in $K$ and if we let $S$ be the set of
all primes occurring with non-zero exponent in either $A$ or $B$, we have
$ A = B quad "if and only if" quad A R_S = B R_S. $
The proofs of all the above statements are straightforward and will be left to
the exercises.

We shall now discuss briefly the process of completing a field with respect to a
valuation. The most familiar example of this is the manner in which the real
field is obtained from the rational field by use of Cauchy sequences.

Let $K$ be a field with a valuation $abs(quad)$, which may be either Archimedean
or non-Archimedean. A _Cauchy sequence_ is a sequence ${a_n}$ of elements of $K$
such that
$ lim_(m,n -> infinity) abs(a_m - a_n) = 0; $
that is, for each $epsilon > 0$ there exists an integer $N$ such that #source(
  132,
)$ abs(a_m - a_n) < epsilon quad "for" m, n > N. $
On the other hand, we say that the sequence ${a_n}$ _converges_ to $a$ if
$lim_(n -> infinity) abs(a_n - a) = 0$; that is, for each $epsilon > 0$, there
exists an integer $N$ such that
$ abs(a_n - a) < epsilon quad "for" n > N. $
The following are then easy consequences of the definitions:
#enum(
  numbering: "(i)",
  [Every convergent sequence is a Cauchy sequence.],
  [If a subsequence of a Cauchy sequence converges, so does the sequence, and to
    the same limit.],
  [If ${a_n}$ and ${b_n}$ are Cauchy sequences, so are ${a_n + b_n}$,
    ${a_n - b_n}$, ${a_n b_n}$, ${a a_n}$ (where $a in K$).],
  [If ${a_n}$ is a Cauchy sequence which does not converge to 0, then $a_n^(-1)$
    exists from some $n_0$ on. If we form ${a_n^(-1)}$, starting with
    $a_(n_0)^(-1)$ as first term, then ${a_n^(-1)}$ is also a Cauchy sequence.],
)
The converse of (i) need not be true, as is evident from the case where $K$ is
the rational field and $abs(quad)$ the ordinary absolute value. #idx(
  "Cauchy sequence",
)#idx("Convergent sequence")

#definition[
  A field $K$ is _complete with respect to a valuation_ if every Cauchy sequence
  (relative to the valuation) converges to an element of $K$.
  #idx("Complete field with respect to a valuation")
]<def:complete-valued-field>

We now show how to embed $K$ in a field $tilde(K)$ which is complete with
respect to an extension of the valuation from $K$ to $tilde(K)$. If ${a_n}$ is
any Cauchy sequence from $K$, let ${a_n}^*$ denote the collection of all Cauchy
sequences ${b_n}$ from $K$ such that
$ lim_(n -> infinity) abs(a_n - b_n) = 0; $
that is,
$
  {a_n}^* = "set of all Cauchy sequences" {b_n}
  "such that" {a_n - b_n} "converges to" 0.
$
We see at once that, if ${a_n}$ and ${c_n}$ are Cauchy sequences, then ${a_n}^*$
and ${c_n}^*$ either coincide or are disjoint, depending on whether
${a_n - c_n}$ converges to 0 or not. For each $a in K$, the sequence ${a_n}$
defined by $a_1 = a_2 = dots = a$ is a Cauchy sequence; let us denote this
${a_n}^*$ by $a^*$, for brevity. Then $a^* = b^*$ if and only if $a = b$. Let
$tilde(K)$ denote the collection of the distinct sets ${a_n}^*$ obtained by
letting ${a_n}$ range over a complete set of non-equivalent Cauchy sequences.
Define
$ {a_n}^* + {b_n}^* = {a_n + b_n}^* $
$ {a_n}^* {b_n}^* = {a_n b_n}^* $
$
  {a_n}^* slash {b_n}^* = {a_n slash b_n}^*
  quad "if" {b_n}^* != 0^*
$
#source(133)where, in ${a_n slash b_n}$, we start at an index $n_0$ such that
$b_n != 0$ for $n >= n_0$. It is easily checked that these definitions do not
depend on the representative Cauchy sequences which are used. We find readily
that $tilde(K)$ is a field with zero element $0^*$ and unity element $1^*$.
Further, $a -> a^*$ is an isomorphism of $K$ into $tilde(K)$, and we may regard
$K$ as embedded in $tilde(K)$.

Next we show how to extend the valuation from $K$ to $tilde(K)$. Let
$alpha in tilde(K)$; then $alpha = {a_n}^*$ for some Cauchy sequence ${a_n}$
from $K$. Define
$ abs(alpha) = lim_(n -> infinity) abs(a_n). $
Then we find at once that $abs(quad)$ is a valuation on $tilde(K)$ which extends
that of $K$. The valuation on $tilde(K)$ is Archimedean if and only if that of
$K$ is.

To show that $tilde(K)$ is complete with respect to the valuation thus defined,
let ${alpha_m}$ be a Cauchy sequence of elements of $tilde(K)$. For each $m$, we
may find a Cauchy sequence ${a_n^((m)): n = 1, 2, dots}$ of elements of $K$ such
that
$ alpha_m = {a_n^((m))}^*, quad m = 1, 2, dots. $
By passing to subsequences if necessary, we may arrange that
$abs(a_n^((m)) - alpha_m) < 1 slash n$ for all $m$, $n$. One proves easily that
${a_n^((n)): n = 1, 2, dots}$ is a Cauchy sequence from $K$, and hence it
determines an element $beta = {a_n^((n))}^* in tilde(K)$. Then we have
$
  lim_(m -> infinity) abs(alpha_m - beta)
  = lim_(m -> infinity) lim_(n -> infinity) abs(a_n^((m)) - a_n^((n))) = 0
$
so that ${alpha_m}$ converges to $beta$ in $tilde(K)$. Thus $tilde(K)$ is a
complete field. This shows, incidentally, that the process of completion
terminates here; that is, $(tilde(tilde(K))) ≅ tilde(K)$.

In the case of the rational field $Q$, if $abs(quad)$ denotes the ordinary
absolute value, then $tilde(Q)$ is the real field. On the other hand, if
$abs(quad)$ is the $p$-adic valuation of $Q$ where $p$ is a rational prime, then
$tilde(Q)$ is the _field of p-adic numbers_ over $Q$. #idx(
  "Field of P-adic numbers",
)#idx("P-adic number field")

Now let $K$ be an algebraic number field, $R$ its ring of algebraic integers,
$P$ a prime ideal in $R$, and $abs(quad)$ the $P$-adic valuation of $K$. It is
easily shown that $K$ is not complete with respect to this valuation. Let us
form the $P$-adic completion $tilde(K)$, and set
$
  tilde(R) = {alpha in tilde(K): abs(alpha) <= 1}, quad
  tilde(P) = {alpha in tilde(K): abs(alpha) < 1}.
$
Then $tilde(P)$ is the unique maximal (prime) ideal in $tilde(R)$, and
$tilde(R)$ is a principal ideal ring with ideals $pi^m tilde(R)$
$(m = 0, 1, 2, dots)$ where $pi in P$, $pi in.not P^2$. Further, we have
$R^* = tilde(R) inter K$, and #source(134)$
  tilde(R) slash tilde(P) ≅ R slash P.
$
(We omit the proofs of the above easily verified results.)

Let ${a_n}$ be a sequence of elements of $R$ such that
$ a_(n+1) ≡ a_n quad (mod P^n), quad n >= 1. $<eq:adic-compatible-sequence>
Then $a_m ≡ a_n quad (mod P^n)$ for $m > n$ so that $abs(a_m - a_n) -> 0$ as
$n -> infinity$; thus ${a_n}$ is a Cauchy sequence from $R$, and so defines an
element $alpha = {a_n}^* in tilde(R)$. Conversely, every element of $tilde(R)$
can be obtained in this way.

Now let $L$ be a full set of residue class representatives of $R slash P$ which
contains 0. Then (see §@sec:norms-of-ideals-ideal-classes) $L$ is a finite set
of elements of $R$, no two of which are congruent modulo $P$, and, for each
sequence ${a_n}$ satisfying @eq:adic-compatible-sequence, we may choose a
sequence $x_0, x_1, x_2, dots$ of elements of $L$ such that
$
  a_n ≡ x_0 + x_1 pi + x_2 pi^2 + dots + x_(n-1) pi^(n-1)
  quad (mod P^n).
$
If $s_n$ denotes the $n$th partial sum of the formal infinite series
$ x_0 + x_1 pi + x_2 pi^2 + dots, $
then $lim(a_n - s_n) = 0$ so that $alpha = {s_n}^*$. We frequently write
$ alpha = x_0 + x_1 pi + x_2 pi^2 + dots $
in this case. The non-zero elements of $tilde(K)$ are then of the form
$
  beta = pi^t (x_0 + x_1 pi + x_2 pi^2 + dots),
  quad x_i in L, t in Z, x_0 != 0,
$
with $abs(beta) = {N(P)}^(-t)$. Each non-zero $beta in tilde(K)$ is uniquely
expressible in this form.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Find all possible valuations of the rational field.
]<exc:rational-field-valuations>

#exercise[
  If $A$ is a (non-zero) $R$-ideal in $K$ and $P$ is a prime ideal, prove that
  ${alpha in K: alpha A^* subset R^*} = A^(-1) R^*$.
]<exc:localized-inverse-ideal>

#exercise[
  Prove the statements made about $R_S$ where $S$ is a finite set of distinct
  prime ideals in $R$.
]<exc:semilocal-ideal-statements>

#exercise[
  Let $tilde(Q)$ denote the $p$-adic completion of the rational field $Q$ where
  $p$ is a rational prime, and let $L = {0, 1, dots, p - 1}$. Every non-zero
  element of $tilde(Q)$ is then uniquely expressible in the form
  $p^t (x_0 + x_1 p + dots)$, $x_i in L$, $x_0 != 0$; zero is represented by the
  zero series. Explain and illustrate the processes of addition, subtraction,
  multiplication, and division of such expressions.
]<exc:padic-arithmetic>

#exercise[
  Let $p$ be an odd prime, and define $tilde(Q)$ as above. If $a in Z$ is a
  quadratic residue (mod $p$) [that is, if there exists $x_0 in Z$ such that
  $x_0^2 ≡ a quad (mod p)$], #source(135)and if $p divides.not a$, prove that
  there exists $x in tilde(Q)$ such that $x^2 = a$.
]<exc:padic-quadratic-lifting>

#exercise[
  If $tilde(Q)$ is the 2-adic completion of $Q$, show that $x^2 = 17$ has a
  solution for $x in tilde(Q)$.
]<exc:two-adic-square-seventeen>

#exercise[
  Let $R = op("alg. int."){K}$, $P =$ prime ideal in $R$, and define $nu_P$ on
  $K$ as at the beginning of this section. Prove that if $alpha, beta in K$,
  $beta != 0$, are such that $nu_P lr((alpha)) >= nu_P lr((beta))$, there exist
  elements $gamma, delta in R$ with $nu_P lr((delta)) = 0$ such that
  $ alpha slash beta = gamma slash delta. $
  In other words, every $P$-integral element of $K$ is expressible as a quotient
  of elements of $R$ with the denominator a unit in $R^*$.
]<exc:valuation-localization-denominator>

#exercise[
  Keep the notation of the preceding problem. Let $alpha_1, dots,
  alpha_m in K$, $m >= 2$, be such that $alpha_1 + dots + alpha_m = 0$. Show
  that there exist at least two indices $i$ and $j$ for which
  $
    nu_P lr((alpha_i)) = nu_P lr((alpha_j))
    = min_(1 <= t <= m) nu_P lr((alpha_t)).
  $
]<exc:zero-sum-valuation-minimum>

#exercise[
  Prove the “strong approximation theorem”: Let $P_1, dots, P_n$ be distinct
  prime ideals in $R$, and let $alpha_1, dots, alpha_n$ be arbitrary elements of
  $K$. Let $d_1, dots, d_n$ be any preassigned set of positive integers. Then
  there exists an element $alpha in K$ such that
  $ nu_(P_i) lr((alpha - alpha_i)) >= d_i, quad 1 <= i <= n, $
  $ nu_P lr((alpha)) >= 0 quad "for all" P != P_1, dots, P_n. $
]<exc:strong-approximation>
