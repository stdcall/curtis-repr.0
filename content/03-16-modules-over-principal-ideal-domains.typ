#import "main-defs.typ": *
#import "statements.typ": *

== Modules over Principal Ideal Domains
<sec:modules-over-principal-ideal-domains>

Throughout this section $R$ denotes an _integral domain_, that is, a commutative
ring without zero divisors, containing 1. We assume further that $R$ is a
_principal ideal domain_; that is, $R$ is an integral domain in which every
ideal is a principal ideal. Then of course every ideal of $R$ is finitely
generated, so that the ideals of $R$ satisfy the A.C.C. [by
Theorem~@th:noetherian-equivalences]. It is well known that a principal ideal
domain is also a _unique factorization domain_, that is, an integral domain in
which each non-unit $alpha != 0$ can be factored as a product of primes, and
that these primes are uniquely determined up to unit factors. #idx(
  "Integral domain",
)#idx("Principal ideal domain")
#idx("Unique factorization domain")

The purpose of this section is to classify all finitely generated $R$-modules.
Because $R$ is commutative, the notions of left and right $R$-modules are the
same. Most of the results we obtain are special cases of theorems, to be proved
in §@sec:modules-over-dedekind-domains, which will concern modules over Dedekind
rings. The proofs are so much simpler in this special #source(104)case, however,
that it seems worthwhile to include them.
#idx("Modules", "over principal ideal domains")
#idx("Principal ideal domain", "modules over")

We begin with a free left $R$-module $M$ with a finite basis ${m_1, dots, m_k}$.
Then every element of $M$ can be expressed uniquely in the form
$sum alpha_i m_i$, $alpha_i in R$. This is equivalent to the two statements:
#enum(
  numbering: "(i)",
  [$M = sum ⊕ R m_i$, and],
  [$sum alpha_i m_i = 0$, $alpha_i in R$, implies each $alpha_i = 0$.],
)
These statements are, in turn, equivalent to the assertion that
$M ≅ R ∔ dots ∔ R$ (external direct sum of $k$ summands) where each summand is
viewed as a left $R$-module. The module $M$ is _R-torsion-free_; that is,
$alpha m = 0$, $alpha in R$, $m in M$, implies that either $alpha = 0$ or
$m = 0$.
#idx("Torsion-free")

Our first result is the following important theorem:

#theorem[
  Let $M$ be a free left $R$-module with a finite basis ${m_1, dots, m_s}$, and
  let $N$ be a submodule $!= 0$. Then $N$ is free and has a finite basis of $r$
  elements for some $r <= s$.
]<th:pid-submodule-free>

#proof[
  We prove the theorem by induction on $s$, it being vacuously true if $s = 0$.
  Assume the theorem holds for modules with bases of $s - 1$ or fewer elements,
  and consider $M = sum_1^s R m_i$, $s >= 1$. Let $N != 0$ be a submodule; every
  $n in N$ can be expressed uniquely in the form
  $ n = alpha_1 m_1 + dots + alpha_s m_s, quad alpha_i in R. $
  The set of all coefficients $alpha_1$ which occur as $n$ ranges over all
  elements of $N$ is an ideal $I$ in $R$. Because $R$ is a principal ideal
  domain, there exists an element $sigma in I$ such that $I = R sigma$. Then
  $sigma$ occurs as the coefficient of $m_1$ in some element
  $ n_1 = sigma m_1 + alpha_2 m_2 + dots + alpha_s m_s in N. $
  If we set $M' = R m_2 ⊕ dots ⊕ R m_s$, then $M' inter N$ is a submodule of
  $M'$ and has a basis of $s - 1$ or fewer elements ${n_2, dots, n_t}$,
  $t <= s$, by the induction hypothesis. From what we have proved, it is clear
  that $N = R n_1 + M' inter N$ and that ${n_1, n_2, dots, n_t}$ is a basis of
  $N$ (unless $sigma = 0$, in which case $n_1$ should be omitted). This
  completes the proof of the theorem.
]

#theorem[
  Any two bases for a free $R$-module with a finite basis contain the same
  number of elements.
]<th:pid-basis-cardinality>

#proof[
  Let $M = R ∔ dots ∔ R$ ($n$ summands), and let $P$ be any maximal ideal in
  $R$. Set $overline(R) = R slash P$, $overline(M) = M slash P M$. Then
  $overline(R)$ is a field, and $overline(M) ≅ overline(R) ∔ dots ∔ overline(R)$
  ($n$ summands). Therefore the dimension #source(
    105,
  )$(overline(M): overline(R)) = n$, and, since the dimension of a vector space
  over a field is uniquely determined, the theorem is proved.
]

The reader will notice some similarity between the proof of
Theorem~@th:pid-submodule-free, and the theorem in §@sec:modules which asserts
that a finitely generated module over a noetherian ring is noetherian.

#definition[
  The number of elements in a basis of a free $R$-module $M$ with a finite basis
  is called the _rank_ of $M$ and is denoted by $(M: R)$.
  #idx("Rank")
]<def:free-module-rank>

A closer analysis of submodules of a free module, and the subsequent
determination of finitely generated $R$-modules which are not necessarily free,
depends on the theory of invariant factors of rectangular matrices with
coefficients in $R$. Matrix theory comes into the picture in the following
manner.

Let ${m_1, dots, m_s}$ be a basis of $M$. For $X = (xi_(i j)) in R_s$ (ring of
$s times s$ matrices with entries in $R$), define the elements
${m'_1, dots, m'_s}$ by
$ {m'_1, dots, m'_s} = {m_1, dots, m_s} X, $
which means simply that
$ m'_i = sum_(j=1)^s xi_(j i) m_j. $
It is then immediate that ${m'_1, dots, m'_s}$ forms a basis of $M$ if and only
if $X$ is an _unimodular matrix_ over $R$, in the sense that there exists a
matrix $Y in R_s$ such that $X Y = Y X = I^((s))$ ($s$-rowed identity matrix).
From the theory of determinants, we know that $X$ is unimodular if and only if
$abs(X)$ is a unit in $R$.
#idx("Unimodular matrix")

Now let $N$ be a submodule of $M$, and let ${n_1, dots, n_t}$, $t <= s$, be a
basis of $N$. Then we have
$ {n_1, dots, n_t} = {m_1, dots, m_s} A, $<eq:submodule-basis-matrix>
where $A$ is an $s times t$ matrix $(alpha_(i j))$ whose entries are determined
from
$ n_i = sum_(j=1)^s alpha_(j i) m_j, quad i = 1, 2, dots, t. $
Suppose we change bases in $M$ and $N$, obtaining
$ {n'_1, dots, n'_t} = {n_1, dots, n_t} X $
and
$ {m'_1, dots, m'_s} = {m_1, dots, m_s} Y $
#source(106)where $X$ and $Y$ are unimodular matrices in $R_t$ and $R_s$,
respectively. We then obtain
$ {n'_1, dots, n'_t} = {m'_1, dots, m'_s} A' $
where
$ A' = Y^(-1) A X. $
Our objective is to show that $X$ and $Y$ can be chosen so that
$A' = op("diag"){alpha'_1, alpha'_2, dots, alpha'_r, 0, 0, dots, 0}$, where
$op("diag"){x_1, x_2, dots}$ denotes a rectangular matrix of appropriate size
whose diagonal elements are $x_1, x_2, dots$ and which has zeros in all
positions off the main diagonal.

#definition[
  Two rectangular $s times t$ matrices $A$ and $B$ with coefficients in $R$ are
  called _equivalent_ (notation: $A ∼ B$) if there exist unimodular matrices
  $X_1$ and $X_2$ in $R_s$ and $R_t$, respectively, such that $B = X_1 A X_2$.
  #idx("Equivalent matrices")#idx("Matrices", "equivalent")
]<def:equivalent-rectangular-matrices>

#theorem(title: emph[Invariant Factor Theorem for Matrices])[
  Let $A$ be a rectangular matrix with coefficients in $R$. Then
  $
    A ∼ op("diag"){delta_1, delta_2, dots, delta_r, 0, dots, 0},
    quad delta_i in R, delta_i != 0,
  $
  where $delta_i divides delta_(i+1)$, $1 <= i <= r - 1$. The elements
  ${delta_i}$ are called the _invariant factors_ of $A$ and are determined up to
  unit factors. #idx("Invariant factors")#idx(
    "Invariant factor theorem",
    "for matrices",
  )
  #idx("Matrices", "invariant factor theorem")
]<th:matrix-invariant-factors>

#proof[
  We give the familiar proof of this theorem, which consists of applying
  elementary row and column operations to the matrix $A$. Although long, this
  proof does provide an effective scheme for carrying out the reduction in
  special cases. We begin by constructing some particular unimodular matrices
  which effect the row and column operations that we wish to perform.

  Let $X_(i j)$ be the matrix obtained from the identity matrix $I$ by
  interchanging the $i$th and $j$th rows. Then $X_(i j)$ is unimodular, and, for
  a rectangular matrix $B$, $X_(i j) B$ is obtained from $B$ by interchanging
  the $i$th and $j$th rows, whereas $B X_(k l)$ is obtained from $B$ by
  interchanging the $k$th and $l$th columns. (Of course $X_(i j)$ and $X_(k l)$
  must be of the correct sizes for the products to make sense.)

  Next let $Y_(i j) lr((alpha)) = I + alpha E_(i j)$, $alpha in R$, where
  $i != j$ and $E_(i j)$ is the matrix with a 1 in the $(i, j)$ position and
  zeros elsewhere. Then $Y_(i j) lr((alpha))$ is unimodular, and
  $Y_(i j) lr((alpha)) B$ is obtained from $B$ by adding $alpha$ times the $j$th
  row of $B$ to the $i$-th row. Similarly, $B Y_(k l) lr((alpha))$ is obtained
  from $B$ by adding $alpha$ times the $k$th column of $B$ to the $l$th column.

  We are now ready to prove the theorem. Let $A$ denote an $s times t$ matrix,
  $s >= 1$, $t >= 1$, and we shall assume the theorem proved #source(107)for all
  $(s - 1) times (t - 1)$ matrices and also that $A != 0$. In the proof we
  distinguish two cases.

  #case-list(
    numbering: n => [Case (#n).],
    [#case[For some $i$ and $j$, $alpha_(i j) divides alpha_(k l)$ for all
      $k, l$. Then, by multiplying $A$ on the right and left by matrices of the
      form $X_(r s)$, we obtain a matrix $B = (beta_(i j))$ equivalent to $A$
      such that $beta_(1 1) divides beta_(i j)$ for all $i, j$. Let
      $beta_(i j) = beta_(1 1) gamma_(i j)$. Then, by successively multiplying
      $B$ on the left by $Y_(i 1) lr((-gamma_(i 1)))$, $i = 2, dots, s$, and
      multiplying on the right by $Y_(1 j) lr((-gamma_(1 j)))$,
      $j = 2, dots, t$, we obtain a new matrix $C ∼ A$ of the form
      $ C = mat(delim: "[", beta_(1 1), 0; 0, C_1) $
      where $C_1$ is an $(s - 1) times (t - 1)$ matrix with the property that
      $beta_(1 1)$ divides all the coefficients of $C_1$. By the induction
      hypothesis there exist unimodular matrices $X_1$, $Y_1$ of appropriate
      size such that $Y_1 C_1 X_1$ has the required form. Let $X$ and $Y$ be
      $t times t$ and $s times s$ matrices defined by
      $
        X = mat(delim: "[", 1, 0; 0, X_1), quad
        Y = mat(delim: "[", 1, 0; 0, Y_1).
      $
      Then $X$ and $Y$ are unimodular, and
      $ C ∼ Y C X = mat(delim: "[", beta_(1 1), 0; 0, Y_1 C_1 X_1). $
      Moreover, $beta_(1 1)$ divides the first diagonal entry of $Y_1 C_1 X_1$
      since $beta_(1 1)$ divides all the coefficients of $C_1$. Then $Y C X$ has
      the required form, and the existence part of the theorem is proved in this
      case.] <case:matrix-entry-divides-all>],
    [#case[No $alpha_(i j)$ divides all the other coefficients of $A$. Let
        $alpha$ be a coefficient of $A$ with the least number $d$ of prime
        factors among all the coefficients of $A$. Since $alpha$ cannot be a
        unit, we have $d > 0$, and we shall prove that $A ∼ B$ where $B$ has a
        coefficient with fewer prime factors than $alpha$. We may arrange
        matters so that $alpha = alpha_(1 1)$ appears in the $(1, 1)$ position.
        If $alpha divides.not alpha_(i 1)$ for some $i$, by rearranging rows we
        may assume that $alpha divides.not alpha_(2 1)$. Similarly, if
        $alpha divides.not alpha_(1 j)$ for some $j$, we may assume that
        $alpha divides.not alpha_(1 2)$. If $alpha = alpha_(1 1)$ divides all
        the entries in the first row and column, then by the argument in Case
        @case:matrix-entry-divides-all, we obtain $A ∼ B$ where
        $ B = mat(delim: "[", alpha_(1 1), 0; 0, B_1) $
        and where $alpha_(1 1) divides.not beta^*$ for some coefficient $beta^*$
        of $B_1$. Then, by adding #source(108)the column of $B_1$ in which
        $beta^*$ appears to the first column and by interchanging rows, we
        obtain a matrix equivalent to $A$ in which $alpha_(1 1)$ appears in the
        $(1, 1)$ position and does not divide the entry in the $(2, 1)$
        position. Thus we may assume from the beginning in Case
        @case:matrix-entry-does-not-divide that either
        $alpha_(1 1) divides.not alpha_(2 1)$ or
        $alpha_(1 1) divides.not alpha_(1 2)$, and suppose the former holds.
        Then $R alpha_(1 1) + R alpha_(2 1) = R beta$ where $beta$ is the G.C.D.
        of $alpha_(1 1)$ and $alpha_(2 1)$, and $beta$ has fewer prime factors
        than $alpha_(1 1)$. We may thus write
        $beta = gamma_1 alpha_(1 1) + gamma_2 alpha_(2 1)$, and
        $R gamma_1 + R gamma_2 = R$ since $beta divides alpha_(1 1)$ and
        $beta divides alpha_(2 1)$. Consequently, there exist $epsilon_1$ and
        $epsilon_2$ in $R$ such that
        $gamma_1 epsilon_1 - gamma_2 epsilon_2 = 1$. But then the matrix
        $
          X = mat(
            delim: "[", gamma_1, gamma_2, 0;
            epsilon_2, epsilon_1, 0; 0, 0, I
          )
        $
        is unimodular. Moreover, $X A ∼ A$, and $X A$ has $beta$ in the $(1, 1)$
        position. (A similar calculation can be made when
        $alpha_(1 1) divides.not alpha_(1 2)$.)]
      <case:matrix-entry-does-not-divide>],
  )

  To complete the reduction, we see that, after applying the argument of Case
  @case:matrix-entry-does-not-divide a sufficient number of times, we obtain a
  matrix $B ∼ A$ such that the hypotheses of Case @case:matrix-entry-divides-all
  hold for $B$. Then $B$, and hence also $A$, is equivalent to a diagonal matrix
  of the required form.

  In order to give the uniqueness proof, let $d_i lr((A))$ denote the G.C.D. of
  all $i$-rowed minors of the matrix $A$, where an $i$-rowed minor is the
  determinant of an $i times i$ submatrix obtained by striking out rows and
  columns of $A$. We shall call $d_i lr((A))$ the $i$th _determinantal divisor_
  of the matrix $A$. From the theory of determinants, it follows that $A ∼ B$
  implies $d_i lr((A)) = eta_i d_i lr((B))$, $eta_i$ a unit in $R$, because the
  $i$-rowed minors of $A$ are $R$-linear combinations of the $i$-rowed minors of
  $B$, and conversely. For a diagonal matrix
  $
    D = op("diag"){delta_1, delta_2, dots, delta_r, 0, dots, 0}, quad
    delta_i divides delta_(i+1), 1 <= i <= r - 1,
  $
  we have, for $1 <= i <= r$,
  $
    delta_1 = epsilon_1 d_1 lr((D)), quad
    delta_2 = epsilon_2 d_2 lr((D)) d_1 lr((D))^(-1), dots,
    delta_i = epsilon_i d_i lr((D)) d_(i-1) lr((D))^(-1)
  $
  where the ${epsilon_i}$ are units in $R$. The uniqueness of the invariant
  factors is an immediate consequence of these remarks.
  #idx("Determinantal divisor")
]

In Theorem~@th:module-invariant-factors, we shall give a second proof, which is
independent of the theory of determinants, for the uniqueness of the invariant
factors.

First we require some preliminary remarks concerning modules with torsion. Let
$m$ be an element of an $R$-module $M$, and define
$ italic("order ideal of") m = {alpha in R: alpha m = 0}. $
#idx("Order ideal")
#source(109)The order ideal of $m$, also called the _annihilator_ of $m$, is a
principal ideal $R alpha$ in $R$, and the generator $alpha$ of this ideal is
called the _order_ of $m$. The order of $m$ is determined up to a unit factor.
If $alpha != 0$, we shall call $m$ a _torsion element_ of $M$, whereas, if
$alpha = 0$, we shall call $m$ _torsion-free_. A module $M$ is a _torsion
module_ if all its elements are torsion elements, whereas $M$ is called
_torsion-free_ if all its non-zero elements are torsion-free. Finally, we recall
that an $R$-module with one generator is called a _cyclic_ $R$-module. #idx(
  "Annihilator",
)#idx("Order")#idx("Torsion-free element") #idx("Torsion-free module")#idx(
  "Torsion module",
)#idx("Cyclic module")

In the proof of the next theorem, it will be useful to have the following
result, the proof of which will be left to the reader.

#claim[
  Let $M$ be an arbitrary $R$-module. The set $T$ of all torsion elements of $M$
  forms a torsion submodule of $M$ such that $M slash T$ is torsion-free.
]<prop:torsion-submodule-quotient>

Now we can state a much sharper result than Theorem~@th:pid-submodule-free
concerning submodules of free $R$-modules.

#theorem(title: emph[Invariant Factor Theorem for Modules])[
  Let $M$ be a free left $R$-module with a finite basis, and let $N$ be a
  non-zero submodule of $M$. Then there exists a basis ${m_1, dots, m_t}$ for
  $M$, and non-zero elements $delta_1, dots, delta_r$, $r <= t$, in $R$ such
  that $delta_i divides delta_(i+1)$, $1 <= i <= r - 1$, and such that
  ${delta_1 m_1, dots, delta_r m_r}$ forms a basis for $N$. The elements
  ${delta_i: 1 <= i <= r}$ are called the _invariant factors_ of the pair
  $(M, N)$ and are determined by $M$ and $N$ up to unit factors.
  #idx("Invariant factor theorem", "for modules")
  #idx("Modules", "invariant factor theorem for")
]<th:module-invariant-factors>

#proof[
  The existence of the basis ${m_1, dots, m_s}$ and the elements
  $delta_1, dots, delta_r$ follows from Theorem~@th:matrix-invariant-factors and
  the remarks preceding it. We shall give, however, a new proof of the
  uniqueness of the invariant factors which will turn out to be useful in our
  discussion of modules over Dedekind domains in
  §@sec:modules-over-dedekind-domains. Let ${m_i}$ and ${m'_i}$, $1 <= i <= s$,
  be bases of $M$, and ${delta_i}$ and ${delta'_i}$, $1 <= i <= r$, elements of
  $R$ such that $delta_i divides delta_(i+1)$, $delta'_i divides delta'_(i+1)$,
  $1 <= i <= r - 1$, and for which ${delta_i m_i}$ and ${delta'_i m'_i}$,
  $1 <= i <= r$, both form bases for $N$. (The number of elements in a basis for
  $M$ or $N$ is uniquely determined.)

  The key to the proof of the uniqueness theorem is the study of the torsion
  submodule [see @prop:torsion-submodule-quotient] of $M slash N$. This module
  is isomorphic to
  $ R slash R delta_1 ∔ dots ∔ R slash R delta_r $
  and also to
  $ R slash R delta'_1 ∔ dots ∔ R slash R delta'_r. $
  #source(110)The modules $R slash R delta_i$ and $R slash R delta'_i$ are
  cyclic modules whose generators have orders $delta_i$ and $delta'_i$,
  respectively. Changing notation slightly, we must prove that if
  $ L = R u_1 ⊕ dots ⊕ R u_r ≅ R u'_1 ⊕ dots ⊕ R u'_r = L' $
  where the $R u_i$ and $R u'_i$ are cyclic modules whose generators have
  non-zero orders $delta_i$ and $delta'_i$, respectively, such that
  $delta_i divides delta_(i+1)$, $delta'_i divides delta'_(i+1)$,
  $1 <= i <= r - 1$, then each $delta'_i$ is a unit times $delta_i$. We require
  first the following lemma, which is similar to
  Lemma~@lem:coprime-cyclic-product:
]

#lemma[
  Let $R u$ be a cyclic $R$-module whose generator has the non-zero order
  $delta$. Let $delta = pi_1 dots pi_q$ where the ${pi_i}$ are the distinct
  prime power factors of $delta$. Then $R u = R u_1 ⊕ dots ⊕ R u_q$ where, for
  $1 <= i <= q$, each $R u_i$ is an indecomposable cyclic submodule of $R u$ of
  order $pi_i$.
  #idx("Indecomposable cyclic submodule")
]<lem:cyclic-primary-decomposition>

#proof[
  Define $zeta_i = delta pi_i^(-1)$, $1 <= i <= q$; then the elements ${zeta_i}$
  have no common factor, and there exist elements ${xi_i} in R$, $1 <= i <= q$,
  such that $sum xi_i zeta_i = 1$. Let $u_i = zeta_i u$; then $u_i$ has order
  $pi_i$. Furthermore, $R u = sum R u_i$, since for $x in R u$ we have
  $x = sum xi_i zeta_i x$ with $xi_i zeta_i x in R u_i$. To show that the sum is
  direct, let $xi_1 u_1 = sum_(i>1) xi_i u_i$, for example, where the
  ${xi_i} in R$. There exist elements $epsilon_1$, $epsilon_2$ in $R$ such that
  $ pi_1 epsilon_1 + pi_2 dots pi_q epsilon_2 = 1, $
  and, applying this to the equation for $xi_1 u_1$, we obtain
  $
    xi_1 u_1 = (1 - pi_1 epsilon_1) xi_1 u_1
    = pi_2 dots pi_q epsilon_2 (sum_(i>1) xi_i u_i) = 0.
  $
  Finally, we show that each $R u_i$ is indecomposable. We have
  $R u_i ≅ R slash R pi_i$, and it is easily seen that, because $pi_i$ is a
  power of a prime, $R u_i$ has a unique minimal submodule and hence is
  indecomposable. This completes the proof of @lem:cyclic-primary-decomposition.
]

Now we return to the proof of Theorem~@th:module-invariant-factors. By
@lem:cyclic-primary-decomposition we can express $L$ and $L'$ as direct sums of
indecomposable cyclic modules whose annihilator ideals are generated by the
different prime power factors of the ${delta_i}$ and ${delta'_i}$, respectively,
all counted according to their multiplicities. It is also clear that both $L$
and $L'$ possess composition series as $R$-modules. By the Krull-Schmidt
theorem, the indecomposable direct summands of $L$ and $L'$ are the same, and
consequently the set of prime power factors of the ${delta_i}$ coincides with
the set of prime power factors of the ${delta'_i}$. However, if #source(
  111,
)${pi_1, pi_2, dots,
  pi_k}$ are all the prime power factors of the ${delta_i}$ then $delta_r$ is
the L.C.M. of the ${pi_i}$, $delta_(r-1)$ is the L.C.M. of those which remain
when the factors of $delta_r$ are deleted, etc. Thus the ${delta_i}$ are also
uniquely determined, and the uniqueness part of
Theorem~@th:module-invariant-factors is proved.

Now we apply Theorem~@th:module-invariant-factors to obtain the following
structure theorem for finitely generated $R$-modules:

#theorem[
  Any finitely generated $R$-module $M$ can be expressed as a direct sum of
  cyclic modules
  $ M = R m_1 ⊕ dots ⊕ R m_r ⊕ R m_(r+1) ⊕ dots ⊕ R m_s $
  in which
  $ R m_(r+1) ⊕ dots ⊕ R m_s $
  is a free $R$-module with basis ${m_(r+1), dots, m_s}$, while if
  $alpha_i != 0$ is the order of $m_i$ $(1 <= i <= r)$, then
  $alpha_i divides alpha_(i+1)$, $1 <= i <= r - 1$.
]<th:pid-finitely-generated-structure>

#proof[
  Let $M = sum_1^s R x_i$, and construct a free $R$-module $F$ with basis
  ${f_1, dots, f_s}$. The map
  $ theta: sum alpha_i f_i -> sum alpha_i x_i $
  is an $R$-homomorphism of $F$ onto $M$. Letting $F_0 =$ kernel of $theta$, we
  have $F slash F_0 ≅ M$.

  If $F_0 = 0$, then $M ≅ F$ is free and the result is immediate. Otherwise
  apply Theorem~@th:module-invariant-factors to the pair $(F, F_0)$ to get
  $ F = R u_1 ⊕ dots ⊕ R u_s, $
  $ F_0 = R alpha_1 u_1 ⊕ dots ⊕ R alpha_r u_r, $
  where $1 <= r <= s$ and where $alpha_i divides alpha_(i+1)$,
  $1 <= i <= r - 1$, with $alpha_r != 0$. Then
  $
    M ≅ F slash F_0 ≅ (R u_1)/(R alpha_1 u_1) ∔ dots ∔
    (R u_r)/(R alpha_r u_r) ∔ R u_(r+1) ∔ dots ∔ R u_s.
  $
  The sum $R u_(r+1) ∔ dots ∔ R u_s$ is a free $R$-module, and each
  $R u_i slash R alpha_i u_i$ is a cyclic module whose generator is the coset
  containing $u_i$ and whose order is $alpha_i$. This completes the proof.
]

We remark that Theorems~@th:module-invariant-factors and
@th:pid-finitely-generated-structure include as a special case the Invariant
Factor Theorem~@th:invariant-factor for finite abelian groups.

#corollary[
  Any finitely generated torsion-free $R$-module is a free $R$-module with a
  finite basis.
]<cor:pid-torsion-free-free>

We conclude this section with two appendices, §§@ss:pure-submodules and
@ss:matrix-elementary-divisors, in which we collect some facts concerning pure
submodules of a module and elementary divisors of a matrix, which are needed in
Chapters~@ch:integral-representations and @ch:modular-representations,
respectively.

=== Pure submodules <ss:pure-submodules>

#source(112)For the moment let $R$ be an arbitrary commutative ring.

#definition[
  A submodule $N$ of an $R$-module $M$ is called a _pure submodule_ if, for
  every $alpha in R$,
  $ alpha N = N inter alpha M. $
  #idx("Pure submodule")
]<def:pure-submodule>

Since the inclusion $alpha N subset N inter alpha M$ always holds, we see that
$N$ is pure if and only if for all $m in M$ and $alpha in R$, $alpha m in N$
implies that $alpha m = alpha n$ for some $n in N$.

We state some immediate consequences of the definition.

#claim[
  Any direct summand of a module is a pure submodule.
]<prop:direct-summand-pure>

#claim[
  A submodule $N$ of a torsion-free module $M$ is pure if and only if for all
  $m in M$ and for all non-zero $alpha in R$, $alpha m in N$ implies $m in N$.
]<prop:pure-saturation-criterion>

#claim[
  If $M slash N$ is torsion-free, then $N$ is pure. If $M$ is torsion-free and
  $N$ is a pure submodule of $M$, then $M slash N$ is torsion-free.
]<prop:pure-torsion-free-quotient>

#theorem[
  Let $M$ be a free module with a finite basis over a principal ideal domain
  $R$. A submodule $N$ of $M$ is pure if and only if $N$ is a direct summand of
  $M$.
]<th:pid-pure-direct-summand>

#proof[
  If $N$ is a direct summand of $M$, obviously $N$ is pure. On the other hand,
  if $N$ is pure, by @prop:pure-torsion-free-quotient $M slash N$ is
  torsion-free. Using the notation of
  Theorem~@th:pid-finitely-generated-structure, we see that $M slash N$ is
  torsion-free if and only if each $alpha_i$, $1 <= i <= r$, is a unit in $R$.
  But this latter condition implies that $N$ is a direct summand of $M$, and so
  the proof is complete.
]

#corollary[
  Let $R$ be a principal ideal domain and $M$ a free $R$-module with a finite
  basis. A submodule $N$ of $M$ is pure if and only if every basis of $N$ can be
  extended to a basis of $M$.
]<cor:pure-basis-extension>

Finally, we give some applications to modules embedded in vector spaces over
fields. Let $R$ be a principal ideal domain with quotient field $K$, and let
$V_0$ be a finite-dimensional vector space over $K$, say,
$V_0 = K v_1 ⊕ dots ⊕ K v_m$. If we set
$ V = R v_1 ⊕ dots ⊕ R v_m, $
then $V$ is a free $R$-module. We can now state (proofs left to the reader)

#claim[
  If $W_0$ is a $K$-subspace of $V_0$ and if $W = W_0 inter V$, then $W$ is
  #source(113)a pure submodule of $V$.
]<prop:subspace-lattice-pure>

#claim[
  Let $S$ be an arbitrary subset of $V$ and $K S$ the $K$-subspace of $V_0$
  generated by the elements of $S$. Then $K S inter V$ is the unique minimal
  pure submodule of $V$ containing $S$.
]<prop:pure-saturation-span>

=== Elementary divisors of a matrix <ss:matrix-elementary-divisors>

We shall restrict ourselves to rectangular matrices with coefficients in the
ring of rational integers $Z$.

#definition[
  Let $A$ be a rectangular matrix with coefficients in $Z$, and let
  $delta_1, dots, delta_r$ be the invariant factors of $A$. The prime power
  factors of the ${delta_i}$, counted according to their multiplicities, are
  called the _elementary divisors_ of $A$.
  #idx("Elementary divisors", "of a matrix")
]<def:matrix-elementary-divisors>

We emphasize that the proof of Theorem~@th:matrix-invariant-factors gives an
effective method for calculating the invariant factors and hence also the
elementary divisors of a rectangular matrix.

For example, let
$ A = op("diag"){12, 36, 72, 0, 0}. $
Then the elementary divisors of $A$ are
$ {2^2, 3, 2^2, 3^2, 2^3, 3^2}. $
As we observed in Theorem~@th:module-invariant-factors, the invariant factors
can be recovered in an unambiguous way from a knowledge of the rank and the
elementary divisors. For example, the greatest invariant factor is the L.C.M. of
all the elementary divisors, the next one is the L.C.M. of those that remain
when the factors of the greatest invariant factor have been deleted, etc. For
two rectangular matrices $A$ and $B$ of the same size, we may conclude from
Theorem~@th:matrix-invariant-factors that

#claim[
  $A$ and $B$ have the same rank and elementary divisors if and only if $A ∼ B$.
]<prop:elementary-divisors-equivalence>

The next result is often useful.

#claim[
  Let $A = op("diag"){alpha_1, dots, alpha_r, 0, dots, 0}$, where each
  $alpha_i in Z$, $alpha_i != 0$. Then the prime power factors of the
  ${alpha_i}$ are the elementary divisors of $A$.
]<prop:diagonal-elementary-divisors>

#proof[
  Let $beta_1$, $beta_2$ be non-zero integers such that ${beta_1, beta_2}$ and
  ${alpha_1, alpha_2}$ have the same set of prime power factors. Then
  $op("diag"){alpha_1, alpha_2} ∼ op("diag"){beta_1, beta_2}$, since the two
  matrices have the same determinantal divisors. Using this fact repeatedly, we
  obtain #source(114)$ A ∼ op("diag"){delta_1, dots, delta_r, 0, dots, 0} $
  where $delta_1, dots, delta_r$ are non-zero integers such that the ${alpha_i}$
  and ${delta_i}$ have the same set of prime power factors, and such that
  $delta_i divides delta_(i+1)$, $1 <= i <= r - 1$. By
  Theorem~@th:matrix-invariant-factors, the ${delta_i}$ are the invariant
  factors of $A$. Consequently, the prime power factors of the ${delta_i}$ are
  the elementary divisors of $A$, and the result is proved.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

$R$ always denotes a principal ideal domain.

#exercise[
  Let $a, b in R$ be such that $R a + R b = R$. Prove that
  $ R slash R a b ≅ R slash R a ∔ R slash R b. $
  Is the result still true if we drop the hypothesis that $R a + R b = R$?
]<exc:pid-chinese-remainder>

#exercise[
  Prove @prop:direct-summand-pure through @prop:pure-saturation-span.
]<exc:pure-submodule-results>

#exercise[
  Let $L supset M supset N$ be $R$-modules such that $N$ is a pure submodule of
  $M$ and $M$ a pure submodule of $L$. Show that $N$ is a pure submodule of $L$.
]<exc:pure-transitivity>

#exercise[
  Prove that the intersection of pure submodules of a torsion-free $R$-module is
  a pure submodule. Show, however, that the sum of pure submodules need not be
  pure.
]<exc:pure-intersection-sum>

#exercise[
  Let $p$ be prime. For $alpha in Z$, $alpha != 0$, define $nu(alpha)$ to be the
  integer such that $p^(nu(alpha)) parallel alpha$. Let
  $ vec(u_1, dots.v, u_n) = C vec(f_1, dots.v, f_n) $
  where $C$ is nonsingular and the $u$'s, $f$'s, and entries of $C$ are in $Z$,
  and set
  $
    a = nu(op("G.C.D.")(u_1, dots, u_n)),
    b = nu(op("G.C.D.")(f_1, dots, f_n)),
  $
  $p^c =$ highest power of $p$ which is an elementary divisor of $C$ (with
  $c = 0$ if no elementary divisor is a positive power of $p$). If $a >= b$,
  prove that $c >= a - b$.
]<exc:elementary-divisor-valuation-bound>
