#import "main-defs.typ": *
#import "statements.typ": *

== The Generalized Induction Theorem <sec:the-generalized-induction-theorem>

We shall present here a generalization of Brauer's theorem
@th:brauer-induced-characters on induced characters to the case where the
underlying field $K$ is an arbitrary subfield of the complex field. By making
use of Roquette's simplification [@bib:Roquette1952] of the proof of Brauer's
theorem, Witt [@bib:Witt1952] and Berman [@bib:Berman1956a] independently
obtained the generalized result.
#source(314)
A much simpler proof of the Witt-Berman theorem was given by Solomon
[@bib:Solomon1958], [@bib:Solomon1961] along the lines of the Brauer-Tate proof
of Theorem @th:brauer-induced-characters presented in §
@sec:brauers-theorem-on-induced-characters. The special case of the Witt-Berman
theorem in which $K = Q$ was independently proved by Swan [@bib:Swan1959a],
[@bib:Swan1959b], [@bib:Swan1960b]. (In connection with induction theorems see
also Asano [@bib:Asano1955].)

In order to state the Witt-Berman theorem, we shall introduce some notation and
definitions to be used throughout this section. We let $Omega$ denote the
complex field. For $m$ a positive integer, let $epsilon_m$ denote a primitive
$m$th root of unity over $K$, where $K$ is a subfield of $Omega$. Then
$K(epsilon_m)$ is a finite normal extension of $K$, and each automorphism of
$K(epsilon_m)$ which leaves each element of $K$ fixed is given by a map
$ epsilon_m -> epsilon_m^r, $<eq:cyclotomic-character-galois-automorphism>
where $r$ is some integer relatively prime to $m$. We shall write
$I_m = I_m lr((K))$ for the multiplicative group consisting of those integers
$r$, taken modulo $m$, for which @eq:cyclotomic-character-galois-automorphism
defines an automorphism of $K(epsilon_m)$ over $K$. Thus $I_m$ is just the
Galois group of $K(epsilon_m)$ over $K$ and is of course abelian. For example,
$I_m lr((Omega)) = {1}$, whereas $I_m lr((Q))$ consists of all the residue
classes $(mod m)$ which are relatively prime to $m$.

Let $G$ be some finite group, fixed throughout the discussion, and suppose $G$
has exponent $n$. For convenience we write $epsilon$ for $epsilon_n$ and $I$ for
$I_n$. Finally, we set $R = op("alg. int."){K(epsilon)}$.

#idx("$K$-elementary subgroup", target: [@def:k-elementary-subgroup])
#idx("$Q$-elementary subgroups", target: [@def:k-elementary-subgroup])
#idx("Hyper-elementary subgroup", target: [@def:k-elementary-subgroup])
#idx("Elementary subgroup", target: [@def:k-elementary-subgroup])
#definition[
  Let $p$ be a prime, and let $H$ be a subgroup of $G$. We call $H$ a
  _$K$-elementary subgroup_ of $G$ at $p$ if
  #enum(
    numbering: "(i)",
    [$H$ is a semi-direct product $[a] B$ of a $p$-group $B$ and a cyclic group
      $[a]$ whose order $m$ is not a multiple of $p$, and],
    [For each $b in B$ there exists an $r in I_m lr((K))$ such that
      $b a b^(-1) = a^r$.],
  )
  (Thus the $Omega$-elementary subgroups of $G$ are precisely the elementary
  subgroups of § @sec:brauers-theorem-on-induced-characters. The $Q$-elementary
  subgroups are usually called _hyper-elementary subgroups_.)
]<def:k-elementary-subgroup>

By a _$K$-character_ of $G$ we mean the character afforded by a $K G$-module.
The principal result of this section is

#idx(
  "Generalized induction theorem",
  target: [@th:witt-berman-induced-characters],
)
#idx(
  "Induction theorem",
  "generalized",
  target: [@th:witt-berman-induced-characters],
)
#idx(
  "Witt-Bermann induction theorem",
  target: [@th:witt-berman-induced-characters],
)
#theorem(title: [Witt [@bib:Witt1952], Berman [@bib:Berman1956a]])[
  Every $K$-character of $G$ is a $Z$-linear combination $sum a_i psi_i^G$,
  $a_i in Z$, where the ${psi_i}$ are $K$-characters of $K$-elementary subgroups
  of $G$.
]<th:witt-berman-induced-characters>

We begin the proof with several straightforward lemmas.

#lemma[
  Let $psi$ be a $K$-character of $G$, and let $a in G$ have order $m$. Then
  #source(315)
  $ psi(a) = psi(a^r), quad r in I_m, $
  and this equality holds also for all $r in I$.
]<lem:k-character-galois-power-invariance>

#proof[
  [Compare Lemma @lem:rational-character-cyclic-generators.] The character value
  $psi(a)$ is the sum of the characteristic roots of a matrix whose $m$th power
  is the identity, and so we may write
  $
    psi(a) = epsilon_m^(u_1) + dots + epsilon_m^(u_t), quad
    psi(a^r) = epsilon_m^(r u_1) + dots + epsilon_m^(r u_t).
  $
  If $r in I_m$, then $epsilon_m -> epsilon_m^r$ is an automorphism of
  $K(epsilon_m)$ over $K$ which carries $psi(a)$ into $psi(a^r)$. But
  $psi(a) in K$ since $psi$ is a $K$-character, and therefore
  $psi(a) = psi(a^r)$.

  Finally if $r in I$ then $epsilon -> epsilon^r$ gives an automorphism of
  $K(epsilon)$ over $K$ which upon restriction to $K(epsilon_m)$ yields an
  automorphism $tau$ of $K(epsilon_m)$ over $K$. Since $epsilon_m$ is a power of
  $epsilon$, we have $tau(epsilon_m) = epsilon_m^r$, and so $r (mod m)$ lies in
  $I_m$. This completes the proof.
]

We next determine all irreducible $K A$-modules, where $A = [a]$ is a cyclic
group of order $m$. We have
$ K A = K[a] ≅ K[u] slash (u^m - 1), $
where $K[u]$ is the polynomial domain over $K$ in an indeterminate $u$, and
$(u^m - 1)$ is the principal ideal generated by $u^m - 1$. If
$ u^m - 1 = f_1 lr((u)) dots f_s lr((u)) $
is the factorization of $u^m - 1$ into (necessarily distinct) irreducible
non-constant monic polynomials in $K[u]$, by the Chinese remainder theorem
(applied to the principal ideal ring $K[u]$) we have
$ K[u] slash (u^m - 1) ≅ sum_(i=1)^s ⊕ K[u] slash (f_i lr((u))), $
a direct sum of fields. This shows that there are exactly $s$ non-isomorphic
irreducible $K A$-modules, say $M_1,dots,M_s$, with
$ M_j = K[u] slash (f_j lr((u))), quad 1 <= j <= s, $
the action of $a$ on $M_j$ being given by a left multiplication by $u$. Let
$d_j = "degree of" f_j lr((u))$; the residue classes containing
$1,u,dots,u^(d_j-1)$ form a $K$-basis of $M_j$, and relative to this basis the
generator $a$ of $A$ maps onto the matrix
$
  mat(
    0, 0, dots, 0, -alpha_0;
    1, 0, dots, 0, -alpha_1;
    0, 1, dots, 0, -alpha_2;
    dots.v, dots.v, dots.v, dots.v, dots.v;
    0, 0, dots, 1, -alpha_(d_j-1)
  )
$
#source(316)
where
$
  f_j lr((u)) = sum_(i=0)^(d_j) alpha_i u^i, quad alpha_i in K, alpha_(d_j) = 1.
$
Thus if $mu_j$ is the character afforded by $M_j$ we have
$ mu_j lr((a)) = "sum of the zeros of" f_j lr((u)), $
and in general $mu_j lr((a^l))$ is the sum of the $l$th powers of the zeros of
$f_j lr((u))$.

It will be convenient to introduce the full set $omega_0,dots,omega_(m-1)$ of
irreducible complex characters of $A$. These are given by
$ omega_i lr((a^l)) = epsilon_m^(i l), quad 0 <= l <= m-1, 0 <= i <= m-1. $
Any automorphism of $K(epsilon_m)$ over $K$ permutes the ${omega_i}$ among
themselves, carrying each $omega_i$ onto a _$K$-conjugate_ character $omega'_i$.
#idx("$K$-conjugate character")
#idx("Conjugate character")
Let $epsilon_m^(e(j))$ denote a fixed zero of $f_j lr((u))$; then the zeros of
$f_j lr((u))$ are just the distinct conjugates of $epsilon_m^(e(j))$ over $K$.
This shows that $mu_j$ is the sum of the distinct conjugates of the character
$omega_(e(j))$.

We make use of the above discussion in proving

#lemma[
  Let $H = [a] B$ be a semi-direct product of a cyclic group $[a]$ of order $m$
  and some group $B$. Suppose that for each $b in B$ we have
  $ b a b^(-1) = a^r $
  for some $r in I_m$. Then there exists a function $eta$ on $H$ which is a
  linear combination of $K$-characters of $H$ with coefficients in
  $op("alg. int."){Q(epsilon_m)}$, and which satisfies
  $ eta(a^i) = cases(m quad i in I_m, 0 quad i in.not I_m). $
  <eq:k-elementary-cyclic-generator-function>
]<lem:k-elementary-cyclic-character-extension>

#proof[
  Define a function $xi$ on $[a]$ by replacing $eta$ by $xi$ in
  @eq:k-elementary-cyclic-generator-function. Since $xi$ is a class function on
  $[a]$, we may write
  $ xi = sum_(i=0)^(m-1) c_i omega_i, quad c_i in Omega. $
  <eq:k-cyclic-generator-fourier-expansion>
  The orthogonality relations connecting the ${omega_i}$ imply that
  $
    c_i = m^(-1) sum_(j=0)^(m-1) xi(a^j) overline(omega_i lr((a^j)))
    = sum_(j in I_m) overline(omega_i lr((a^j))),
  $
  where bars denote complex conjugates. This shows that each
  #source(317)
  $c_i in op("alg. int."){Q(epsilon_m)}$; in fact, since $c_i$ is a sum of
  $K$-conjugate elements, we also have $c_i in K$ for each $i$.

  Now apply to both sides of @eq:k-cyclic-generator-fourier-expansion an
  automorphism of $K(epsilon_m)$ over $K$. Each such automorphism leaves $xi$
  and each $c_i$ unchanged but maps the ${omega_i}$ onto their conjugates over
  $K$. Thus $K$-conjugate characters occur with the same coefficients in
  @eq:k-cyclic-generator-fourier-expansion, which proves that
  $ xi = sum_(j=1)^s c_(e(j)) mu_j. $

  To complete the proof of the lemma we need only show that each $mu_j$ is the
  restriction to $[a]$ of some $K$-character of $H$, or in other words, that
  each $K[a]$-module $M_j$ can be made into a $K H$-module in such a way as to
  preserve the action of the elements of $[a]$. For each $b in B$, the map
  $a -> b a b^(-1)$ gives an automorphism $psi_b$ of $[a]$, and clearly
  $psi_(b b') = psi_b psi_(b')$. We now turn $K[a]$ into a left $K H$-module by
  defining
  $ (x b) dot.op y = x psi_b lr((y)), quad x,y in [a], b in B, $
  and extending the action of $H$ to all $K[a]$ by linearity. Let us check that
  $K[a]$ does indeed become a left $K H$-module; for this it suffices to verify
  that
  $ (x' b'){(x b)y} = {(x' b')(x b)}y, quad x,x',y in [a], b,b' in B, $
  and this follows readily from the fact that
  $ b' x = {psi_(b') x} b'. $
  Note that the action of $H$ extends that of $[a]$ on $K[a]$.

  Finally we shall prove that, with the above action of $H$ on $K[a]$, each
  $M_j$ becomes a $K H$-module. As left $K[a]$-modules we have
  $ K[a] ≅ M_1 ⊕ dots ⊕ M_s, $
  and this is also a ring isomorphism. The map $y -> b dot.op y$, $y in K[a]$,
  is a ring automorphism of $K[a]$ and hence permutes the simple components
  ${M_j}$ among themselves. Suppose this map carries $M_i$ onto $M_j$. Then
  $M_j = b M_i$, and the mapping $m -> b m$, $m in M_i$, is a $K$-isomorphism
  $theta: M_i ≅ M_j$. For each $x in [a]$, we have
  $
    x dot.op theta(m) = x b m = b dot.op b^(-1) x b m
    = theta(psi_(b^(-1)) lr((x))m), quad m in M_i.
  $
  If ${m_nu}$ is a $K$-basis of $M_i$, and if we write
  #source(318)
  $
    psi_(b^(-1)) lr((x)) m_nu = sum_lambda alpha_(lambda nu) m_lambda,
    quad alpha_(lambda nu) in K,
  $
  then applying $theta$ to both sides and using the previous relation, we obtain
  $ x dot.op theta(m_nu) = sum_lambda alpha_(lambda nu) theta(m_lambda). $
  In other words, if relative to the basis ${m_nu}$ the module $M_i$ affords the
  matrix representation $bold(T)_i$ of $[a]$, then, relative to the basis
  ${theta(m_nu)}$ the module $M_j$ affords a matrix representation $bold(T)_j$
  given by
  $ bold(T)_j lr((x)) = bold(T)_i lr((psi_(b^(-1)) lr((x)))), quad x in [a]. $
  Taking traces we obtain
  $ mu_j lr((x)) = mu_i lr((psi_(b^(-1)) lr((x)))), quad x in [a]. $
  But $psi_(b^(-1)) lr((x)) = x^r$ for some $r in I_m$, and so by Lemma
  @lem:k-character-galois-power-invariance we have
  $ mu_i lr((psi_(b^(-1)) lr((x)))) = mu_i lr((x)), quad x in [a]. $
  Therefore $mu_i = mu_j$ whence $i = j$. This shows that each $M_j$ is a
  $K H$-module and completes the proof of the lemma.
]

Again let $G$ be a finite group of exponent $n$, and keep the notation
introduced earlier in this section, so that $epsilon$ is a primitive $n$th root
of $1$ over $K$, and $I ≅$ Galois group of $K(epsilon)$ over $K$. Two elements
$a,b in G$ are called #idx("$K$-conjugate elements")_$K$-conjugate_ (notation:
$a scripts(tilde.op)_K b$) if
$ x^(-1) b x = a^r $
for some $x in G$ and some $r in I$. It is easily seen that $K$-conjugacy is an
equivalence relation, and so $G$ may be partitioned into $K$-conjugate classes.
Note that elements in the same $K$-conjugate class have the same order.

Detouring slightly from the proof of the Witt-Berman induction theorem, we now
establish the following remarkable result:

#theorem(title: [Berman [@bib:Berman1956a], Witt [@bib:Witt1952]])[
  The number $w = w(K G)$ of non-isomorphic irreducible $K G$-modules is the
  same as the number of $K$-conjugate classes in $G$.
]<th:k-irreducible-count-k-conjugacy-classes>

_Remark._ For the special case in which $K = Q(epsilon)$, we see that
$a scripts(tilde.op)_K b$ if and only if $a$ and $b$ are conjugate in the usual
sense. On the other hand, when $K = Q$ we observe that $a scripts(tilde.op)_K b$
if and only if the cyclic groups $[a]$ and $[b]$ are conjugate in $G$. Thus the
above theorem includes as special cases both Theorems
@th:irreducible-number-conjugate-classes and
@cor:rational-irreducible-count-cyclic-subgroups.

#proof[
  By @lem:k-character-galois-power-invariance, any $K$-character $chi$ is
  constant on each $K$-#source(319)conjugate class of $G$. If $a_1,dots,a_t$
  denote a full set of representatives of these $K$-conjugate classes, then
  $chi$ is uniquely determined by the $t$-tuple
  $ (chi(a_1), dots, chi(a_t)). $
  The distinct irreducible $K$-characters of $G$ are linearly independent over
  $K$ by Theorem @th:irreducible-characters-independent, and so the number of
  them cannot exceed $t$. This proves that $w <= t$.

  To prove the reverse inequality, we first construct for each $i$,
  $1 <= i <= t$, a function $xi_i$ defined on $[a_i]$, satisfying
  $ xi_i lr((a_i^l)) = cases(m_i quad l in I_(m_i), 0 quad l in.not I_(m_i)) $
  where $m_i$ is the order of $a_i$. We have shown that each $xi_i$ is an
  $R$-linear combination of $K$-characters of $[a_i]$, and thus each induced
  character $xi_i^G$ is an $R$-linear combination of $K$-characters of $G$. If
  we can show that the characters $xi_1^G,dots,xi_t^G$ are linearly independent
  over $K$, we may then conclude that $t <= w$, and the theorem will have been
  established.

  Now we have
  $ xi_i^G lr((a_i)) = m_i^(-1) sum_(x in G) dot(xi)_i lr((x^(-1) a_i x)), $
  where as usual $dot(xi)_i$ coincides with $xi_i$ on $[a_i]$ and vanishes
  outside $[a_i]$. Each term in the above sum is a non-negative rational
  integer, and the term coming from $x = 1$ is positive so that
  $xi_i^G lr((a_i)) != 0$. On the other hand, $xi_i^G lr((a_j)) != 0$ implies
  that
  $ a_j = x a_i^r x^(-1) $
  for some $x in G$ and some $r in I_(m_i)$. The automorphism
  $epsilon_(m_i) -> epsilon_(m_i)^r$ of $K(epsilon_(m_i))$ over $K$ can be
  extended to an automorphism $epsilon -> epsilon^q$ of $K(epsilon)$ over $K$.
  Since $epsilon_(m_i)$ is a power of $epsilon$, this gives
  $ epsilon_(m_i)^r = epsilon_(m_i)^q, $
  whence also
  $ a_i^r = a_i^q. $
  Therefore
  $ a_j = x a_i^q x^(-1), quad q in I, $
  so that $a_j scripts(tilde.op)_K a_i$. This shows that $xi_i^G$ vanishes on
  the elements of $G$ which are not $K$-conjugates of $a_i$, and so the theorem
  is proved.
]

#source(320)
We are now ready to complete the proof of the Witt-Berman induction theorem. Let
$char_R lr((K G))$ be the ring of $R$-linear combinations of the $K$-characters
of $G$, and set
$ v_R lr((K G)) = sum_H {char_R lr((K H))}^G, $
where $H$ ranges over all $K$-elementary subgroups of $G$ at the various primes
dividing $[G:1]$. Define $v_Z$ and $char_Z$ analogously, replacing $R$ by $Z$.
As in § @sec:brauers-theorem-on-induced-characters, we find that $v_Z lr((K G))$
is an ideal in the ring $char_Z lr((K G))$, and we are trying to prove that
$v_Z lr((K G)) = char_Z lr((K G))$. The argument preceding Lemma
@lem:elementary-coset-induced-function shows that it suffices to prove the
$1$-character $zeta^((1))$ of $G$ lies in $v_R lr((K G))$, for then also
$zeta^((1)) in v_Z lr((K G))$.

#lemma[
  Let $p$ be a rational prime, and let $a in G$ be $p$-regular. There exists a
  function $phi = phi_a in v_R lr((K G))$ such that
  #enum(
    numbering: "(i)",
    [$phi(g) = 0$ if $g$ is $p$-regular and is not $K$-conjugate to $a$,],
    [$phi(a) equiv 1 (mod p)$.],
  )
]<lem:k-elementary-regular-class-function>

#proof[
  Define the _$K$-normalizer_ of $a$ in $G$ as
  $ N = {x in G: x a x^(-1) = a^r "for some" r in I_m} $
  where $m$ is the order of $a$. Then $N$ is a subgroup of $G$, and $[a] △ N$.
  If $B$ is a $p$-Sylow subgroup of $N$, then $H = [a] B$ is a $K$-elementary
  subgroup of $G$ at $p$, and furthermore $[H:1] = m [B:1]$. Construct the
  function $eta$ on $[a] B$ as in Lemma
  @lem:k-elementary-cyclic-character-extension; then $eta in char_R lr((K H))$,
  and so by definition $eta^G in v_R lr((K G))$.

  Letting $dot(eta)$ coincide with $eta$ on $[a] B$ and vanish outside $[a] B$,
  we have
  $ eta^G lr((g)) = m^(-1) [B:1]^(-1) sum_(x in G) dot(eta)(x^(-1) g x). $
  We wish to compute $eta^G lr((g))$ for $p$-regular $g$, and so we first need
  to decide which $p$-regular elements lie in $[a] B$. If $g in [a] B$ is
  $p$-regular, its image $overline(g)$ in $[a] B slash [a]$ is also $p$-regular.
  But this factor group has order $[B:1]$, hence it is a $p$-group, and so we
  conclude that $overline(g) = 1$, that is, $g in [a]$. We have thus shown that
  the only $p$-regular elements of $[a] B$ are those which lie in $[a]$.

  Consequently, we have $dot(eta)(x^(-1) g x) = 0$ for $p$-regular $g$ except
  when $x^(-1) g x in [a]$; if we write $x^(-1) g x = a^r$, then by
  @eq:k-elementary-cyclic-generator-function we have $dot(eta)(x^(-1) g x) = 0$
  unless $r in I_m$. We have already seen that $x^(-1) g x = a^r$ for some
  $r in I_m$ if and only if $g$ and $a$ are $K$-conjugate. Thus $eta^G$ vanishes
  on the $p$-regular elements of $G$ which are not $K$-conjugates of $a$.

  Finally we compute $eta^G lr((a))$. As above, we see that
  $dot(eta)(x^(-1) a x) = 0$
  #source(321)
  except when $x^(-1) a x = a^r$, $r in I_m$, that is, except when $x in N$.
  Therefore
  $ eta^G lr((a)) = m^(-1) [B:1]^(-1) dot.op sum_(x in N) m = [N:B], $
  and thus $p divides.not eta^G lr((a))$. Choose an integer $z in Z$ such that
  $z [N:B] equiv 1 (mod p)$, and set $phi = z eta^G$, thereby obtaining the
  desired function $phi$.
]

We have denoted by $R$ the ring of all algebraic integers in $K(epsilon)$, where
$epsilon$ is a primitive $n$th root of $1$, and $n$ is the exponent of $G$. Let
$p$ be some fixed prime divisor of $n$, and let $P$ be any prime ideal of $R$
which contains $p$. In the latter part of the proof of Lemma
@lem:elementary-induction-unity-modulo-prime, we showed that if $chi$ is any
$K$-character of $G$, or in fact if $chi in char_R lr((K G))$, then
$ chi(g) equiv chi(g_1) quad (mod P), $
where $g_1$ is the $p$-regular component of $g$. We use this to prove

#lemma[
  Let $p$ be a prime divisor of $n$. Then there exists a function
  $zeta in v_R lr((K G))$ such that
  $ zeta(g) equiv 1 quad (mod P) $
  for all $g in G$.
]<lem:k-elementary-induction-unity-modulo-prime>

#proof[
  From each $K$-conjugate class of $p$-regular elements of $G$ pick one
  representative, and let ${a_1,dots,a_l}$ be the set of elements thus obtained.
  Then $a_i$ and $a_j$ are not $K$-conjugate for $i != j$, and, further, the
  $p$-regular component of any element of $G$ is $K$-conjugate to some $a_i$.
  For each $i$, $1 <= i <= l$, we may find [by Lemma
  @lem:k-elementary-regular-class-function] a function $phi_i in v_R lr((K G))$
  such that
  $
    phi_i lr((a_i)) equiv 1 quad (mod P) \
    phi_i lr((a_j)) = 0, quad j != i.
  $
  Set $zeta = phi_1 + dots + phi_l$, so that
  $ zeta(a_i) equiv 1 quad (mod P) $
  for all $i$. But for any $g in G$, let $g_1$ be its $p$-regular component, and
  suppose that $g_1 scripts(tilde.op)_K a_i$. Then
  $ zeta(g) equiv zeta(g_1) = zeta(a_i) equiv 1 quad (mod P), $
  and the lemma is proved.
]

By the remarks preceding Lemma @lem:k-elementary-regular-class-function, we see
that in order to prove the Witt-Berman theorem we must show that
$zeta^((1)) in v_R lr((K G))$.
#source(322)
As in § @sec:brauers-theorem-on-induced-characters, this will be established if
we show that for each $p$ dividing $[G:1]$ we have
$t_p zeta^((1)) in v_R lr((K G))$, where $[G:1] = p^e t_p$, $p divides.not t_p$.
Letting $zeta$ be the function defined in the preceding lemma, we find easily by
induction on $r$ that
$ {zeta(g)}^(p^r) equiv 1 quad (mod P^r), quad g in G, r = 1,2,dots. $
The construction of the function $zeta$ is independent of the particular prime
ideal divisor $P$ of $p$ which we have chosen, and so the above holds for each
such $P$. Hence for sufficiently large $r$, we have
$ {zeta(g)}^(p^r) equiv 1 quad (mod p^e R), quad g in G. $
Set $psi = t_p (1-zeta^(p^r)) in char_R lr((K G))$. Since we already know that
$t_p zeta^(p^r) in v_R lr((K G))$ [because $zeta in v_R lr((K G))$], we may
conclude that also $t_p zeta^((1)) in v_R lr((K G))$ once we can show that
$psi in v_R lr((K G))$. The remainder of the proof is devoted to establishing
this fact.

Let $a_1,dots,a_t$ be representatives of the $K$-conjugate classes of $G$. For
each $j$, $1 <= j <= t$, we construct the function $xi_j$ defined on $[a_j]$ as
in the proof of Theorem @th:k-irreducible-count-k-conjugacy-classes. Then we
know that each $xi_j^G in v_R lr((K G))$, and we have shown that $xi_j^G$
vanishes on all elements of $G$ which are not $K$-conjugate to $a_j$. An easy
computation, carried out in the proof of Lemma
@lem:k-elementary-regular-class-function in a slightly more general situation,
shows that
$ xi_j^G lr((a_j)) = [N_j:1], $<eq:k-cyclic-induction-normalizer-value>
where $N_j$ is the $K$-normalizer of $a_j$ in $G$.

We now claim that
$ psi = sum_(j=1)^t frac(psi(a_j), [N_j:1]) xi_j^G. $
<eq:k-elementary-induction-class-expansion>
Since $psi$ and each $xi_j^G$ are constant on $K$-conjugate classes, it is
enough to verify that this holds for each $a_i$; this, in turn, is obvious from
formula @eq:k-cyclic-induction-normalizer-value. But we also know that
$ psi(a_j) = t_p (1-{zeta(a_j)}^(p^r)) equiv 0 quad (mod [G:1] R), $
and so each of the coefficients in the sum on the right-hand side of
@eq:k-elementary-induction-class-expansion lies in $R$. This shows that
$psi in v_R lr((K G))$ and completes the proof of the Witt-Berman theorem.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Prove that a class function $theta$ on $G$ lies in the ring $char(K G)$ of
  #source(323)
  generalized $K$-characters of $G$ if and only if $theta|H$ is a generalized
  $K$-character of $H$ for each $K$-elementary subgroup $H$ of $G$.
]<exc:k-character-elementary-restriction-criterion>

#exercise[
  (Solomon [@bib:Solomon1958], [@bib:Solomon1961].) A complex character $chi$ of
  $G$ is said to _lie in $K$_ if $chi(g) in K$ for all $g in G$. A _generalized
  character lying in $K$_ is a sum $sum a_i chi_i$, $a_i in Z$, ${chi_i}$
  characters lying in $K$. Let $char' lr((K G))$ be the ring of all generalized
  characters of $G$ which lie in $K$. Prove that
  $ char' lr((K G)) = sum_H {char' lr((K H))}^G, $
  the sum extending over all $K$-elementary subgroups $H$ of $G$.

  Show also that for $theta in cf(G)$, we have $theta in char' lr((K G))$ if and
  only if $theta|H in char' lr((K H))$ for every $K$-elementary subgroup $H$ of
  $G$.
]<exc:k-valued-character-elementary-induction>
