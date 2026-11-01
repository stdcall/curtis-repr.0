#import "main-defs.typ": *
#import "statements.typ": *

== Cartan Invariants and Decomposition Numbers
<sec:cartan-invariants-and-decomposition-numbers>
#idx(
  "Cartan invariants",
  target: [@sec:cartan-invariants-and-decomposition-numbers],
)
#idx(
  "Decomposition numbers",
  target: [@sec:cartan-invariants-and-decomposition-numbers],
)

Keeping the notation of the preceding section, we now make the simplifying
hypothesis that $K$ is a splitting field for $G$ and for all subgroups and
factor groups of $G$. This will surely be the case if $root(n, 1) in K$, where
$n$ is the exponent of $G$, but we do not really need this deep result for our
discussion, and can instead rely on Theorem
@th:group-algebra-number-splitting-field which guarantees the existence of such
an algebraic number field $K$. (In
§@ss:modular-decomposition-nonsplitting-appendix, we treat briefly the more
general case where $K$ need not be a splitting field for $G$, but most of the
discussion in this chapter will be restricted to the splitting field case.)

For the remainder of this chapter, we fix the following notation:

#numbered-table[
  #table(
    columns: (auto, auto, auto, auto, auto, auto),
    align: center,
    stroke: none,
    table.vline(x: 1),
    table.vline(x: 2),
    table.vline(x: 3),
    table.vline(x: 5),
    table.header(
      [Rep. space],
      [Matrix rep.],
      [Degree],
      [Brauer char.],
      [Ordinary char.],
      [Index set],
    ),
    table.hline(),
    $Z_i$, $bold(Z)_i$, $z_i$, [—], $zeta^((i))$, $1 <= i <= s$,
    $F_j$, $bold(F)_j$, $f_j$, $phi^((j))$, $overline(phi)^((j))$,
    $1 <= j <= r$,
    $U_j$, $bold(U)_j$, $u_j$, $eta^((j))$, $overline(eta)^((j))$,
    $1 <= j <= r$,
  )
]
<eq:modular-representation-character-notation>

Here $bold(Z)_1,dots,bold(Z)_s$ are a full set of inequivalent irreducible
$K$-representations of $G$. By Theorem
@th:principal-ideal-domain-integral-lattice we may choose these representations
so that each $bold(Z)_i$ is an $R_P$-representation of $G$, afforded by the
$R_P G$-module $Z_i$. Since $K$ is assumed to be a splitting field for $G$, each
$K G$-module $K Z_i$ is absolutely irreducible, and thus $s$ is the number of
conjugate classes of $G$.

In the above chart, $F_1,dots,F_r$ are a full set of non-isomorphic irreducible
$overline(K)G$-modules, and $U_1,dots,U_r$ are a full set of non-isomorphic
principal indecomposable submodules of $overline(K)G$. From
§@sec:principal-indecomposable-modules, we may write
$
  overline(K)G = overline(K)G dot epsilon_1 ⊕ dots
  ⊕ overline(K)G dot epsilon_m,
$
<eq:modular-group-algebra-primitive-decomposition>
where the summands are the principal indecomposable submodules of
$overline(K)G$, the ${epsilon_i}$ being orthogonal idempotents such that
$overline(1) = epsilon_1 + dots + epsilon_m$.
#source(605)
We have seen in @th:principal-indecomposable-simple-top and
@cor:irreducible-module-principal-indecomposable-top that we may number the
${epsilon_j}$ so that
$
  U_j = overline(K)G dot epsilon_j,
  quad F_j = (overline(K)G dot epsilon_j)/((rad overline(K)G)epsilon_j),
  quad 1 <= j <= r.
$
From our earlier results \[Theorems
@th:split-composition-factor-idempotent-multiplicity and
@th:frobenius-split-multiplicity\], we have at once,

#theorem[
  Let $overline(K)$ be a splitting field for $G$. For each $i$, $1 <= i <= r$,
  exactly $u_i$ of the composition factors of the left regular module
  $lmodule(overline(K)G, overline(K)G)$ are isomorphic to $F_i$, and exactly
  $f_i$ of the summands in @eq:modular-group-algebra-primitive-decomposition are
  isomorphic to $U_i$. For any $overline(K)G$-module $M$, the number of
  composition factors of $M$ which are isomorphic to $F_i$ is just
  $(epsilon_i M:overline(K))$.
]<th:split-modular-regular-multiplicities>

_Remark._ As we shall see in a moment \[Corollary
@cor:residue-field-splitting\], the hypothesis that $overline(K)$ is a splitting
field is automatically satisfied if $K$ is a splitting field for $G$.

For $1 <= i <= s$, we let $overline(Z)_i = Z_i slash P Z_i =
overline(K)G$-module. We may write
$
  overline(Z)_i approx sum_(j=1)^r d_(i j)F_j,
  quad 1 <= i <= s,
$
<eq:modular-reduction-decomposition-numbers>
indicating thereby the composition factors of each $overline(Z)_i$. We call the
non-negative integers ${d_(i j)}$ the #idx(
  "Decomposition numbers",
  "definition of",
)_decomposition numbers_ of $K G$ with respect to $P$, and define the #idx(
  "Decomposition matrix",
  "definition of",
)_decomposition matrix_ $bold(D) = (d_(i j))$, an $s times r$ matrix.

For a matrix $bold(X)$ over $Z$, we define the #idx(
  "$p$-rank for a matrix $X$ over $Z$",
)_$p$-rank_ of $bold(X)$ to be the rank of the matrix $overline(bold(X))$ whose
entries are in $Z slash p Z$.

#theorem(title: [Brauer [@bib:Brauer1935]])[
  If both $K$ and $overline(K)$ are splitting fields for $G$, then $r$ (the
  number of non-isomorphic irreducible $overline(K)G$-modules) coincides with
  the number of $p$-regular classes in $G$, and $bold(D)$ has $p$-rank $r$.
]<th:modular-class-count-decomposition-rank>
#idx("Brauer theorem", target: [@th:modular-class-count-decomposition-rank])

#proof[
  Let $n$ be the exponent of $G$. Replacing $K$ by $K(root(n, 1))$ does not
  affect the matrix $bold(D)$, nor does it alter the hypotheses of the theorem.
  For the remainder of the proof, we may therefore assume that
  $root(n, 1) in K$.

  Let $frak(C)_1,dots,frak(C)_t$ denote the $p$-regular classes of $G$. In
  @cor:modular-irreducible-count-p-regular-bound we showed that $r <= t$, and we
  now prove $t <= r$. In the proof of Lemma
  @lem:elementary-induction-unity-modulo-prime we showed the existence of
  generalized characters $xi_1,dots,xi_t in char_R (G)$ such that for each $i$,
  $1 <= i <= t$, we have
  #source(606)
  $
    cases(
      xi_i lr((x)) in Z\, quad & x in G,
      xi_i lr((x)) equiv 1 quad (mod p)\, quad & x in frak(C)_i,
      xi_i lr((x)) = 0\, quad & x in frak(C)_j\, j != i\, 1 <= j <= t.
    )
  $
  <eq:modular-class-separating-generalized-characters>
  Now each $xi_i$ is an $R$-linear combination of $zeta^((1)),dots,zeta^((s))$,
  and so each $overline(xi)_i$ is a $overline(K)$-linear combination of the
  ${overline(zeta)^((i))}$ and hence also of the
  ${overline(phi)^((j)): 1 <= j <= r}$. But by
  @eq:modular-class-separating-generalized-characters we see that
  ${overline(xi)_1,dots,overline(xi)_t}$ are linearly independent over
  $overline(K)$, and so necessarily $t <= r$. This completes the proof that
  $t = r$.

  Now suppose that $overline(bold(D))$ has rank less than $r$. Then at most
  $r-1$ of the characters ${overline(zeta)^((i)): 1 <= i <= s}$ are linearly
  independent over $overline(K)$, and thus the same is true for
  ${overline(xi)_1,dots,overline(xi)_t}$. This is impossible, and therefore
  $bold(D)$ has $p$-rank $r$.
]

#corollary[
  If $K$ is a splitting field for $G$, then so is $overline(K)$.
]<cor:residue-field-splitting>

#proof[
  From Chapter @ch:splitting-fields-and-separable-algebras, we know that there
  exists a finite extension field $overline(L)$ of $overline(K)$ which is a
  splitting field for $G$. We may find an algebraic number field $L$ containing
  $K$ whose residue class field (relative to some prime ideal containing $P$) is
  precisely $overline(L)$. Let $overline(phi)^((1)),dots,overline(phi)^((r))$ be
  the characters of the non-isomorphic irreducible $overline(L)G$-modules. To
  prove that $overline(K)$ is a splitting field for $G$ it suffices, in view of
  Theorem @th:finite-character-field-splitting, to show that for each $x in G$
  and each $i$ $(1 <= i <= r)$, we have
  $overline(phi)^((i)) lr((x)) in overline(K)$.

  Now let the ${zeta^((j))}$ be defined as in
  @eq:modular-representation-character-notation. They are also a full set of
  irreducible $L G$-characters, and we may write
  @eq:modular-reduction-decomposition-numbers just as before, where now the
  underlying fields are $L$ and $overline(L)$. Since both of these fields are
  splitting fields for $G$, the preceding theorem shows that the decomposition
  matrix $bold(D)$ has maximal $p$-rank, and thus we may solve the equations
  $
    overline(zeta^((i))) = sum_(j=1)^r overline(d)_(i j)
    overline(phi)^((j)), quad 1 <= i <= s,
  $
  for ${overline(phi)^((j))}$ in terms of the ${overline(zeta)^((i))}$, with
  coefficients from $G F(p)$. Since
  $overline(zeta)^((i)) lr((x)) in overline(K)$ for all $x in G$, this shows
  that also $overline(phi)^((j)) lr((x)) in overline(K)$ for all $x in G$, and
  completes the proof.
]

(Let us discuss briefly the way in which $bold(D)$ depends upon the prime $p$.
On the one hand, if we replace the ${Z_i}$ by other representations which are
$K$-equivalent to them, we know from Theorem
@th:modular-reduction-composition-factor-independence that the composition
factors of the ${overline(Z)_i}$ are unchanged, and thus also $bold(D)$ is
unchanged. On the other hand, we may ask what happens if instead of the prime
ideal $P$ we use another prime ideal
#source(607)
$P'$ of $R$ such that $P'$ contains $p$. If we make the simplifying assumption
that $K$ is a _normal_ extension of $Q$, then from Theorem
@th:ideal-conjugates-product it follows readily that there exists an
automorphism $sigma$ of $K$ which carries $P$ onto $P'$. This automorphism
induces an isomorphism of $R slash P$ onto $R slash P'$. On the other hand, the
modules ${Z_i^sigma}$ are a full set of irreducible $R_(P')G$-modules, and
$ Z_i^sigma slash P' Z_i^sigma ≅ Z_i slash P Z_i, $
so that relative to these modules ${Z_i^sigma}$, we obtain the same set of
decomposition numbers as before. Thus $bold(D)$ is unchanged if we number the
modules used for $P'$ in the manner described above.)

Our next basic notion is that of the Cartan invariants of the algebra
$overline(K)G$; these enumerate the composition factors of the principal
indecomposable submodules of $overline(K)G$. Set
$ U_i approx sum_(j=1)^r c_(i j)F_j, quad 1 <= i <= r, $
<eq:cartan-invariant-composition-factors>
and call the non-negative integers ${c_(i j)}$ the _Cartan invariants_ of
$overline(K)G$. The #idx("Cartan matrix")_Cartan matrix_ is
$bold(C) = (c_(i j))$, an $r times r$ matrix over $Z$.

In order to obtain a relation between the Cartan matrix $bold(C)$ and the
decomposition matrix $bold(D)$, it will be necessary to work for a while with
the $P$-adic completion $K^*$ of $K$. Let $R^*$ be the ring of $P$-adic integers
in $K^*$, and $P^*$ the unique maximal ideal in $R^*$. For $1 <= i <= s$, define
$Z_i^* = R^* Z_i$, so that $Z_1^*,dots,Z_s^*$ are a full set of non-isomorphic
irreducible $R^* G$-modules, and each $K^* Z_i^*$ is an absolutely irreducible
$K^* G$-module. We have further
$ Z_i^* slash P^* Z_i^* ≅ Z_i slash P Z_i = overline(Z)_i. $
Thus, if we work with the ground field $K^*$ rather than $K$, the matrices
$bold(C)$ and $bold(D)$ are exactly as before.

The main result of this section is as follows:

#theorem(title: [Brauer [@bib:Brauer1939a], Brauer and Nesbitt
  [@bib:Brauer1941e], Nakayama [@bib:Nakayama1938a]])[
  The Cartan matrix $bold(C)$ and the decomposition matrix $bold(D)$ are related
  by the equation
  $ bold(C) = attach(bold(D), tl: t) dot bold(D). $
]<th:cartan-decomposition-matrix-relation>

#proof[
  We have shown#footnote(numbering: _ => "†")[
    See Theorem @th:orthogonal-idempotent-decomposition-lifting. This part of
    §@sec:projective-modules-local-theory can be read independently of the rest
    of §@sec:projective-modules-local-theory. As a matter of fact, since we are
    assuming here that $K$ is a splitting field for $G$, it follows from
    @lem:completion-lattice-descent that the idempotents $e_1,dots,e_m$ may be
    chosen from $R_P G$, and so we could avoid passing to the $P$-adic
    completion.
  ] that there exist orthogonal idempotents $e_1,dots,e_m in R^* G$ such that
  $
    1 = e_1 + dots + e_m, quad
    overline(e)_1 = epsilon_1,dots,overline(e)_m = epsilon_m,
  $
  #source(608)
  where the bars indicate the passage from $R^* G$ to $overline(K)G$. Then we
  have
  $ K^* G = K^* G dot e_1 ⊕ dots ⊕ K^* G dot e_m. $
  By Theorem @th:idempotent-hom-space-dimension, the multiplicity $a_(i j)$ of
  $K^* Z_i^*$ as composition factor of $K^* G dot e_j$ is equal to the dimension
  $(e_j K^* Z_i^*:K^*)$. Therefore $a_(i j)$ also equals the number of elements
  in an $R^*$-basis for $e_j Z_i^*$. But
  $overline(e_j Z_i^*) = epsilon_j overline(Z)_i$, and thus
  $ a_(i j) = (epsilon_j overline(Z)_i:overline(K)). $
  By Theorem @th:split-modular-regular-multiplicities, the above dimension
  $(epsilon_j overline(Z)_i:overline(K))$ is the same as the multiplicity
  $d_(i j)$ of $F_j$ as composition factor of $overline(Z)_i$. This shows that
  $a_(i j) = d_(i j)$, and consequently
  $
    K^* G dot e_j approx sum_(i=1)^s d_(i j)(K^* Z_i^*),
    quad 1 <= j <= m.
  $
  Passing to the associated $overline(K)G$-modules, we have \[by Theorem
  @th:modular-reduction-composition-factor-independence\]
  $
    U_j approx sum_(i=1)^s d_(i j)overline(Z)_i
    = sum_(i=1)^s sum_(k=1)^r d_(i j)d_(i k)F_k,
    quad 1 <= j <= m.
  $
  Therefore
  $ c_(j k) = sum_(i=1)^s d_(i j)d_(i k), $
  which proves the theorem.
]

#corollary[$bold(C)$ is a symmetric matrix.]
<cor:cartan-matrix-symmetry>

#illustration(numbered: false)[
  Let $G$ be a $p$-group, and let $bold(Z)_1,dots,bold(Z)_s$ be the irreducible
  $K$-representations of $G$. By Exercise
  @exc:p-group-algebra-principal-indecomposable, there is only one irreducible
  $overline(K)$-representation $bold(F)_1$, and only one principal
  indecomposable representation $bold(U)_1$. Then
  $ d_(i 1) = z_i, quad 1 <= i <= s, $
  and we have
  $
    attach(bold(D), tl: t)bold(D) = sum_(i=1)^s z_i^2
    = [G:1] = c_(1 1),
  $
  which is exactly the statement of Theorem
  @th:cartan-decomposition-matrix-relation in this special case.
]<exm:p-group-cartan-decomposition-matrices>

=== Appendix A <ss:modular-decomposition-nonsplitting-appendix>

Let us see what happens when we drop the assumption that $K$ and $overline(K)$
are splitting fields for $G$. We define the ${F_j}$ and ${U_j}$ just
#source(609)
as before, keeping the notation
@eq:modular-group-algebra-primitive-decomposition, and again define the
${c_(i j)}$ by @eq:cartan-invariant-composition-factors. The decomposition
numbers ${d_(i j)}$ will be defined in a different manner, however. Let $K^*$ be
the $P$-adic completion of $K$, and let $Z_1^*,dots,Z_t^*$ be a full set of
non-isomorphic irreducible $R^* G$-modules. (We no longer have a relation
$Z_i^* = R^* Z_i$, since in going from $K$ to $K^*$ an irreducible $K G$-module
may become reducible.) Now define the decomposition numbers ${d_(i j)}$ by
$
  overline(Z_i^*) = Z_i^* slash P^* Z_i^*
  approx sum_(j=1)^r d_(i j)F_j, quad 1 <= i <= t.
$
Then the decomposition matrix $bold(D) = (d_(i j))$ is a $t times r$ matrix.

Paralleling the proof of Theorem @th:cartan-decomposition-matrix-relation,
define the orthogonal idempotents ${e_j}$ just as before. The multiplicity
$a_(i j)$ of $K^* Z_i^*$ as composition factor of $K^* G dot e_j$ is now given
by \[see Theorems @th:idempotent-hom-space-dimension and
@th:perfect-field-composition-factor-multiplicity\]
$ a_(i j) = (e_j K^* Z_i^*:K^*) slash r_i, $
where
$
  r_i = (Delta^((i)):K^*), quad
  Delta^((i)) = Hom_(K^* G) (K^* Z_i^*,K^* Z_i^*).
$
(Thus, $Delta^((i))$ is the division algebra over $K^*$ associated with the
irreducible module $K^* Z_i^*$.)

As before, we have
$ (e_j K^* Z_i^*:K^*) = (epsilon_j overline(Z)_i^*:overline(K)). $
By the results of §§@sec:principal-indecomposable-modules and
@sec:frobenius-and-quasi-frobenius-algebras, the multiplicity $d_(i j)$ of $F_j$
as composition factor of $overline(Z)_i^*$ is
$ d_(i j) = (epsilon_j overline(Z)_i^*:overline(K)) slash s_j $
where
$
  s_j = (Omega^((j)):overline(K)), quad
  Omega^((j)) = Hom_(overline(K)G) (F_j,F_j), quad 1 <= j <= r.
$
Thus
$ a_(i j) = (s_j d_(i j))/r_i, quad 1 <= i <= t, 1 <= j <= r, $
and we have
$
  K^* G dot e_j approx sum_(i=1)^t (s_j d_(i j))/r_i K^* Z_i^*,
  quad 1 <= j <= r.
$
Passing to the associated $overline(K)G$-modules, we obtain
$ U_j approx sum_(i=1)^t (s_j d_(i j))/r_i sum_(k=1)^r d_(i k)F_k. $
This yields
#source(610)
$
  c_(j k) = sum_(i=1)^t (s_j d_(i j)d_(i k))/r_i,
  quad 1 <= j,k <= r.
$

=== Appendix B <ss:modular-class-count-alternate-proof>

Since Theorem @th:modular-class-count-decomposition-rank is of such basic
importance, it is of interest to give an alternate proof due to Brauer
[@bib:Brauer1956, I] which does not depend on induced characters. Let $E$ be the
algebraic closure of $overline(K)$, so that by Theorem
@th:splitting-field-extension, the modules $F_1^E,dots,F_r^E$ are a full set of
non-isomorphic irreducible $E G$-modules. (We are assuming here that
$overline(K)$ is a splitting field for $G$.)

Define $S$ to be the $E$-subspace of $E G$ generated by
${x y - y x: x,y in E G}$. It is easily verified that $S$ consists precisely of
those sums $sum_(x in G) alpha_x x$, $alpha_x in E$, such that, for each
conjugate class $frak(C)$ of $G$, $sum_(x in frak(C)) alpha_x = 0$. The subspace
$S$ will not (in general) be an ideal in $E G$. For $x,y in E G$, we have
$
  (x+y)^p = x^p + x^(p-1)y + x^(p-2)y x + dots
  + x y x^(p-2) + y x^(p-1) + dots + y^p.
$
However
$
  x^(p-1)y equiv x^(p-2)y x equiv dots equiv y x^(p-1)
  quad (mod S),
$
and so
$ sum_(a=1)^p x^(p-a)y x^(a-1) equiv 0 quad (mod S). $
Continuing in this way, we obtain
$ (x+y)^p equiv x^p + y^p quad (mod S), quad x,y in E G. $
<eq:p-power-additivity-mod-commutators>
In particular, for $x,y in E G$,
$
  (x y - y x)^p equiv x {y(x y)^(p-1)} - {y(x y)^(p-1)}x
  equiv 0 quad (mod S),
$
<eq:commutator-p-power-mod-commutators>
so that $S$ is closed under the operation of raising to the $p$th power. Next we
define
$ T = {x in E G: x^(p^m) in S "for some" m > 0}. $
By @eq:p-power-additivity-mod-commutators and
@eq:commutator-p-power-mod-commutators, we see that $T$ is an $E$-subspace of
$E G$ which contains $S$.

Now let $x_1,dots,x_t in G$ be representatives chosen from the $t$ $p$-regular
classes of $G$. We shall show that $(E G slash T:E) = t$ by proving that the
images of $x_1,dots,x_t$ in $E G slash T$ form an $E$-basis for $E G slash T$.
To begin with, any $x in G$ is expressible as $x = x' x''$, $x'$ $p$-regular,
$x''$ $p$-singular, $x' x'' = x'' x'$. Setting the order of $x''$ equal to $q$,
a
#source(611)
power of $p$, we have
$ (x-x')^q equiv x^q - x'^q equiv 0 quad (mod S), $
and so $x equiv x' (mod T)$. Furthermore, conjugate elements of $G$ are
congruent mod $T$. Thus every element of $E G$ is congruent mod $T$ to a sum
$sum_(i=1)^t alpha_i x_i$, $alpha_i in E$, which shows that
$(E G slash T:E) <= t$. To prove equality, we must show that
$sum alpha_i x_i in T$ implies that each $alpha_i = 0$. Now if
$sum alpha_i x_i in T$, then ${sum alpha_i x_i}^(p^m) in S$ for all sufficiently
large $m$. Since each $x_i$ is $p$-regular, we may in fact choose $m$ so that
also
$ x_i^(p^m) = x_i, quad 1 <= i <= t. $
Then
$ sum_i alpha_i^(p^m)x_i in S, $
and since the ${x_i}$ lie in different conjugate classes of $G$, it follows from
the description of $S$ given above that each $alpha_i^(p^m)$ equals $0$. Thus
each $alpha_i = 0$, and so we have established that $t = (E G slash T:E)$.

Let $N = rad(E G)$, and consider $E G slash N$. The number of simple components
of $E G slash N$ coincides with the number of non-isomorphic irreducible
$E G$-modules. Thus we need show only that $E G slash N$ has precisely
$(E G slash T:E)$ simple components. We write
$ E G slash N = A_1 ⊕ dots ⊕ A_r, $
where the ${A_i}$ are the simple components of $E G slash N$, and where each
$A_i$ is a full matrix algebra $E_(f_i)$ over $E$. Define $tilde(S)$ and
$tilde(T)$ for the algebra $E G slash N$ in the same way as $S$ and $T$ are
defined for $E G$, and likewise define $S_i$ and $T_i$ for $A_i$. It is easily
seen that
$
  tilde(S) = S_1 ⊕ dots ⊕ S_r,
  quad tilde(T) = T_1 ⊕ dots ⊕ T_r.
$
On the other hand, the nilpotency of $N$ implies that $N subset T$, from which
one verifies that $T slash N = tilde(T)$. Thus
$
  E G slash T ≅ (E G slash N) slash (T slash N)
  ≅ A_1 slash T_1 ⊕ dots ⊕ A_r slash T_r,
$
and so
$ (E G slash T:E) = sum_(i=1)^r (A_i slash T_i:E). $
To complete the proof, we need only check that each $(A_i slash T_i:E)$ equals
$1$.

Now we have $A_i ≅ E_f$ (a full matrix algebra) and it is not hard to check that
$S_i$ consists precisely of those matrices in $E_f$ with zero
#source(612)
trace. Thus $(S_i:E) = f^2 - 1$. From
$ A_i supset T_i supset S_i, $
we have thus either $T_i = S_i$ or $T_i = A_i$. But $e_(1 1) in A_i$ and
$e_(1 1) in.not T_i$, so $T_i = S_i$. Hence $(A_i slash T_i:E) = 1$, and the
proof is complete.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  If $U_i != F_i$, prove that $c_(i i) > 1$.
  #hint[@exc:symmetric-algebra-principal-indecomposable-socle][
    Let $U_i = overline(K)G epsilon_i$. Then $U_i$ has a unique maximal
    submodule $M_i$ such that $U_i slash M_i ≅ F_i$. Since $overline(K)G$ is a
    quasi-Frobenius ring, it follows from the results of Chapters
    @ch:non-semi-simple-rings and @ch:frobenius-algebras that $U_i$ has a unique
    minimal submodule $S_i$. Using the fact that $overline(K)G$ is a symmetric
    algebra (see §@sec:centralizers-of-modules-over-symmetric-algebras), show
    that $epsilon_i S_i != 0$, and hence $S_i ≅ F_i$. Therefore $c_(i i) >= 2$.
  ] <hint:symmetric-algebra-principal-indecomposable-socle>
]<exc:symmetric-algebra-principal-indecomposable-socle>

#exercise[
  Show that $phi^((1)),dots,phi^((r))$ are linearly independent over $K$. Prove
  the same for $eta^((1)),dots,eta^((r))$.
]<exc:brauer-principal-indecomposable-characters-independent>
