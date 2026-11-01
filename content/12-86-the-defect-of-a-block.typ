#import "main-defs.typ": *
#import "statements.typ": *

== The Defect of a Block <sec:the-defect-of-a-block>

We keep the notation of the preceding sections, and recall that for $a in ZZ$ we
have defined $nu lr((a))$ by $p^(nu lr((a))) parallel a$. The formula
$
  nu lr((op("G.C.D."){a_1,dots,a_n})) =
  min_(1 <= i <= n) nu lr((a_i))
$
will be used frequently.

In §@sec:blocks we showed how the $R_P G$-modules $Z_1,dots,Z_s$ could be
assigned to the blocks $B_1,dots,B_t$ of $overline(K)G$. By Theorem
@th:irreducible-degree-divides-group-order, we know that each $z_i$ divides $g$,
and hence that $nu lr((z_i)) <= e$, $1 <= i <= s$, where $e = nu lr((g))$.

#idx("Block", "defect of", target: [@def:block-defect])
#idx("Defect of a block", target: [@def:block-defect])
#definition[
  Let $B_j$ be a block of $overline(K)G$. The _defect_ $d_j$ of $B_j$ is given
  by
  $ d_j = e - min_(Z_i in B_j) nu lr((z_i)). $
  <eq:block-defect-ordinary-degrees>
]<def:block-defect>

In other words, $p^(e-d_j) divides z_i$ for all $Z_i in B_j$, and
$p^(e-d_j+1) divides.not z_i$ for some $Z_i in B_j$. Clearly each $d_j >= 0$.

Let us show that the theory of blocks of defect $0$ is relatively uncomplicated.

#idx("Block", "of defect $0$", target: [@th:brauer-nesbitt-defect-zero])
#idx("Brauer-Nesbitt theorem", target: [@th:brauer-nesbitt-defect-zero])
#theorem(title: [Brauer and Nesbitt [@bib:Brauer1941e]])[
  If $nu lr((z_i)) = e$, then $Z_i$ belongs to a block of defect $0$. Each block
  of defect $0$ contains exactly one $U_i$, one $F_i$, and one $Z_i$, and in
  fact $overline(Z)_i = F_i = U_i$. For such a $Z_i$, we have
  $zeta^((i)) lr((x)) = 0$ for $p$-irregular $x$ in $G$.
]<th:brauer-nesbitt-defect-zero>

#proof[
  Let $nu lr((z_i)) = e$, and let $Z_i in B_j$. From
  @eq:lifted-block-simple-component-decomposition we have
  $ e_j = sum_(k=1)^(x_j) e_(j k), $
  and assume (to fix the notation) that $Z_i$ is afforded by a minimal left
  ideal in $K^* G dot e_(j 1)$. From @th:central-idempotent-character-formula,
  we have
  $ e_(j 1) = g^(-1) sum_(x in G) z_i zeta^((i)) lr((x^(-1))) x. $
  Since $nu lr((z_i)) = nu lr((g))$, we conclude that $e_(j 1) in R^* G$. But
  then, if $x_j > 1$,
  #source(626)
  $
    delta_j = overline(e)_j = overline(e)_(j 1) +
    overline(lr((sum_(2 <= k <= x_j) e_(j k))))
  $
  gives a decomposition of $delta_j$, which is impossible. Hence $x_j = 1$, so
  by @eq:block-ordinary-modular-character-count-bound also $y_j = 1$. Thus
  $bold(C)_j$ and $bold(D)_j$ are $1 times 1$ matrices, which already shows that
  $B_j$ has defect $0$, and that exactly one $Z_i$, $F_i$, and $U_i$ belong to
  $B_j$.

  We show further that $bold(C)_j = bold(D)_j = (1)$ if $B_j$ is a block of
  defect $0$. To prove this, it suffices to show that $overline(Z)_i$ is
  irreducible, where $Z_i in B_j$, for then $overline(Z)_i = F_i = U_i$. Suppose
  $overline(Z)_i$ were reducible; upon replacing $Z_i$ by
  $bold(X)^(-1) Z_i bold(X)$, with $bold(X)$ unimodular over $R^*$, we may take
  $
    bold(Z)_i lr((x)) =
    lr((alpha_(m n)^((i)) lr((x))))_(1 <= m,n <= z_i), quad x in G,
  $
  with the lower left-hand entry $alpha_(z_i 1)^((i)) lr((x)) in P$ for all
  $x in G$. From Exercise @exc:coordinate-function-expansion, we have
  $
    sum_(x in G) alpha_(z_i 1)^((i)) lr((x))
    alpha_(1 z_i)^((i)) lr((x^(-1))) = g slash z_i.
  $
  The left-hand side lies in $P$, whence so does $g slash z_i$. This cannot
  hold, because $nu lr((g)) = nu lr((z_i))$. Thus $overline(Z)_i$ must be
  irreducible.

  To complete the proof of the theorem, we use formula
  @eq:block-irregular-character-decomposition-vanishing for the block $B_j$.
  There is just one term in the summation, and for that term $d_(i m) = 1$, and
  so we deduce that $zeta^((i)) lr((x)) = 0$ for $p$-irregular $x in G$. This
  finishes the proof.
]

Let us obtain another characterization of the defect $d_j$ of the block $B_j$.
From §@sec:blocks, we know that $bold(D)_j$ has maximal $p$-rank $y_j$.
Furthermore, if ${Z_(j k): 1 <= k <= x_j}$ are the $Z$'s belonging to $B_j$, and
if ${F_(j k): 1 <= k <= y_j}$ are the $F$'s belonging to $B_j$, then from
@eq:block-ordinary-character-brauer-expansion we have
$
  mat(zeta^((j 1)) lr((x)); dots.v; zeta^((j x_j)) lr((x))) =
  bold(D)_j mat(phi^((j 1)) lr((x)); dots.v; phi^((j y_j)) lr((x))),
  quad x thin #[$p$-regular].
$
<eq:block-character-decomposition-vector>
Taking $x = 1$, we obtain
$
  mat(z_(j 1); dots.v; z_(j x_j)) =
  bold(D)_j mat(f_(j 1); dots.v; f_(j y_j)),
$
and from this (since $bold(D)_j$ has maximal $p$-rank), we conclude that
$
  nu lr((op("G.C.D.") lr((z_(j 1),dots,z_(j x_j))))) =
  nu lr((op("G.C.D.") lr((f_(j 1),dots,f_(j y_j))))).
$
#source(627)
This establishes the important formula:
$ d_j = e - min_(F_i in B_j) nu lr((f_i)), quad 1 <= j <= t, $
<eq:block-defect-modular-degrees>
which gives the defect of a block $B_j$ in terms of the set of $phi$'s belonging
to $B_j$.

Turning next to formula @eq:block-principal-character-expansions, let us
evaluate both sides at the identity element of $G$. We obtain at once
$
  mat(u_(j 1); dots.v; u_(j y_j)) =
  bold(C)_j mat(f_(j 1); dots.v; f_(j y_j)), quad 1 <= j <= t.
$
<eq:block-principal-degree-cartan-vector>
Set
$ a_j = nu lr((limits(op("G.C.D."))_(U_i in B_j) lr((u_i)))). $
By @cor:dickson-minimal-projective-degree-valuation, we have $a_j >= e$, and so
$
  a_j >= e >= e-d_j =
  nu lr((limits(op("G.C.D."))_(F_i in B_j) lr((f_i)))).
$
Using Exercise @exc:elementary-divisor-valuation-bound, we may conclude that
some elementary divisor of $bold(C)_j$ is $>= p^(a_j-(e-d_j))$, and this is
$>= p^(d_j)$. This proves

#theorem[
  If the block $B_j$ has defect $d_j$, then at least one elementary divisor of
  $bold(C)_j$ is $>= p^(d_j)$. #statement-comment[
    (We shall improve on this result in §@sec:block-distribution-of-classes.)
  ]
]<th:block-cartan-elementary-divisor-defect-bound>

We shall now define the defect of a conjugate class of $G$, and shall introduce
some notation which will be used for the remainder of the chapter.

#idx("Defect of a class", target: [@def:conjugate-class-defect])
#definition[
  For $1 <= i <= s$, let $frak(C)_i$ be a conjugate class of $G$. Let $x_i$
  denote an element of $frak(C)_i$, and set $N lr((x_i)) =$ normalizer of $x_i$
  in $G$. Let $n_i = [N lr((x_i)):1]$, $h_i = nu lr((n_i))$, and call $h_i$ the
  _defect_ of the class $frak(C)_i$. The number of elements in $frak(C)_i$ is
  $g_i = g slash n_i$ [see @eq:modular-character-matrix-notation].
]<def:conjugate-class-defect>

#theorem[
  The number of blocks of defect $d$ does not exceed the number of $p$-regular
  classes of $G$ of defect $>= d$.
]<th:block-defect-count-class-bound>

#proof[
  By Theorem @th:block-cartan-elementary-divisor-defect-bound, to each block
  $B_j$ of defect $d$ corresponds an elementary divisor of $bold(C)_j$ which is
  $>= p^d$. On the other hand, by @eq:cartan-p-elementary-divisors,
  $ op("el. div.") bold(C) = "powers of" thin p thin "in" thin {n_1,dots,n_r}. $
  Thus to each $B_j$ of defect $d$ corresponds (at least) one $n_i$ which is a
  multiple of $p^d$. This completes the proof.
]

#source(628)
#idx("Brauer-Nesbitt theorem", target: [@th:full-defect-block-class-count])
#theorem(title: [Brauer and Nesbitt [@bib:Brauer1941e]])[
  The number of blocks of defect $e$ equals the number of $p$-regular classes of
  defect $e$.
]<th:full-defect-block-class-count>

#proof[
  Since no class can have defect $> e$, it follows from Theorem
  @th:block-defect-count-class-bound that the number of blocks of defect $e$ is
  $<=$ the number of $p$-regular classes of defect $e$.

  On the other hand, we have from @eq:cartan-p-elementary-divisors
  $
    op("el. div.") lr((g bold(C)^(-1))) =
    "powers of" thin p thin "in" thin {g_1,dots,g_r},
  $
  so that the rank of $overline(g bold(C)^(-1))$ equals the number of
  $p$-regular classes of defect $e$. To complete the proof of the theorem, we
  need show only that the rank of $overline(g bold(C)^(-1))$ is $<=$ the number
  of blocks of defect $e$. By @eq:brauer-character-inverse-cartan-orthogonality
  we have $overline(g bold(C)^(-1)) = (overline(a)_(i j))$ where
  $
    overline(a)_(i j) = sum_(l=1)^r overline(g)_l
    overline(phi)_l^((i)) overline(phi)_(l *)^((j)).
  $
  <eq:reduced-cartan-inverse-character-sum>
  Let $F_i in B_n$; then $F_i$ is a composition factor of $overline(Z)_k$ for
  some $Z_k in B_n$. However,
  $
    overline(bold(Z))_k lr((C_l)) = psi_n lr((C_l)) bold(I)^(z_k)
    quad "for each" thin l,
  $
  where $psi_n$ is the linear character associated with the block $B_n$.
  Therefore
  $ bold(F)_i lr((C_l)) = psi_n lr((C_l)) bold(I)^(f_i), quad 1 <= l <= r, $
  and taking traces we obtain
  $
    overline(g)_l overline(phi)_l^((i)) = psi_n lr((C_l)) overline(f)_i,
    quad 1 <= l <= r, F_i in B_n.
  $
  <eq:modular-central-character-trace-value>
  We may thus rewrite @eq:reduced-cartan-inverse-character-sum as
  $
    overline(a)_(i j) & = overline(f)_i sum_(l=1)^r
                        psi_n lr((C_l)) overline(phi)_(l *)^((j)),
                        quad F_i in B_n, \
                      & = overline(f)_i S_j^((n)),
  $
  say. If both $F_i$ and $F_j$ belong to $B_n$, then using the symmetry of
  $g^(-1) bold(C)$ we get
  $
    overline(a)_(i j) = overline(f)_i overline(f)_j s_n,
    quad F_i,F_j in B_n,
  $
  where $s_n in overline(K)$ and $s_n$ depends only upon $n$. Therefore
  $overline(g bold(C)_n^(-1))$ equals $0$ unless $B_n$ has defect $e$, and has
  rank $<= 1$ when $B_n$ has defect $e$. Consequently the rank of
  $overline(g bold(C)^(-1))$ is at most equal to the number of blocks of defect
  $e$, and this completes the proof. [Another proof of Theorem
  @th:full-defect-block-class-count will be given in
  §@sec:block-distribution-of-classes.]
]

#source(629)
The remainder of this section deals with relations between defects of blocks of
$overline(K)G$ and defects of $p$-regular classes of $G$. The results given here
are due to Brauer [@bib:Brauer1956] and Osima [@bib:Osima1955], and the methods
used are those of Osima.

We have seen that to each block idempotent $delta_j$ of $overline(K)G$ there
corresponds a central idempotent $e_j in R^* G$ such that
$overline(e)_j = delta_j$. Furthermore, from
@eq:lifted-block-simple-component-decomposition, we know that $e_j$ is a sum of
those central idempotents of $K^* G$ which correspond to $zeta$'s belonging to
the block $B_j$. Since each such central idempotent is given explicitly in terms
of its character by Theorem @th:central-idempotent-character-formula, we have
$ e_j = g^(-1) sum_(Z_i in B_j) sum_(n=1)^s z_i zeta^((i)) lr((x_n^(-1))) C_n, $
where $x_n$ denotes an element in the class $frak(C)_n$. We rewrite the above as
$
  e_j = sum_(n=1)^s b_(j n) C_n,
  quad b_(j n) = g^(-1) sum_(Z_i in B_j) z_i zeta_(n *)^((i)).
$
<eq:block-idempotent-class-sum-coefficients>
To begin with, we shall show that $b_(j n)$ vanishes if the class $frak(C)_n$ is
not $p$-regular.

#lemma[
  For $p$-irregular classes $frak(C)_n$, we have $b_(j n) = 0$ for all $j$.
]<lem:block-idempotent-irregular-coefficients-zero>

#proof[
  Let $x$ be a $p$-irregular element of $G$, and take $y = 1$ in
  @eq:block-mixed-regular-irregular-character-orthogonality. The result follows
  at once.
]

Next we use @eq:block-ordinary-character-brauer-expansion and
@eq:block-principal-character-expansions to write (for $1 <= n <= r$)
$
  b_(j n) = g^(-1) sum_(Z_i in B_j) z_i
  lr({sum_(F_m in B_j) d_(i m) phi_(n *)^((m))}) =
  g^(-1) sum_(F_m in B_j) u_m phi_(n *)^((m)).
$
<eq:block-idempotent-principal-character-coefficients>
Since $nu lr((u_m)) >= e$ for all $m$, this shows that each $b_(j n) in R_P$,
and also that each $e_j in R_P G$.#footnote(numbering: _ => "*")[
  We could have predicted that $e_j in R_P G$ without this calculation because
  of @lem:completion-lattice-descent (see footnote to the proof of
  @th:cartan-decomposition-matrix-relation).
]

Let us now make use of the mappings ${omega^((k))}$ defined on the center of
$K G$ as in §@sec:blocks. We have [from
@eq:ordinary-central-character-trace-value]
$
  omega^((k)) lr((e_j)) & = sum_(n=1)^s b_(j n) omega^((k)) lr((C_n)) \
                        & = g^(-1) sum_(Z_i in B_j) sum_(n=1)^s
                          z_i zeta_(n *)^((i)) dot
                          (g_n zeta_n^((k))) / z_k.
$
Applying the orthogonality relation @eq:complex-class-row-orthogonality, this
yields
$
  omega^((k)) lr((e_j)) = cases(
    1\, quad & Z_k in B_j,
    0\, quad & Z_k in.not B_j
  ).
$
<eq:ordinary-central-character-block-idempotent>
#source(630)
Using this together with Lemma
@lem:block-idempotent-irregular-coefficients-zero, we have
$
  sum_(n=1)^r overline(b)_(j n) overline(omega^((k)) lr((C_n))) =
  cases(overline(1)\, quad & Z_k in B_j, 0\, quad & Z_k in.not B_j).
$
<eq:reduced-central-character-block-idempotent>
In terms of the linear character $psi_i$ associated with the block $B_i$, this
becomes
$
  sum_(n=1)^r overline(b)_(j n) psi_i lr((C_n)) =
  cases(0\, quad & i != j, overline(1)\, quad & i = j).
$
<eq:block-linear-character-idempotent-orthogonality>
As an immediate consequence of this we have the following improvement of
@cor:ordinary-same-block-central-character-criterion.

#theorem[
  $Z_k in B_j$ if and only if
  $
    sum_(n=1)^r overline(b)_(j n) overline(omega^((k)) lr((C_n))) =
    overline(1).
  $
  Two modules $Z_i$ and $Z_k$ belong to the same block if and only if
  $overline(omega)^((i)) lr((C_n)) = overline(omega)^((k)) lr((C_n))$,
  $1 <= n <= r$.
]<th:regular-class-block-central-character-criterion>

#corollary[
  Each block $B_j$ contains a $U_i$ for which $nu lr((u_i)) = e$.
]<cor:block-principal-degree-exact-sylow-valuation>

#proof[
  We already know that $nu lr((u_i)) >= e$ for all $i$, by
  @cor:dickson-minimal-projective-degree-valuation. If $nu lr((u_i)) > e$ for
  all $U_i in B_j$, then from
  @eq:block-idempotent-principal-character-coefficients we see that
  $overline(b)_(j n) = 0$ for all $n$, $1 <= n <= r$, which contradicts
  @eq:block-linear-character-idempotent-orthogonality.
]

#lemma[
  For $1 <= k <= r$, we have $overline(b)_(j k) = 0$ whenever $h_k > d_j$, where
  $h_k$ is the defect of the class $frak(C)_k$ (see @def:conjugate-class-defect)
  and $d_j$ is the defect of the block $B_j$.
]<lem:block-idempotent-coefficient-high-class-defect>

#proof[
  Fix $j$ and $k$, and suppose that $h_k > d_j$. From
  @eq:ordinary-central-character-trace-value, we have
  $ zeta_k^((i)) = n_k dot z_i/g dot omega^((i)) lr((C_k)); $
  for each $Z_i in B_j$ this yields
  $
    nu lr((n_k)) + nu lr((z_i slash g)) = h_k + nu lr((z_i)) - e >=
    h_k + (e-d_j) - e > 0,
  $
  which shows that $zeta_k^((i)) equiv 0 (mod P)$. But then each entry on the
  left-hand side of equation @eq:block-character-decomposition-vector lies in
  $P$, and, since $bold(D)_j$ has maximal $p$-rank, also each entry of the
  column vector on the right-hand side of
  @eq:block-character-decomposition-vector lies in $P$. Thus $phi_k^((l)) in P$
  for all $F_l in B_j$, and it follows from the second expression for $b_(j n)$
  in @eq:block-idempotent-principal-character-coefficients that also
  $b_(j k *) in P$. This completes the proof since $h_k = h_(k *)$.
]

#lemma[
  If the block $B_j$ has defect $d_j$, then $psi_j lr((C_k)) = 0$ whenever
  $h_k < d_j$.
]<lem:block-linear-character-low-class-defect>

#source(631)
#proof[
  We may choose $Z_i in B_j$ with $nu lr((z_i)) = e-d_j$. Then
  $ omega^((i)) lr((C_k)) = g/z_i dot 1/n_k zeta_k^((i)), $
  so $psi_j lr((C_k)) = overline(omega)^((i)) lr((C_k)) = 0$ whenever
  $h_k < d_j$.
]

By making use of the preceding two lemmas, we obtain an improved version of
Theorem @th:regular-class-block-central-character-criterion.

#theorem[
  Let $psi_i$ be the linear character associated with the block $B_i$. Suppose
  that $d_i = d_j$. Then
  $
    sum_(1 <= n <= r \ h_n=d_j) overline(b)_(j n) psi_i lr((C_n)) =
    cases(overline(1)\, quad & i=j, 0\, quad & i != j).
  $
  <eq:equal-defect-block-character-orthogonality>
]<th:equal-defect-block-character-orthogonality>

#proof[
  Since $d_i = d_j$, we find that $overline(b)_(j n) psi_i lr((C_n)) = 0$
  whenever $h_n != d_j$, by @lem:block-idempotent-coefficient-high-class-defect
  and @lem:block-linear-character-low-class-defect. Therefore
  $
    sum_(1 <= n <= r \ h_n=d_j) overline(b)_(j n) psi_i lr((C_n)) =
    sum_(n=1)^r overline(b)_(j n) psi_i lr((C_n)),
  $
  and the result follows from Theorem
  @th:regular-class-block-central-character-criterion.
]

#corollary[
  Suppose that $Z_i$ and $Z_k$ both belong to blocks of defect $d$. Then $Z_i$
  and $Z_k$ belong to the same block if and only if
  $overline(omega)^((i)) lr((C_n)) = overline(omega)^((k)) lr((C_n))$ for all
  $p$-regular classes $frak(C)_n$ of defect $d$.
]<cor:equal-defect-block-central-character-criterion>

#corollary[
  Let $B_j$ be a block of defect $d$. Then there exists a $p$-regular class
  $frak(C)_n$ of defect $d$ such that $overline(b)_(j n) psi_j lr((C_n)) != 0$.
]<cor:block-nonzero-equal-defect-class-coefficient>

#corollary[
  The module $Z_i$ belongs to a block of defect $d$ if and only if
  $omega^((i)) lr((C_k)) equiv 0 (mod P)$ whenever $h_k < d$, $1 <= k <= r$,
  whereas $omega^((i)) lr((C_l)) equiv.not 0 (mod P)$ for some $p$-regular class
  $frak(C)_l$ of defect $d$.
]<cor:block-defect-central-character-criterion>

#corollary[
  If $omega^((i)) lr((C_k)) equiv.not 0 (mod P)$ for some $p$-regular class
  $frak(C)_k$, then $Z_i$ belongs to a block of defect $<= h_k$.
]<cor:nonzero-central-character-block-defect-bound>

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $p^m$ be the greatest elementary divisor of $bold(C)_j$, and let
  $F_i in B_j$. Prove that $nu lr((phi_k^((i)))) >= nu lr((n_k)) - m$,
  $1 <= k <= r$, where $nu$ is extended from $QQ$ to $K$ so that
  $nu lr((p)) = 1$. Deduce further that for each $Z_l in B_j$, we have
  $nu lr((zeta_k^((l)))) >= nu lr((n_k)) - m$, $1 <= k <= r$.
]<exc:block-character-valuation-elementary-divisor-bound>

#exercise[
  In the notation of @eq:block-ordinary-modular-character-count-bound, show that
  $x_j = y_j$ if and only if $B_j$ is a block of defect $0$.
  #hint[@exc:square-block-decomposition-defect-zero][
    If $x_j = y_j$, then $bold(D)_j$ is a square matrix of determinant
    $plus.minus 1$, and so $abs(bold(C)_j) = 1$. By
    @th:block-cartan-elementary-divisor-defect-bound, this shows that $B_j$ has
    defect $0$.
  ]<hint:square-block-decomposition-defect-zero>
]<exc:square-block-decomposition-defect-zero>

#exercise[
  (Brauer and Nesbitt [@bib:Brauer1941e].) Using
  @eq:brauer-character-inverse-cartan-orthogonality with $i = k = 1$ and
  $phi^((1)) =$
  #source(632)
  1-character of $G$, show that the number $N$ of $p$-regular elements of $G$
  satisfies $N = g gamma_(1 1)$. The matrix $bold(C)$ is positive definite,
  which implies that $gamma_(1 1) >= 1/c_(1 1)$, with equality if and only if
  $c_(1 2) = dots = c_(1 r) = 0$. Hence $c_(1 1) >= g/N$, with equality if and
  only if $phi^((1))$ is the only $phi$ in its block $B_1$. By Exercise
  @exc:principal-block-single-character-normal-p-complement, the latter occurs
  if and only if $G$ contains a normal subgroup of index $p^e$, and in this case
  $c_(1 1) = p^e$.
]<exc:principal-block-cartan-invariant-regular-element-bound>
