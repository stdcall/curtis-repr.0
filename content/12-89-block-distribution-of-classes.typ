#import "main-defs.typ": *
#import "statements.typ": *

== Block Distribution of Classes <sec:block-distribution-of-classes>
#idx(
  "Block distribution of classes",
  target: [@sec:block-distribution-of-classes],
)

#source(649)
We shall give here Brauer's method of assigning $p$-regular classes of $G$ to
the blocks of $overline(K)G$. This method yields new proofs of some of the
earlier results, and in some cases gives significant improvements of those
results. We continue to use the notation of
§§@sec:orthogonality-relations-modular-characters through
@sec:the-defect-of-a-block.

We had defined
$ bold(Phi) = (phi_j^((i)))^(r times r) $
<eq:block-distribution-brauer-character-matrix>
and had proved in §@sec:orthogonality-relations-modular-characters that
$bold(Phi)$ is unimodular over $R_P$. The Brauer characters
$phi^((1)),dots,phi^((r))$ were assigned to the blocks $B_1,dots,B_t$ of
$overline(K)G$ so that the first $y_1$ of them belong to $B_1$, the next $y_2$
to $B_2$, and so on, with
$ y_1 + dots + y_t = r. $
The Laplace expansion of $det bold(Phi)$ gives
$ det bold(Phi) = sum plus.minus Delta_1 dots Delta_t $
where $Delta_j$ denotes the general $y_j$-rowed minor of $bold(Phi)$ formed by
using entries in those rows where $phi^((i)) in B_j$. Since
$det bold(Phi) in.not P$, at least one term $Delta_1 dots Delta_t$ is a unit in
$R_P$. Renumbering the classes if need be, we may hereafter assume that
$Delta_1,dots,Delta_t$ are principal minors of $bold(Phi)$. Thus
$
  bold(Phi) = mat(
    delim: "[", bold(Phi)_(1 1), dots.h, bold(Phi)_(1 t);
    dots.v, dots.c, dots.v; bold(Phi)_(t 1), dots.h, bold(Phi)_(t t)
  )
$
where each $bold(Phi)_(j j)$ is a $y_j times y_j$ matrix unimodular over $R_P$.
We shall say that the $y_j$ $p$-regular classes of $G$ whose subscripts appear
in $bold(Phi)_(j j)$ _belong_ to the block $B_j$. This distribution of classes
is usually _not_ unique, and in what follows we deal with some fixed
distribution. We write $frak(C)_i in B_j$ to indicate that $frak(C)_i$ belongs
to $B_j$.

As usual, let $h_i =$ defect of $frak(C)_i$. From
@eq:cartan-p-elementary-divisors and @th:cartan-determinant-p-power we have
$ op("el. div.") bold(C) = {p^(h_1),dots,p^(h_r)} $
<eq:cartan-elementary-divisors-class-defects>
and thus
$ det bold(C) = product_(i=1)^r p^(h_i). $
Now we show that the contribution to $det bold(C)$ from $bold(C)_j$ comes from
the classes belonging to $B_j$.

#source(650)
#theorem[
  For each block $B_j$, we have
  $ op("el. div.") bold(C)_j = {p^(h_i):frak(C)_i in B_j}. $
]<th:block-cartan-elementary-divisors-class-defects>

#proof[
  We shall begin by proving that
  $ det bold(C)_j >= product_(frak(C)_i in B_j) p^(h_i), quad 1 <= j <= t. $
  <eq:block-cartan-determinant-class-defect-bound>
  From this, it will follow by use of
  @eq:cartan-elementary-divisors-class-defects that equality must hold. For the
  moment, set
  $ bold(L)_j = lr((eta_k^((i))/n_k))_(eta^((i)) in B_j\, frak(C)_k in B_j). $
  Theorem @th:principal-character-value-valuation-bound shows that each entry of
  $bold(L)_j$ lies in $R_P$, and thus also $det bold(L)_j in R_P$. On the other
  hand,
  $
    bold(L)_j = bold(C)_j bold(Phi)_(j j)
    op("diag"){n_k^(-1):frak(C)_k in B_j},
  $
  <eq:block-principal-character-normalized-matrix>
  so that
  $
    det bold(L)_j = (det bold(C)_j)(det bold(Phi)_(j j))
    product_(frak(C)_k in B_j) n_k^(-1).
  $
  This at once implies @eq:block-cartan-determinant-class-defect-bound since
  $det bold(Phi)_(j j)$ is a unit in $R_P$. As we have remarked above, equality
  must hold in @eq:block-cartan-determinant-class-defect-bound, and consequently
  $bold(L)_j$ is unimodular over $R_P$. But then, from
  @eq:block-principal-character-normalized-matrix and
  @prop:diagonal-elementary-divisors, it follows that the elementary divisors of
  $bold(C)_j$ are just the powers of $p$ in ${n_k:frak(C)_k in B_j}$. This
  proves the result.
]

Using this, we may give a new proof of
@cor:block-defect-central-character-criterion. Suppose that $Z_i in B_j$ where
$B_j$ has defect $d_j$. By Lemma @lem:block-linear-character-low-class-defect,
we already know that $overline(omega)^((i)) lr((C_k)) = 0$ whenever $h_k < d_j$,
and we need prove only that $overline(omega)^((i)) lr((C_l)) != 0$ for some
$p$-regular class $frak(C)_l$ of defect $d_j$. We have
$ z_i omega^((i)) lr((C_k)) = zeta_k^((i)) g_k, $
which gives
$
  op("diag"){z_1,dots,z_s} dot
  (omega^((i)) lr((C_k)))^(s times r) =
  bold(D) bold(Phi) dot op("diag"){g_1,dots,g_r}.
$
Restricting ourselves to $Z$'s and $frak(C)$'s belonging to $B_j$, this yields
$
  op("diag"){z_i:Z_i in B_j} dot bold(Omega)_j =
  bold(D)_j bold(Phi)_(j j) dot op("diag"){g_i:frak(C)_i in B_j}
$
<eq:block-central-character-matrix-factorization>
where
$ bold(Omega)_j = (omega^((i)) lr((C_k)))_(Z_i in B_j\, frak(C)_k in B_j). $
Since $nu lr((z_i)) >= e-d_j$ for all $Z_i in B_j$, each entry on the left-hand
side of @eq:block-central-character-matrix-factorization is a multiple of
$p^(e-d_j)$. $bold(D)_j$ has maximal $p$-rank and $bold(Phi)_(j j)$ is
unimodular over $R_P$, and hence for each $i$ such that $frak(C)_i in B_j$ we
have $p^(e-d_j) divides g_i$. In other words, we have shown that
#source(651)
$
  nu lr((n_i)) <= d_j quad "if" thin frak(C)_i in B_j,
  d_j = "defect of" thin B_j.
$
<eq:block-class-defect-bound>
By Theorem @th:block-cartan-elementary-divisors-class-defects, this shows that
the maximal elementary divisor of $bold(C)_j$ is at most $p^(d_j)$. Using
Theorem @th:block-cartan-elementary-divisor-defect-bound we conclude that the
maximal elementary divisor of $bold(C)_j$ is precisely $p^(d_j)$. The above
discussion then shows that $overline(bold(Omega))_j != 0$, and so we must have
$overline(omega)^((l)) lr((C_k)) != 0$ for some $Z_l in B_j$ and some
$frak(C)_k in B_j$. Of necessity, $frak(C)_k$ has defect $d$. Finally, for any
$Z_i in B_j$, we have
$overline(omega)^((i)) lr((C_k)) = overline(omega)^((l)) lr((C_k)) != 0$, which
completes this new proof of @cor:block-defect-central-character-criterion.

The preceding discussion also gives

#theorem[
  The greatest elementary divisor of $bold(C)_j$ is $p^(d_j)$, and all other
  elementary divisors are $< p^(d_j)$.
]<th:block-cartan-unique-greatest-elementary-divisor>

#proof[
  We have already shown that $p^(d_j)$ is the greatest elementary divisor of
  $bold(C)_j$. If another elementary divisor were $p^(d_j)$, then after division
  by $p^(e-d_j)$, the right-hand side of
  @eq:block-central-character-matrix-factorization would have $P$-rank $>= 2$,
  and thus also $overline(bold(Omega))_j$ would have rank $>= 2$. But all the
  rows of $overline(bold(Omega))_j$ are the same, since
  $overline(omega)^((i)) = overline(omega)^((l))$ if $Z_i$ and $Z_l$ belong to
  $B_j$. Thus $overline(bold(Omega))_j$ has rank $1$, and the theorem is proved.
]

#corollary[
  Each block $B_j$ contains a $U_i$ with $nu lr((u_i)) = e$.
]<cor:block-minimal-projective-degree-valuation>

#proof[
  Use the preceding theorem together with the argument which proved
  @th:block-cartan-elementary-divisor-defect-bound.
]

_Remark._ We gave another proof of
@cor:block-minimal-projective-degree-valuation in §@sec:the-defect-of-a-block
[Corollary @cor:block-principal-degree-exact-sylow-valuation].

#corollary[
  If $d_j = 0$, then $bold(C)_j = (1)$.
]<cor:defect-zero-cartan-unit-matrix>

#proof[
  Theorem @th:block-cartan-unique-greatest-elementary-divisor shows that if
  $d_j = 0$ then $bold(C)_j$ has a single elementary divisor, equal to $1$.
]

_Remark._ This gives a new proof of Theorem @th:brauer-nesbitt-defect-zero.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Show that there exist $r$ characters $zeta^((i_1)),dots,zeta^((i_r))$ such
  that
  $
    mat(
      delim: "|", zeta_1^((i_1)), dots.h, zeta_r^((i_1));
      dots.v, dots.c, dots.v; zeta_1^((i_r)), dots.h, zeta_r^((i_r))
    )
    equiv.not 0 (mod P).
  $
]<exc:ordinary-character-regular-class-minor-unimodular>

#exercise[
  Let $zeta^((1)),dots,zeta^((n))$ be a set of distinct characters belonging to
  blocks of defect $0$. Show that there exist $n$ $p$-regular elements
  $a_1,dots,a_n in G$, lying in classes of defect $0$, such that
  $ det lr((zeta^((i)) lr((a_j)))) equiv.not 0 (mod P). $
]<exc:distinct-block-character-minor-unimodular>
