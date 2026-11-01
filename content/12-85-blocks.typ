#import "main-defs.typ": *
#import "statements.typ": *

== Blocks <sec:blocks>
#idx("Block", target: [@sec:blocks])

Let us continue to use the notation of the preceding sections. The algebra
$overline(K)G$ satisfies both chain conditions, and so by Theorem
@th:block-indecomposable-two-sided-ideal-decomposition it can be expressed as
$ overline(K)G = B_1 ⊕ dots ⊕ B_t $
<eq:modular-group-algebra-block-decomposition>
where the ${B_i}$ are indecomposable two-sided ideals of $overline(K)G$. These
ideals ${B_i}$ are uniquely determined, and we refer to them as the #idx(
  "Block",
  "of $K G$",
)_blocks_ of $overline(K)G$. Correspondingly we have
$
  overline(1) = delta_1 + dots + delta_t,
  quad delta_i in B_i, B_i = overline(K)G dot delta_i,
$
<eq:modular-block-idempotent-decomposition>
where the ${delta_i}$ are a set of orthogonal central idempotents of
$overline(K)G$, called the #idx("Block idempotents")_block idempotents_ of
$overline(K)G$. From Theorem
@th:block-indecomposable-two-sided-ideal-decomposition (or Exercise
@exc:indecomposable-two-sided-ideal-decomposition), we know that every two-sided
ideal of $overline(K)G$ which is a direct summand of $overline(K)G$ is a sum of
blocks, and that every central idempotent of $overline(K)G$ is a sum of block
idempotents.

In the special case where $p ∤ g$, the blocks of $overline(K)G$ are just the
simple components of $overline(K)G$, and there is a one-to-one correspondence
between irreducible $overline(K)G$-modules and the simple components of
$overline(K)G$. We shall obtain, for the general case, a classification of the
${Z_i}$, ${F_i}$, and ${U_i}$ according to the blocks of $overline(K)G$. This
theory, due mainly to Brauer, will occupy our attention for the remainder of the
chapter.

As a general reference for the results of this chapter, we may list Brauer
[@bib:Brauer1956] and Osima [@bib:Osima1955]. In a recent paper, Rosenberg
[@bib:Rosenberg1961a] has given an independent treatment of part of the theory
of blocks.
#source(619)
His approach, which avoids the hypothesis that $K$ and $overline(K)$ are
splitting fields for $G$, contains different proofs of many of the results of
the next few sections. We may also remark that Osima has introduced the more
general concept of blocks of $K G$ relative to a subgroup $H$ of $G$. For a
discussion of this generalization, see Osima [@bib:Osima1952a],
[@bib:Osima1960b], and Iizuka [@bib:Iizuka1960a], [@bib:Iizuka1960b].

As we saw in §@sec:cartan-invariants-and-decomposition-numbers, we may write
$
  overline(K)G = overline(K)G dot epsilon_1 ⊕ dots
  ⊕ overline(K)G dot epsilon_m,
$
a direct sum of principal indecomposable modules of $overline(K)G$, numbered so
that $U_1 = overline(K)G dot epsilon_1,dots,
U_r = overline(K)G dot epsilon_r$ are a full set of non-isomorphic modules among
these summands. We showed in §@sec:blocks-principal-indecomposable-modules that
each $U_i$ is contained in some block $B_j$; we shall say that $U_i$ _belongs_
to the block $B_j$ in this case. From
§@sec:blocks-principal-indecomposable-modules, we have furthermore
$
  B_j = sum_(1<=i<=m \ overline(K)G dot epsilon_i subset B_j)
  overline(K)G dot epsilon_i,
  quad delta_j = sum_(1<=i<=m \ overline(K)G dot epsilon_i subset B_j)
  epsilon_i.
$
<eq:block-primitive-idempotent-sums>
Since $B_i B_j = 0$ for $i != j$, we note that
$overline(K)G dot epsilon_i subset B_j$ if and only if
$delta_j dot overline(K)G dot epsilon_i != 0$.

On the other hand, we have set
$
  F_i = overline(K)G dot epsilon_i slash (rad overline(K)G) dot epsilon_i,
  quad 1 <= i <= r.
$
Then $F_1,dots,F_r$ are a full set of non-isomorphic irreducible
$overline(K)G$-modules. From §@sec:blocks-principal-indecomposable-modules, we
know that different blocks have no common composition factor. Furthermore, for
$1 <= i <= r$, we know that $F_i$ is a composition factor of $U_i$, and so it is
also a composition factor of the block $B_j$ containing $U_i$. We shall assign
$F_i$ to the block $B_j$ whenever $F_i$ is a composition factor of $B_j$, or
equivalently, whenever $U_i subset B_j$. We say that $F_i$ _belongs_ to the
block $B_j$ in this case, and we use the notation $F_i in B_j$. Since left
multiplication by $delta_j$ is the identity operator on $B_j$, and is the zero
operator on $B_k$ for $k != j$, we have at once

#lemma[$F_i in B_j$ if and only if $bold(F)_i lr((delta_j)) = bold(I)$.]
<lem:irreducible-block-idempotent-test>

In order to assign the irreducible $K G$-modules ${K Z_i}$ to blocks, we again
make use of the $P$-adic completion $K^*$ of $K$, and set $Z_i^* = R^* Z_i$,
$1 <= i <= s$, so that the modules ${K^* Z_i^*}$ are a full set of
non-isomorphic irreducible $K^* G$-modules, and we have
$overline(Z_i^*) = overline(Z)_i$.

#theorem[
  For each $Z_i$, $1 <= i <= s$, there exists a block $B_j$ of $overline(K)G$
  such that all composition factors of $overline(Z)_i$ belong to $B_j$. (We
  shall say that $Z_i$ belongs to $B_j$ in this case and denote this by
  $Z_i in B_j$.)
]<th:ordinary-modular-composition-factors-single-block>

#proof[
  As we see from the remarks preceding the statement
  #source(620)
  of the theorem, we may work over $K^*$ without affecting our results. By using
  the technique of raising idempotents discussed in
  §@sec:projective-modules-local-theory (see in particular Exercise
  @exc:orthogonal-central-idempotent-lifting), we may find a set of orthogonal
  central idempotents#footnote(numbering: _ => "†")[
    These ${e_i}$ are not those used in Theorem
    @th:cartan-decomposition-matrix-relation.
  ] $e_1,dots,e_t in R^* G$ such that
  $
    1 = e_1 + dots + e_t,
    quad overline(e)_1 = delta_1,dots,overline(e)_t = delta_t.
  $
  (It will turn out later that each $e_i in R_P G$, as a matter of fact.) Then
  $ K^* G = sum_(j=1)^t K^* G dot e_j $
  <eq:lifted-modular-block-decomposition>
  gives a decomposition into two-sided ideals, and so each irreducible
  $K^* G$-module $K^* Z_i^*$ lies in some summand. If
  $K^* Z_i^* subset K^* G dot e_j$, then
  $ bold(Z)_i^* lr((e_j)) = bold(I). $
  But then $overline(bold(Z))_i^* lr((delta_j)) = overline(bold(I))$, and
  therefore also $bold(F)_k lr((delta_j)) = overline(bold(I))$ for each
  composition factor $F_k$ of $overline(Z)_i^*$. Then $F_k in B_j$ by
  @lem:irreducible-block-idempotent-test, and the theorem is proved.
]

Of great importance will be a second characterization of blocks by means of
certain maps defined on $overline(Lambda)$, the center of $overline(K)G$. A
_linear character_ on $overline(Lambda)$ is a non-zero map
$psi: overline(Lambda) arrow.r overline(E)$ ($=$ extension field of
$overline(K)$) such that
$
  psi(alpha x) = alpha psi(x),
  quad psi(x+x') = psi(x) + psi(x'),
  quad psi(x x') = psi(x)psi(x'),
$
$ alpha in overline(K), x,x' in overline(Lambda). $
(It will turn out in a moment that $overline(E) = overline(K)$ in our present
discussion.) The class sums $C_1,dots,C_s$ form a $overline(K)$-basis for
$overline(Lambda)$, and, to define a linear character $psi$ on
$overline(Lambda)$, we need only specify $psi(C_1),dots,psi(C_s)$. Since each
$C_k$, as element of the group ring $K G$, commutes with each $x in G$, it
follows that for each $i$ the matrix $bold(Z)_i lr((C_k))$ commutes with
${bold(Z)_i lr((x)): x in G}$. But $K$ is a splitting field for $G$, and so we
deduce (from Schur's lemma) that for some $omega^((i)) lr((C_k)) in K$,
$
  bold(Z)_i lr((C_k)) = omega^((i)) lr((C_k))bold(I)^((z_i)),
  quad 1 <= k <= s.
$
<eq:ordinary-central-character-class-sum-action>
Furthermore, each $omega^((i)) lr((C_k)) in R_P$ since $bold(Z)_i$ is an
$R_P$-representation of $G$. Extending $omega^((i))$ to a map on the center of
$K G$ by linearity, we have at once
$
  omega^((i)) lr((C_k C_l))
  = omega^((i)) lr((C_k))omega^((i)) lr((C_l)).
$
We now define $overline(omega)^((i)): overline(Lambda) arrow.r overline(K)$ by
setting
$
  overline(omega^((i)) lr((C_k))) = overline(omega)^((i)) lr((C_k)),
  quad 1 <= k <= s,
$
and extending by linearity. Then $overline(omega)^((i))$ is a non-zero linear
character
#source(621)
on $overline(Lambda)$; in fact, if $Z_i in B_j$, then
$overline(bold(Z))_i lr((delta_j)) = overline(bold(I))$, so that
$overline(omega)^((i)) lr((delta_j)) = overline(1)$. On the other hand, for
$B_l != B_j$ we have $overline(bold(Z))_i lr((delta_l)) = 0$, and so
$overline(omega)^((i)) lr((delta_l)) = 0$. We have thus shown
$
  Z_i in B_j quad italic("if and only if") quad
  overline(omega)^((i)) lr((delta_j)) = overline(1).
$
<eq:ordinary-block-central-character-idempotent-test>
Next we observe that the ${delta_j}$ are orthogonal central idempotents of
$overline(K)G$, no one of which is expressible as a sum of two orthogonal
central idempotents. Hence
$
  overline(Lambda) = overline(Lambda)delta_1 ⊕ dots
  ⊕ overline(Lambda)delta_t
$
gives a decomposition of the commutative algebra $overline(Lambda)$ into
indecomposable ideals. Set $overline(N) = rad overline(Lambda)$; by Theorem
@th:principal-indecomposable-simple-top we know that $overline(N)delta_j$ is a
maximal submodule of $overline(Lambda)delta_j$, and therefore is also a maximal
ideal in the ring $overline(Lambda)delta_j$. Hence
$overline(Lambda)delta_j slash overline(N)delta_j = overline(K)_j$ is a field
which contains $overline(K)$. Let us show that each $overline(K)_j$ coincides
with $overline(K)$. For let $Z_i in B_j$, and define $overline(omega)^((i))$ as
above. The kernel of $overline(omega)^((i))$ is a maximal ideal in
$overline(Lambda)$ which contains ${delta_nu: nu != j}$ and hence is given by
$
  lr((sum_(nu != j) ⊕ overline(Lambda)delta_nu))
  ⊕ overline(N)delta_j.
$
<eq:block-central-character-kernel>
Then
$
  overline(K) ≅ overline(Lambda)/(ker overline(omega)^((i)))
  ≅ (overline(Lambda)delta_j)/(overline(N)delta_j) ≅ overline(K)_j.
$
We may now define $psi_j: overline(Lambda)delta_j arrow.r
overline(Lambda)delta_j slash overline(N)delta_j ≅ overline(K)$, and extend
$psi_j$ to a mapping of all $overline(Lambda)$ into $overline(K)$ by letting
$psi_j$ vanish on ${overline(Lambda)delta_nu: nu != j}$. The map
$psi_j: overline(Lambda) arrow.r overline(K)$ thus obtained is clearly a linear
character on $overline(Lambda)$, and so we have found a set of $t$ distinct
linear characters $psi_1,dots,psi_t$, one for each block of $overline(K)G$.
Furthermore we have
$
  psi_i lr((delta_j)) = cases(
    overline(1)\, & i = j,
    0\, & i != j.
  )
$
<eq:block-central-characters-on-idempotents>
Finally, these ${psi_j}$ give _all_ linear characters on $overline(Lambda)$,
since the kernel of any linear character must be a maximal ideal in
$overline(Lambda)$, and hence is of the form @eq:block-central-character-kernel
for some $j$. Moreover, two linear characters with the same kernel are
identical.

Collecting our results, we have now established the following:

#theorem[
  Let $B_1,dots,B_t$ be the blocks of $overline(K)G$, with block idempotents
  $delta_1,dots,delta_t$. Let $overline(Lambda) =$ center of $overline(K)G$, and
  $overline(N) = rad overline(Lambda)$. Then, for each $j$, we have
  $overline(Lambda)delta_j slash overline(N)delta_j ≅ overline(K)$, and we may
  define linear characters $psi_1,dots,psi_t$ on $overline(Lambda)$ such that
  $psi_j$ maps $overline(Lambda)delta_j$ onto
  $overline(Lambda)delta_j slash overline(N)delta_j$, and
  $psi_j lr((overline(Lambda)delta_k)) = 0$, $k != j$. These ${psi_j}$ give all
  of the linear characters of $overline(Lambda)$. Each $K$-representation
  $bold(Z)_i$ also determines a linear character $omega^((i))$ on the center
  #source(622)
  of $K G$ and a linear character $overline(omega)^((i))$ on $overline(Lambda)$.
  We have $Z_i in B_j$ if and only if $overline(omega)^((i)) = psi_j$.
]<th:block-central-character-classification>

(In connection with the following corollary, see Exercise
@exc:block-central-character-criterion.)

#corollary[
  The modules $Z_i$ and $Z_j$ belong to the same block if and only if
  $overline(omega)^((i)) = overline(omega)^((j))$.
]<cor:ordinary-same-block-central-character-criterion>

For later use, we record here an obvious equality, gotten by taking traces in
@eq:ordinary-central-character-class-sum-action, namely
$
  omega^((i)) lr((C_j)) = (g_j zeta_j^((i)))/z_i,
  quad 1 <= i,j <= s,
$
<eq:ordinary-central-character-trace-value>
where $g_j$ is the number of elements in the class $frak(C)_j$ \[see also
@eq:central-character-value\]. From
@cor:ordinary-same-block-central-character-criterion and
@eq:ordinary-central-character-trace-value we obtain a means of classifying the
${Z_i}$ into blocks from a knowledge of the character table of $G$. (See
§@sec:examples.)

We are now going to obtain decompositions of the matrices $bold(C)$ and
$bold(D)$ relative to the blocks of $overline(K)G$. Suppose that for each $j$,
$1 <= j <= t$, precisely $x_j$ of $Z_1,dots,Z_s$ belong to $B_j$. Then \[in the
notation of @eq:lifted-modular-block-decomposition\] the two-sided ideal
$K^* G dot e_j$ of $K^* G$ must decompose into a direct sum of $x_j$ simple
components of $K^* G$, say
$
  K^* G dot e_j = sum_(k=1)^(x_j) K^* G dot e_(j k),
  quad 1 <= j <= t,
$
<eq:lifted-block-simple-component-decomposition>
and
$ K^* G = sum_(j=1)^t sum_(k=1)^(x_j) K^* G dot e_(j k) $
is the decomposition of $K^* G$ into its simple components. Also we have
$ e_j = sum_(k=1)^(x_j) e_(j k), $
and we may remark that no subsum of the right-hand side above can lie in
$R^* G$, since if this occurred then upon taking residues mod $P^*$ we would
obtain a decomposition of $delta_j$ into a sum of orthogonal central
idempotents, and this cannot happen.

Suppose next that precisely $y_j$ of $F_1,dots,F_r$ belong to $B_j$. Renumber
the $Z$'s, $F$'s, and $U$'s if need be, so that the first bunch belong to $B_1$,
the next to $B_2$, and so on. Then $c_(i j) = 0$ if $U_i$ and $F_j$ belong to
different blocks, and likewise $d_(i j) = 0$ if $Z_i$ and $F_j$ belong to
different blocks. Consequently we may write
$
  bold(C) = mat(
    delim: "[",
    bold(C)_1^(y_1 times y_1), , 0;
    , dots.down, ;
    0, , bold(C)_t^(y_t times y_t)
  ),
  quad bold(D) = mat(
    delim: "[",
    bold(D)_1^(x_1 times y_1), , 0;
    , dots.down, ;
    0, , bold(D)_t^(x_t times y_t)
  ),
$
<eq:cartan-decomposition-block-matrices>
#source(623)
$
  bold(C)_j = attach(bold(D)_j, tl: t)bold(D)_j,
  quad 1 <= j <= t.
$
<eq:cartan-block-decomposition-matrix-relation>
The non-singularity of $bold(C)$ implies that each $bold(C)_j$ is non-singular,
so from @eq:cartan-block-decomposition-matrix-relation we have
$ x_j >= y_j, quad 1 <= j <= t, $
<eq:block-ordinary-modular-character-count-bound>
and each $bold(D)_j$ is of maximal $p$-rank $y_j$. (In connection with this see
Exercise @exc:square-block-decomposition-defect-zero.)

We note that each $bold(C)_j$ is indecomposable in the following sense. If for
some permutation of the rows we have
$ bold(C)_j = mat(bold(C)', 0; 0, bold(C)''), $
then some pair of $U$'s belonging to $B_j$ could not be linked
(§@sec:blocks-principal-indecomposable-modules); this is impossible. Since
$bold(C)_j$ is indecomposable, so is $bold(D)_j$.

From equations @eq:cartan-decomposition-block-matrices and
@eq:cartan-block-decomposition-matrix-relation, we obtain
$
  Z_i in B_k quad "implies" quad
  zeta^((i)) = sum_(F_j in B_k) d_(i j)phi^((j)),
$
<eq:block-ordinary-character-brauer-expansion>
$
  U_i in B_k quad "implies" quad
  eta^((i)) & = sum_(F_j in B_k) c_(i j)phi^((j)) \
            & = sum_(Z_l in B_k) d_(l i)zeta^((l)).
$
<eq:block-principal-character-expansions>
Suppose next that $x in G$ is $p$-irregular. From
@eq:second-character-orthogonality we have
$
  (zeta^((1)) lr((x)),dots,zeta^((s)) lr((x)))
  (zeta_j^((i)))^(s times r) = 0.
$
If we use @eq:modular-character-matrix-identities and the fact that $bold(Phi)$
is non-singular, this gives
$
  (zeta^((1)) lr((x)),dots,zeta^((s)) lr((x)))
  mat(bold(D)_1, , 0; , dots.down, ; 0, , bold(D)_t) = 0;
$
that is,
$
  sum_(Z_i in B_k) zeta^((i)) lr((x))d_(i n) = 0
  quad "for" thin 1 <= k <= t, 1 <= n <= r.
$
<eq:block-irregular-character-decomposition-vanishing>
Multiply both sides by $phi^((n)) lr((y))$, where $F_n in B_k$, and where $y$ is
$p$-regular. Summing on $n$ and using
@eq:block-ordinary-character-brauer-expansion, we deduce that
$ sum_(Z_i in B_k) zeta^((i)) lr((x))zeta^((i)) lr((y)) = 0 $
<eq:block-mixed-regular-irregular-character-orthogonality>
where $x,y in G$, $x$ $p$-irregular, $y$ $p$-regular.

To conclude this section, we sketch the proof of Osima's result that condition
@eq:block-mixed-regular-irregular-character-orthogonality characterizes the
blocks of $overline(K)G$.

#source(624)
#theorem(title: [Osima [@bib:Osima1953a]])[
  Let $B$ be a subset of ${zeta^((1)),dots,zeta^((s))}$ such that
  @eq:block-mixed-regular-irregular-character-orthogonality holds for $x$
  $p$-irregular, $y$ $p$-regular. Then $B$ is a union of all those $zeta$'s
  belonging to some collection of blocks.
]<th:osima-block-character-orthogonality-criterion>
#idx(
  "Osima theorem",
  target: [@th:osima-block-character-orthogonality-criterion],
)

#proof[
  Let $T_j = B ∩ {zeta^((i)): zeta^((i)) in B_j}$. The argument which
  established @eq:block-mixed-regular-irregular-character-orthogonality can be
  modified to give
  $
    sum_(zeta^((i)) in T_j) zeta^((i)) lr((x))zeta^((i)) lr((y)) = 0
    quad x thin #[$p$-irregular]\, y thin #[$p$-regular].
  $
  <eq:partial-block-character-orthogonality>
  For each $p$-regular $y in G$, define
  $theta_y = sum_(T_j) zeta^((i)) lr((y)) dot zeta^((i))$. Assuming without loss
  of generality that $root(g, 1) in K$, we find that $theta_y in char_R (G)$ and
  $theta_y$ vanishes on the $p$-irregular elements of $G$. By Exercises
  @exc:lifted-principal-character-p-irregular-vanishing and
  @exc:p-regular-supported-generalized-character-projective-basis, we may
  therefore write $theta_y = sum_n alpha_n lr((y))tau_n$ with coefficients
  ${alpha_n lr((y))}$ in $R$. Therefore
  $
    g^(-1)sum_(T_j) zeta^((i)) lr((y))z_i
    = g^(-1)theta_y lr((1))
    = g^(-1)sum_n alpha_n lr((y))u_n in R_P.
  $
  Let $e'_i$ be the central idempotent of $K^* G$ which corresponds to
  $zeta^((i))$; we may compute $e'_i$ by Theorem
  @th:central-idempotent-character-formula. Now set
  $
    E_j & = sum_(zeta^((i)) in T_j) e'_i
          = g^(-1)sum_(zeta^((i)) in T_j)
          {sum_(n=1)^s z_i zeta_(n^*)^((i)) C_n} \
        & = g^(-1)sum_(n=1)^s
          lr((sum_(T_j) z_i zeta_(n^*)^((i))))C_n
          = g^(-1)sum_(n=1)^r
          lr((sum_(T_j) z_i zeta_(n^*)^((i))))C_n,
  $
  the last step by @eq:partial-block-character-orthogonality. Thus
  $E_j in R_P G$, and $delta_j = overline(E)_j + (delta_j-overline(E)_j)$ gives
  a decomposition of $delta_j$ into orthogonal central idempotents unless one of
  them is zero. Hence $overline(E)_j$ is either $0$ or $delta_j$, and so $T_j$
  either is empty or coincides with ${zeta^((i)): zeta^((i)) in B_j}$. This
  completes the proof.
]

#heading(level: 3, numbering: none, outlined: false)[Exercise]

#exercise[
  Let $B_1$ be the block of $overline(K)G$ containing the $1$-character
  $phi^((1))$. Show that $G$ contains a normal subgroup of index $p^e$ if and
  only if $phi^((1))$ is the only $phi$ contained in $B_1$.
  #hint[@exc:principal-block-single-character-normal-p-complement][
    Let $H △ G$, $[G:H] = p^e$. Since $p^e divides u_1$, we have
    $eta^((1)) = hat(phi)^((1)G)$ where $hat(phi)^((1))$ is the $1$-character of
    $H$. Therefore $eta^((1)) lr((x)) = p^e$ for $p$-regular $x$ in $G$, which
    shows that $eta^((1)) = p^e phi^((1))$, $bold(C)_1 = (p^e)$, and $phi^((1))$
    is the only $phi$ in $B_1$.

    Conversely, let $phi^((1))$ be the only $phi$ in $B_1$, and define
    $
      H = {x in G: bold(Z)_i lr((x)) = bold(I)^((z_i))
        "for each" thin Z_i in B_1}.
    $
    Then $H △ G$, and each $Z_i$ induces an irreducible representation of
    $G slash H$. Therefore (letting $h = [H:1]$),
    $ g slash h >= sum_(Z_i in B_1) z_i^2 = u_1 f_1 >= p^e. $
    #source(625)
    On the other hand, for each $Z_i in B_1$ we have
    $zeta^((i)) = d_(i 1)phi^((1))$, and so $zeta^((i))$ is constant on the
    $p$-regular elements of $G$. As in the beginning of the proof of
    @lem:normal-complement-character-extension, it follows that
    $bold(Z)_i lr((x)) = bold(I)^((z_i))$ for $x$ $p$-regular in $G$. Thus $H$
    contains all $p$-regular elements of $G$, and so $H$ contains all $q$-Sylow
    subgroups of $G$ for each prime $q != p$. Therefore $h$ is a multiple of
    $g slash p^e$, and so $h >= g slash p^e$. Thus $h = g slash p^e$.
  ] <hint:principal-block-single-character-normal-p-complement>
]<exc:principal-block-single-character-normal-p-complement>
