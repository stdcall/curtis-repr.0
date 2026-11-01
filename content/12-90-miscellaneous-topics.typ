#import "main-defs.typ": *
#import "statements.typ": *

== Miscellaneous Topics <sec:miscellaneous-topics>

#source(652)
We shall treat briefly here a variety of topics in the theory of blocks which
could not be conveniently fitted into the preceding discussion, or which could
not be covered in detail because of space limitations. The notations of the
earlier sections will be used throughout, unless otherwise stated.

=== Generalized decomposition numbers <ss:generalized-decomposition-numbers>
#idx(
  "Generalized decomposition numbers",
  target: [@ss:generalized-decomposition-numbers],
)

Let $x$ be a $p$-singular element of $G$ of order $p^a$, and form its normalizer
$N lr((x))$. Let $hat(zeta)^((i))$, $hat(phi)^((i))$, and so on, have the same
significance for $N lr((x))$ as $zeta^((i))$, $phi^((i))$, and so on, have for
$G$. We shall prove that there exist algebraic integers ${d_(i j)^((x))}$ lying
in the field $QQ lr((epsilon))$, where $epsilon$ is a primitive $p^a$th root of
$1$, such that for $1 <= i <= s$,
$
  zeta^((i)) lr((x y)) = sum_j d_(i j)^((x)) hat(phi)^((j)) lr((y)),
  quad y in N lr((x)), y thin #[$p$-regular].
$
<eq:generalized-decomposition-character-expansion>
These ${d_(i j)^((x))}$ will be called #idx(
  "Generalized decomposition numbers",
  "definition of",
)_generalized decomposition numbers_ relative to $x$.

For each $i$, we may write $zeta^((i)) bar.v N lr((x))$ as a sum of characters
$hat(zeta)^((k))$ of $N lr((x))$. Let $hat(bold(Z))_k$ be a matrix
representation of $N lr((x))$ with character $hat(zeta)^((k))$. Since $x$ lies
in the center of $N lr((x))$, we see that
$
  hat(bold(Z))^((k)) lr((x)) = epsilon_k bold(I),
  quad epsilon_k = "power of" thin epsilon.
$
From this, we obtain at once
$
  hat(zeta)^((k)) lr((x y)) = epsilon_k hat(zeta)^((k)) lr((y)),
  quad y in N lr((x)).
$
But each $hat(zeta)^((k))$, when restricted to the $p$-regular elements of
$N lr((x))$, is a $ZZ$-linear combination of the ${hat(phi)^((j))}$. Hence for
$p$-regular $y in N lr((x))$, each $zeta^((i)) lr((x y))$ is a linear
combination of the ${hat(phi)^((j)) lr((y))}$ with coefficients which are
algebraic integers in $QQ lr((epsilon))$, and which depend only on $x$ and not
on $y$. This proves @eq:generalized-decomposition-character-expansion.

When $x = 1$, the generalized decomposition numbers become the ordinary
decomposition numbers which were defined previously. Note also that
@eq:generalized-decomposition-character-expansion determines the
${d_(i j)^((x))}$ uniquely since the characters ${hat(phi)^((j))}$ are linearly
independent over the complex field.

Let us denote by $overline(overline(alpha))$ the complex conjugate of the
complex number $alpha$, and by $overline(overline(bold(X)))$ the matrix gotten
from the complex matrix $bold(X)$ by replacing each of its entries by its
complex conjugate.

#source(653)
We now introduce the Cartan matrix $bold(C)^((x))$ of $N lr((x))$ and the
generalized decomposition matrix $bold(D)^((x)) = (d_(i j)^((x)))$. If $hat(r)$
is the number of $p$-regular classes in $N lr((x))$, then $bold(C)^((x))$ is an
$hat(r) times hat(r)$ matrix, whereas $bold(D)^((x))$ is of size
$s times hat(r)$ where $s$ is the number of conjugate classes of $G$. It is
easily verified (Brauer [@bib:Brauer1941c], [@bib:Brauer1956, II]) that
replacing $x$ by a conjugate element $x'$ does not affect the matrix
$bold(D)^((x))$, except possibly for a rearrangement of the columns.

#theorem(title: [Brauer [@bib:Brauer1941c], [@bib:Brauer1956, II]])[
  We have
  $
    attach(overline(overline(bold(D)))^((x)), tl: t) dot
    bold(D)^((x)) = bold(C)^((x)).
  $
]<th:generalized-decomposition-cartan-gram>

#proof[
  Let $y_1,dots,y_(hat(r))$ be representatives of the $p$-regular classes of
  $N lr((x))$, and define
  $
    bold(Z)^((x)) = (zeta^((i)) lr((x y_j)))_(
    1 <= i <= s \ 1 <= j <= hat(r)
    ),
    quad bold(Phi)^((x)) = (hat(phi)^((i)) lr((y_j)))_(
    1 <= i <= hat(r) \ 1 <= j <= hat(r)
    ).
  $
  From @eq:generalized-decomposition-character-expansion, we have
  $bold(Z)^((x)) = bold(D)^((x)) bold(Phi)^((x))$. Since the normalizer
  $N_G lr((x y_i))$ coincides with $N_(N lr((x))) lr((y_i))$, the orthogonality
  relations give
  $
    attach(overline(overline(bold(Z)))^((x)), tl: t) bold(Z)^((x)) =
    (hat(n)_i delta_(i j)).
  $
  But the matrix $(hat(n)_i delta_(i j))$ is just that obtained for the group
  $N lr((x))$ if we form
  $
    attach(overline(overline(bold(Phi)))^((x)), tl: t)
    bold(C)^((x)) bold(Phi)^((x))
  $
  (see Exercise @exc:modular-character-complex-conjugate-orthogonality). This
  gives
  $
    attach(overline(overline(bold(Z)))^((x)), tl: t) bold(Z)^((x)) =
    attach(overline(overline(bold(Phi)))^((x)), tl: t)
    bold(C)^((x)) bold(Phi)^((x)),
  $
  which readily implies the result since $bold(Phi)^((x))$ is non-singular.
]

#corollary[
  If $x$ and $x'$ are non-conjugate $p$-singular elements of $G$, then
  $
    sum_(m=1)^s overline(overline(d))_(m i)^((x)) d_(m j)^((x')) = 0
    quad "for all" thin i,j.
  $
]<cor:nonconjugate-generalized-decomposition-orthogonality>

#proof[
  Let ${y'_j}$ give the representatives of the $p$-regular classes of
  $N lr((x'))$. For all $i$ and $j$, we find at once that
  $x y_i scripts(!=)_c x' y'_j$, and so
  $attach(overline(overline(bold(Z)))^((x)), tl: t) bold(Z)^((x')) = 0$. As
  above, this implies that
  $ attach(overline(overline(bold(D)))^((x)), tl: t) bold(D)^((x')) = 0, $
  which yields the desired result.
]

For the remainder of §@ss:generalized-decomposition-numbers, we choose fixed
representatives $x_1,dots,x_u$ of the $u$ $p$-singular classes in $G$, with
$x_1 = 1$. Let $r_i$ be the
#source(654)
number of $p$-regular classes in $N lr((x_i))$. Since each $z in G$ satisfies
$z scripts(=)_c x_i y_j$ with uniquely determined $i$, $1 <= i <= u$, and a
$p$-regular $y_j in N lr((x_i))$ whose class is also uniquely determined, we
have
$ s = r_1 + dots + r_u. $
Note that $r_1$ is the number $r$ of $p$-regular classes in $G$ and that
$bold(D)^((x_1))$ is the previously defined decomposition matrix $bold(D)$ for
the group $G$.

We now form the $s times s$ matrix
$ bold(M) = (bold(D)^((x_1)),bold(D)^((x_2)),dots,bold(D)^((x_u))) $
It is easily seen that
$
  (bold(Z)^((x_1)),dots,bold(Z)^((x_u))) = bold(M)
  mat(
    delim: "[", bold(Phi)^((x_1)), , 0; , dots.down, ;
    0, , bold(Phi)^((x_u))
  ).
$
Since every $z in G$ is conjugate to some $x_i y_j$, as remarked above, the
left-hand matrix in the above equation is (except for possible rearrangements of
rows and columns) the same as the matrix $(zeta_j^((i)))$ in which
$1 <= i <= s$, $1 <= j <= s$, and thus is non-singular. This proves that
$bold(M)$ is non-singular. Let us show that in fact
$(det bold(M))^2 = plus.minus$ power of $p$. We have
$
  attach(overline(overline(bold(M))), tl: t) bold(M) & = op("diag")
  {attach(overline(overline(bold(D)))^((x_1)), tl: t) bold(D)^((x_1)),
    dots, attach(overline(overline(bold(D)))^((x_u)), tl: t) bold(D)^((x_u))} \
  & = op("diag"){bold(C)^((x_1)),dots,bold(C)^((x_u))}.
$
Since each $det bold(C)^((x_i))$ is a power of $p$, also
$(det bold(M))(det overline(overline(bold(M)))) =$ power of $p$. It is easily
shown that $overline(overline(bold(M)))$ and $bold(M)$ are the same except for a
permutation of columns, and thus
$det overline(overline(bold(M))) = plus.minus det bold(M)$. This proves the
above assertion.

To conclude, we state without proof the following main result of Brauer
[@bib:Brauer1956, II, Theorem 6A], which generalizes formula
@eq:block-ordinary-character-brauer-expansion. (A simplification of Brauer's
proof was given by Iizuka [@bib:Iizuka1961].)

_Let $x$ be a $p$-singular element of $G$, and $hat(phi)^((j))$ a Brauer
character of $N lr((x))$ belonging to the block $tilde(B)$ of
$overline(K) dot N lr((x))$. There exists a block $B$ of $overline(K)G$ which
dominates $tilde(B)$ (see §@sec:defect-groups) and, for each irreducible
$K$-character $zeta^((i))$ of $G$, we have $d_(i j)^((x)) = 0$ whenever
$zeta^((i)) in.not B$._

For further results on generalized decomposition numbers and for their
applications to the theory of group representations, the reader may be referred
to Brauer [@bib:Brauer1941c], [@bib:Brauer1941d], [@bib:Brauer1942, I] and
[@bib:Brauer1956, II]; see also Osima [@bib:Osima1952c], Iizuka
[@bib:Iizuka1961].

#heading(level: 3, numbering: none, outlined: false)[Exercise]

#source(655)
#exercise[
  Prove that $bold(Z)^((x)) dot (hat(n)_i delta_(i j))^(-1)
  attach(overline(overline(bold(Phi)))^((x)), tl: t) bold(C)^((x)) =
  bold(D)^((x))$, and therefore that
  $
    d_(i j)^((x)) = sum_(alpha,beta) zeta^((i)) lr((x y_alpha))
    hat(n)_alpha^(-1) overline(overline(hat(phi)))_alpha^((beta))
    c_(beta j)^((x))
  $
  where ${y_alpha}$ ranges over a set of representatives of the $p$-regular
  classes of $N lr((x))$, ${overline(overline(hat(phi)))^((beta))}$ over the
  irreducible Brauer characters of $N lr((x))$.
]<exc:generalized-decomposition-explicit-coefficients>

=== Conjugate characters <ss:p-conjugate-characters>
#idx("Conjugate character", target: [@ss:p-conjugate-characters])
#idx("Conjugate character", "$p$-", target: [@ss:p-conjugate-characters])

The irreducible complex characters ${zeta^((i))}$ of a group $G$ are permuted
among themselves by any automorphism of an algebraic number field containing
their values. This permits us to partition the set of characters into subsets of
algebraically conjugate characters in various ways. In particular, let us write
$[G:1] = g = p^e g_0$, $p divides.not g_0$, and let $A$ be the Galois group of
$QQ lr((root(g, 1)))$ over $QQ lr((root(g_0, 1)))$. For $sigma in A$, the
irreducible complex characters $zeta$ and $zeta^sigma$ are said to be
_$p$-conjugate characters_. Since the Brauer characters of $G$ have their values
in $QQ lr((root(g_0, 1)))$, these Brauer characters are unchanged under each
$sigma in A$. Therefore $zeta$ and $zeta^sigma$ contain the same Brauer
characters, which shows that $p$-conjugate characters necessarily belong to the
same block of $overline(K)G$.

Among the characters ${zeta^((i))}$ belonging to a fixed block $B$ of
$overline(K)G$, let $zeta^((1)),dots,zeta^((n))$ be a full set of
non-$p$-conjugate characters. Let $m$ of the $phi$'s belong to $B$. If $B$ is a
block of defect $0$, then of course $m = n = 1$. We now obtain the following
improvement of Exercise @exc:square-block-decomposition-defect-zero.

#theorem(title: [Brauer [@bib:Brauer1941c]])[
  If $B$ has positive defect, then $m < n$.
]<th:positive-defect-brauer-character-orbit-count>

#proof[
  From @eq:block-irregular-character-decomposition-vanishing we have for
  $p$-irregular $x$ in $G$,
  $ sum_(Z_i in B) d_(i j) zeta^((i)) lr((x)) = 0, quad 1 <= j <= m. $
  <eq:block-irregular-character-orbit-relations>
  Since $d_(i j) = d_(k j)$ whenever $zeta^((i))$ and $zeta^((k))$ are
  $p$-conjugate, if we introduce the notation
  $ lambda_i = "sum of the" thin #[$p$-conjugates of] thin zeta^((i)), $
  we may rewrite @eq:block-irregular-character-orbit-relations as
  $
    sum_(i=1)^n d_(i j) lambda_i lr((x)) = 0,
    quad 1 <= j <= m, x in G, x thin #[$p$-irregular].
  $
  <eq:block-irregular-orbit-sum-relations>
  Now let $H$ be a $p$-Sylow subgroup of $G$ and suppose that
  $zeta^((i)) bar.v H$ contains the $1$-character of $H$ with multiplicity
  $q_i$. This holds also
  #source(656)
  for each of the $t_i$ $p$-conjugates of $zeta^((i))$, and so
  $lambda_i bar.v H$ contains the $1$-character of $H$ with multiplicity
  $q_i t_i$. Now introduce integer variables ${a_j}$, and set
  $ d_i = sum_(j=1)^m d_(i j) a_j, quad 1 <= i <= n. $
  Define $chi in char lr((H))$ by
  $ chi lr((h)) = sum_(i=1)^n d_i lambda_i lr((h)), quad h in H. $
  Then $chi$ contains the $1$-character of $H$ with multiplicity
  $sum_(i=1)^n d_i q_i t_i$. From @eq:block-irregular-orbit-sum-relations, we
  see that $chi lr((h)) = 0$ for $h in H$, $h != 1$, and thus (by orthogonality
  relations) the multiplicity of $1$ in $chi$ is just $p^(-e) chi lr((1))$, that
  is, $p^(-e) sum d_i t_i z_i$. We have then
  $ sum_(i=1)^n d_i t_i lr((p^e q_i-z_i)) = 0 $
  <eq:block-orbit-degree-sylow-relation>
  for any choice of integers ${a_j}$. If only one $d_i != 0$, this would imply
  that $p^e divides z_i$, and so $B$ would be a block of defect $0$, contrary to
  hypothesis. Thus there is no choice of integers ${a_j}$ for which exactly one
  $d_i != 0$.

  Put
  $
    bold(D)^0 = (d_(i j))_(1 <= i <= n \ 1 <= j <= m),
    quad bold(D)' = (d_(i j))_(1 <= i <= l \ 1 <= j <= m)
  $
  <eq:block-decomposition-p-conjugacy-orbit-matrix>
  where $l$ is the number of $zeta$'s belonging to $B$. Since
  $d_(i j) = d_(k j)$ if $zeta^((i))$ and $zeta^((k))$ are $p$-conjugate, the
  rows of $bold(D)'$ are the same as those of $bold(D)^0$, except each row may
  occur more than once. Thus $bold(D)^0$ and $bold(D)'$ have the same rank,
  which is $m$. This shows that $n >= m$. If $n = m$, we could choose integers
  ${a_1,dots,a_m}$ such that exactly one $d_i != 0$, and this is impossible. We
  have thus proved that $n > m$, and we are finished.
]

#corollary[
  Let $phi^((j))$ be a Brauer character belonging to a block of positive defect.
  Then there are at least two non-$p$-conjugate $zeta$'s belonging to $B$ which
  contain $phi^((j))$.
]<cor:positive-defect-brauer-character-two-ordinary-orbits>

#proof[
  In the notation of the preceding proof, if the assertion is false we would
  have, say, $d_(1 j) > 0$, $d_(2 j) = 0$, $dots$, $d_(n j) = 0$. Then we could
  make exactly one $d_i != 0$, and this is impossible.
]

We list without proof some further results on $p$-conjugate characters.

#idx(
  "Brauer theorem",
  target: [@th:ordinary-character-p-conjugate-degree-bound],
)
#theorem(title: [Brauer [@bib:Brauer1941d]])[
  Let $zeta$ be an irreducible $K$-character of degree $z$, and suppose it has
  $v$ $p$-conjugates. Then $nu lr((v)) + nu lr((z)) <= e$.
  #source(657)
  Equality holds if and only if $nu lr((z)) = e$, that is, $zeta$ belongs to a
  block of defect $0$.
]<th:ordinary-character-p-conjugate-degree-bound>

#idx("Brauer theorem", target: [@th:defect-one-character-orbit-decomposition])
#theorem(title: [Brauer [@bib:Brauer1941d]])[
  Let $zeta^((i))$ be an irreducible $K$-character of $G$ having $v$
  $p$-conjugates. If $nu lr((z_i)) = e-1$, then $zeta^((i))$ belongs to a block
  $B$ of defect $1$. Let $B$ contain $m$ Brauer characters ${phi^((j))}$. Then
  $n = m+1$. Furthermore, in the matrix $bold(D)^0$ defined in
  @eq:block-decomposition-p-conjugacy-orbit-matrix, each column contains exactly
  two $1$'s, the other entries in the column being $0$'s. Therefore each block
  of defect $1$ contains two $zeta$'s which are not $p$-conjugate and for which
  the associated $overline(zeta)$'s are irreducible $overline(K)$-characters of
  $G$.
]<th:defect-one-character-orbit-decomposition>

[The proofs of the preceding theorems are rather deep. It would be desirable to
have simple proofs of these results. In
@cor:ordinary-degree-one-less-sylow-defect-one, we give an easy proof of the
fact that, if $nu lr((z_i)) = e-1$, then $z_i$ belongs to a block of defect
$1$.]

=== The number of characters belonging to a block
<ss:block-character-number-bounds>
#idx(
  "Block",
  "number of characters belonging to",
  target: [@ss:block-character-number-bounds],
)

For this discussion, we follow a paper of Brauer and Feit [@bib:Brauer1959a].
Let $B_l$ be a block of $overline(K)G$ of defect $d$, and let
$zeta^((1)),dots,zeta^((m))$ be the irreducible $K$-characters of $G$ belonging
to $B_l$. Our object is to obtain upper bounds on $m$ which depend on $d$. For
example, Theorem @th:brauer-nesbitt-defect-zero tells us that $m = 1$ when
$d = 0$. Brauer has conjectured that $m <= p^d$ for each $d$. Brauer and Feit
[@bib:Brauer1959a] state (without proof) that the inequality $m <= p^d$ is valid
for $d = 0,1,$ and $2$; they indicate that the proof depends on some earlier
results of Brauer [@bib:Brauer1941d].

To begin with, we shall establish

#idx(
  "Brauer-Feit theorem",
  target: [@th:brauer-feit-block-character-number-bound],
)
#theorem(title: [Brauer and Feit [@bib:Brauer1959a]])[
  We have
  $ m <= 1/4 p^(2 d) + 1. $
]<th:brauer-feit-block-character-number-bound>

#proof[
  Define
  $
    a_(i j) = g^(-1) p^d sum_(x in G \ x thin #[$p$-regular])
    zeta^((i)) lr((x)) zeta^((j)) lr((x^(-1))), quad 1 <= i,j <= m.
  $
  <eq:block-regular-character-inner-product-matrix>
  Suppose $phi^((1)),dots,phi^((n))$ are the Brauer characters belonging to
  $B_l$, so that surely $n <= m$. Let $bold(V) = (a_(i j))$, an $m times m$
  matrix. Using @eq:block-ordinary-character-brauer-expansion and
  @eq:brauer-character-inverse-cartan-orthogonality, we obtain
  $
    bold(V) = p^d bold(D)_l bold(C)_l^(-1) attach(bold(D)_l, tl: t).
  $
  <eq:block-regular-inner-product-cartan-factorization>
  Since $abs(bold(C)_l)$ is a power of $p$ and its largest elementary divisor is
  $p^d$ (§§@sec:orthogonality-relations-modular-characters and
  @sec:block-distribution-of-classes), we conclude from
  @eq:block-regular-inner-product-cartan-factorization that all entries of
  $bold(V)$ are
  #source(658)
  rational integers. Furthermore, at least one entry of $bold(V)$ is not a
  multiple of $p$, because $bold(D)_l$ has maximal $p$-rank.

  In terms of the maps $omega^((i))$ associated with the characters
  $zeta^((i))$, we rewrite @eq:block-regular-character-inner-product-matrix as
  $
    a_(i j) = g^(-1) p^d z_i sum_(k=1)^r
    omega^((i)) lr((C_k)) zeta_(k *)^j, quad 1 <= i,j <= m.
  $
  But by @cor:ordinary-same-block-central-character-criterion we have
  $overline(omega)^((i)) = overline(omega)^((q))$ for $1 <= i,q <= m$ and hence
  $
    (g a_(i j))/(p^d z_i) equiv (g a_(q j))/(p^d z_q) (mod p),
    quad 1 <= i,j,q <= m.
  $
  <eq:block-character-degree-normalized-inner-product-congruence>
  For $alpha,beta in QQ$, write $alpha equiv beta (mod p^a)$ to indicate that
  $nu lr((alpha-beta)) >= a$. Choose $zeta^((q)) in B_l$ so that
  $nu lr((z_q)) = e-d$; then $g slash (p^d z_q)$ is a $p$-adic unit in $QQ$.
  Then the above implies
  $ a_(q j) equiv (z_q slash z_i) a_(i j) (mod p), quad 1 <= i,j <= m. $
  Set
  $
    lambda_i = nu lr((z_i)) - (e-d) = nu lr((z_i)) - nu lr((z_q)),
    quad 1 <= i <= m,
  $
  and refer to $lambda_i$ as the #idx("Height")_height_ of $zeta^((i))$. Thus
  $lambda_i >= 0$ for $1 <= i <= m$, and
  $lambda_i-lambda_j = nu lr((z_i slash z_j))$, $1 <= i,j <= m$. From
  @eq:block-character-degree-normalized-inner-product-congruence we obtain
  (using the fact that $a_(j q) = a_(q j)$)
  $
    a_(i j) equiv (z_i z_j)/z_q^2 a_(q q) (mod p^(1+lambda_i)),
    quad 1 <= i,j <= m.
  $
  <eq:block-height-inner-product-congruence>
  This shows first that $p divides.not a_(q q)$ (since some entry of $bold(V)$
  is not a multiple of $p$), and second that $nu lr((a_(i q))) = lambda_i$ for
  $1 <= i <= m$, so surely each $a_(i q) != 0$.

  We find readily that $bold(V)^2 = p^d bold(V)$, which gives
  $ a_(1 j)^2 + dots + a_(m j)^2 = p^d a_(j j), quad 1 <= j <= m. $
  <eq:block-regular-inner-product-diagonal-square-sum>
  Since each $a_(i q) != 0$, we have
  $ p^d a_(q q) = a_(1 q)^2 + dots + a_(m q)^2 >= m-1+a_(q q)^2, $
  and thus $m-1 <= p^d a_(q q) - a_(q q)^2$. The maximum value of $p^d x-x^2$
  occurs at $x = p^d slash 2$, and hence $m-1 <= p^(2 d) slash 4$, which proves
  the result.
]

#idx("Brauer-Feit theorem", target: [@th:brauer-feit-character-height-bound])
#theorem(title: [Brauer [@bib:Brauer1941d], Brauer and Feit
  [@bib:Brauer1959a]])[
  If $d >= 2$, then $lambda_i <= d-2$ for $1 <= i <= m$. For $d = 0,1,2$, each
  $lambda_i = 0$.
]<th:brauer-feit-character-height-bound>

#proof[
  From @eq:block-regular-inner-product-diagonal-square-sum, each $a_(j j) > 0$,
  since the non-zero term $a_(q j)^2$ occurs on the left. Also $a_(j j) <= p^d$
  from its definition. If ever $a_(j j) = p^d$ for some $j != q$, the left-hand
  side of @eq:block-regular-inner-product-diagonal-square-sum contains
  $a_(q j)^2 + a_(j j)^2$,
  #source(659)
  which exceeds $p^d a_(j j)$. Hence we have
  $ 0 < a_(j j) < p^d, quad j != q, quad 0 < a_(q q) <= p^d. $
  Also $p divides.not a_(q q)$, so the only case in which $a_(q q) = p^d$ is
  that where $d = 0$. If now $lambda_i > 0$ for some $i$, $1 <= i <= m$, we
  deduce from @eq:block-height-inner-product-congruence that
  $p^(1+lambda_i) divides a_(i i)$. Since surely $d > 0$ if any $lambda_i > 0$,
  we have $a_(i i) < p^d$ and hence $1+lambda_i < d$. This completes the proof.
]

#corollary[
  #statement-comment[\[See Theorem
    @th:defect-one-character-orbit-decomposition.\]]
  If $nu lr((z_i)) = e-1$, then $Z_i$ belongs to a block of defect $1$.
]<cor:ordinary-degree-one-less-sylow-defect-one>

#proof[
  If $Z_i$ belongs to a block of defect $d$ with $d >= 2$, then
  $ lambda_i = nu lr((z_i)) - (e-d) = d-1, $
  which contradicts the theorem.
]

We state (without proof) some further results of Brauer and Feit:

#claim[
  #enum(
    numbering: "(i)",
    [If any $lambda_i > 0$, $1 <= i <= m$, then $m < p^(2 d-2) slash 2$.],
    [For $d > 2$, we have $m < p^(2 d-2)$.],
    [If $B_l$ has a cyclic defect group, then $m <= p^d$.],
  )
]<prop:brauer-feit-further-character-number-bounds>

Also of interest is a theorem due to Brauer [@bib:Brauer1942, Theorem 8]:

#theorem[
  Let $nu lr((g)) = 1$, and let $H$ be a $p$-Sylow subgroup of $G$, and
  $N lr((H))$ its normalizer. The total number of $zeta$'s in blocks of
  $overline(K)G$ of defect $1$ equals the number of conjugate classes in
  $N lr((H))$.
]<th:single-p-factor-defect-one-character-count>

To conclude, we mention a conjecture due to Brauer [@bib:Brauer1955a]: The block
$B_l$ contains a character $zeta^((i))$ of positive height if and only if the
defect group of $B_l$ is not abelian. In this connection, see Fong
[@bib:Fong1960], [@bib:Fong1961a].

=== Numerical bounds <ss:modular-numerical-bounds>
#idx("Numerical bounds", target: [@ss:modular-numerical-bounds])

In §@ss:block-character-number-bounds, we considered briefly the number of
$zeta$'s in a block $B_l$ of $overline(K)G$ of defect $d$. One may also try to
obtain bounds for the entries ${d_(i j)}$ and ${c_(i j)}$ of the decomposition
matrix $bold(D)_l$ and Cartan matrix $bold(C)_l$ associated with the block
$B_l$. For $d = 0$, we know that $bold(C)_l = bold(D)_l = (1)$. For $d = 1$, it
follows from @th:defect-one-character-orbit-decomposition that each entry in
$bold(D)_l$ is either $0$ or $1$, and it can be shown that each $c_(i j)$ in
$bold(C)_l$ satisfies $c_(i j) <= p$. Brauer has conjectured that in fact
$c_(i j) <= p^d$ in the general case, but this is as yet unproved. For further
discussion of these
#source(660)
problems, we refer the reader to Brauer [@bib:Brauer1955a].

It is also of interest to give bounds for the $f_i$'s and $u_i$'s. Results of
this nature may be found in Brauer and Nesbitt [@bib:Brauer1941e]. The
conjecture that $nu lr((f_i)) <= e$ for all $i$ is still open.

Brauer and Nesbitt ([@bib:Brauer1941e]) proved that if $N = rad overline(K)G$,
then $(N:overline(K)) <= [G:1](1-1 slash u_1)$, where $u_1 = deg U_1$, and $U_1$
is the principal indecomposable module corresponding to the $1$-representation
of $G$. [see Wallace [@bib:Wallace1958].]
