#import "main-defs.typ": *
#import "statements.typ": *

== Orthogonality Relations <sec:orthogonality-relations-modular-characters>
#idx(
  "Orthogonality relations",
  target: [@sec:orthogonality-relations-modular-characters],
)

We shall keep the notation of the preceding two sections and assume hereafter
that $K$ and $overline(K)$ are splitting fields for $G$ and for all subgroups
and factor groups of $G$. By Theorem @th:modular-class-count-decomposition-rank,
we may number the conjugate classes $frak(C)_1,dots,frak(C)_s$ of $G$ so that
$frak(C)_1,dots,frak(C)_r$ are the $p$-regular classes of $G$ and so that
$frak(C)_1 = {1}$. Then $s$ is the number of $zeta$'s, $r$ the number of
$phi$'s, in the chart @eq:modular-representation-character-notation. From
@eq:modular-reduction-decomposition-numbers and
@eq:cartan-invariant-composition-factors we have
$ zeta^((i)) = sum_(j=1)^r d_(i j)phi^((j)), quad 1 <= i <= s, $
<eq:ordinary-brauer-character-decomposition>
$ eta^((i)) = sum_(j=1)^r c_(i j)phi^((j)), quad 1 <= i <= r, $
<eq:principal-indecomposable-brauer-character-decomposition>
but we must remember that the Brauer characters ${phi^((j))}$ and ${eta^((j))}$
are defined on the $p$-regular elements of $G$ only. By using Theorem
@th:cartan-decomposition-matrix-relation, we may rewrite
@eq:principal-indecomposable-brauer-character-decomposition as
$ eta^((i)) = sum_(k=1)^s d_(k i)zeta^((k)), quad 1 <= i <= r. $
<eq:principal-indecomposable-character-ordinary-expansion>
Evaluating all characters involved in
@eq:ordinary-brauer-character-decomposition through
@eq:principal-indecomposable-character-ordinary-expansion at the unity element
of $G$, we obtain
$
  z_i = sum_(j=1)^r d_(i j)f_j,
  quad u_i = sum_(j=1)^r c_(i j)f_j = sum_(k=1)^s d_(k i)z_k.
$
<eq:modular-degrees-decomposition-identities>
#source(613)
From @th:split-modular-regular-multiplicities, we also have
$ sum_(i=1)^r f_i u_i = g. $
<eq:modular-regular-dimension-sum>
We now introduce additional notation for the remainder of the chapter.

$ [G:1] = g = p^e g_0, quad p ∤ g_0. $

$
  cases(
    g_i = "number of elements in the class" frak(C)_i.,
    x_i = "element of" frak(C)_i.,
    frak(C)_(i^*) = "class of inverses of" frak(C)_i thin
    #[\[see @def:inverse-conjugacy-class\]].,
    phi_j^((i)) = phi^((i)) lr((x_j))\,
    eta_j^((i)) = eta^((i)) lr((x_j))\,
    zeta_j^((i)) = zeta^((i)) lr((x_j))\,,
    bold(Phi) = (phi_j^((i)))^(r times r)\,
    bold(H) = (eta_j^((i)))^(r times r)\,
    bold(Z) = (zeta_j^((i)))^(s times r).
  )
$
<eq:modular-character-matrix-notation>
Equations @eq:ordinary-brauer-character-decomposition through
@eq:principal-indecomposable-character-ordinary-expansion become
$
  bold(Z) = bold(D)bold(Phi), quad
  bold(H) = bold(C)bold(Phi) = attach(bold(D), tl: t) dot bold(Z).
$
<eq:modular-character-matrix-identities>
Let us show at once that $bold(Phi)$ is non-singular, and in fact that the
matrix $overline(bold(Phi))$ (over $overline(K)$) is also non-singular. On the
one hand, we know \[Theorem @th:irreducible-characters-independent\] that
${overline(phi)^((1)),dots,overline(phi)^((r))}$ are linearly independent over
$overline(K)$, since $overline(K)$ is a splitting field for $G$. On the other
hand, each $overline(phi)^((i))$ is completely determined by the $r$-tuple
$(overline(phi)_1^((i)),dots,overline(phi)_r^((i)))$, by Corollary
@cor:absolutely-irreducible-modular-character-determination. Together these
imply that $overline(bold(Phi))$ is non-singular, and hence $bold(Phi)$ is
unimodular over $R_P$. We shall use these facts repeatedly.

The relation $overline(bold(Z)) = overline(bold(D))overline(bold(Phi))$ shows
\[by use of Theorem @th:modular-class-count-decomposition-rank\] that
$overline(bold(Z))$, $overline(bold(D))$ and $overline(bold(Phi))$ all have rank
$r$ over $overline(K)$.

The orthogonality relations @eq:second-character-orthogonality may be written in
our present notation as follows:
$ sum_(k=1)^s zeta_i^((k))zeta_j^((k)) = g/g_i delta_(i j^*). $
In particular, if we let $i$ and $j$ range between $1$ and $r$, this yields
$
  attach(bold(Z), tl: t) dot bold(Z)
  = (g/g_i delta_(i j^*))^(r times r).
$
Let us denote by $op("el. div.") bold(X)$ the set of elementary divisors of the
matrix $bold(X)$ with rational integral entries and by $p$-el. div., the powers
of $p$ occurring in the elementary divisors. Then
$
  op("el. div.")(attach(bold(Z), tl: t)bold(Z))
  = "prime power factors of" {g/g_1,dots,g/g_r}.
$
<eq:regular-character-gram-elementary-divisors>
#source(614)
But, on the other hand,
$
  attach(bold(Z), tl: t)bold(Z)
  = attach(bold(Phi), tl: t)attach(bold(D), tl: t)bold(D)bold(Phi)
  = attach(bold(Phi), tl: t)bold(C)bold(Phi).
$
<eq:regular-character-gram-cartan-factorization>
Since $bold(Phi)$ is unimodular over $R_P$, this yields
$
  p"-el. div."(attach(bold(Z), tl: t)bold(Z))
  = p"-el. div." bold(C),
$
so by @eq:regular-character-gram-elementary-divisors we have
$ p"-el. div." bold(C) = "powers of" p "in" {g/g_1,dots,g/g_r}. $
<eq:cartan-p-elementary-divisors>
We shall show later \[Theorem @th:cartan-determinant-p-power\] that in fact
$abs(bold(C))$ is a power of $p$, so all elementary divisors of $bold(C)$ are
powers of $p$.

Let us set
$
  bold(Y) = (g/g_i delta_(i j^*)),
  quad bold(Y)^(-1) = (g_i/g delta_(i j^*)).
$
We find readily that
$
  bold(Phi)bold(Y)^(-1)attach(bold(H), tl: t) = bold(I),
  quad bold(Phi)bold(Y)^(-1)attach(bold(Phi), tl: t) = bold(C)^(-1),
  quad bold(H)bold(Y)^(-1)attach(bold(H), tl: t) = bold(C),
$
which yields
$ sum_(j=1)^r g_j phi_j^((i))eta_(j^*)^((k)) = g delta_(i k), $
<eq:brauer-principal-character-orthogonality>
$
  sum_(j=1)^r g_j phi_j^((i))phi_(j^*)^((k)) = g gamma_(i k),
  quad "where" bold(C)^(-1) = (gamma_(i k)),
$
<eq:brauer-character-inverse-cartan-orthogonality>
$ sum_(j=1)^r g_j eta_j^((i))eta_(j^*)^((k)) = g c_(i k). $
<eq:principal-character-cartan-orthogonality>

_Remarks._
#case-list(
  numbering: "(1)",
  [#case[In the special case where $p ∤ g$, we have $U_i = F_i$, $1 <= i <= r$,
      and also $bold(C) = bold(I)$, and $r = s$. From
      $attach(bold(D), tl: t)bold(D) = bold(C)$ it follows that $bold(D)$ is
      just a permutation matrix. Therefore, after renumbering the ${F_i}$, we
      may take $overline(Z)_i = F_i$, $1 <= i <= r$. Thus the irreducible
      $R_P$-representations of $G$ give rise to irreducible
      $overline(K)$-representations of $G$. Consequently _every_
      $overline(K)$-representation of $G$ is associated with some
      $K$-representation of $G$ in this case.]
    <case:nonmodular-all-representations-lift>],
  [#case[The orthogonality relations
      @eq:brauer-principal-character-orthogonality through
      @eq:principal-character-cartan-orthogonality all have been generalized to
      the case of a Frobenius algebra (see Brauer [@bib:Brauer1945a], Osima
      [@bib:Osima1952b], Nesbitt and Thrall [@bib:Nesbitt1946].)]
    <case:frobenius-algebra-orthogonality-generalizations>],
)

Returning now to the general case, we remark that $abs(bold(Phi))^2 in Q$ as a
consequence of @eq:regular-character-gram-cartan-factorization. Since all
entries of $bold(Phi)$ are algebraic integers, we conclude that
$abs(bold(Phi))^2 in Z$. Furthermore we know that $bold(Phi)$ is unimodular over
$R_P$,
#source(615)
and thus $p ∤ abs(bold(Phi))^2$. Let $p R = P_1^(m_1) dots P_u^(m_u)$ be the
factorization of $p R$ into powers of distinct prime ideals in $R$, with
$P_1 = P$, say. Then $bold(Phi)$ is unimodular over $R_(P_i)$ for each $i$,
$1 <= i <= u$. We shall use this fact to prove a generalization of a theorem of
Dickson's. For $alpha in R$, let $nu_i lr((alpha))$ denote the exponent of the
power of $P_i$ occurring in the factorization of $alpha R$. We now prove

#theorem[
  For each $i$, $1 <= i <= u$, we have
  $
    nu_i lr((eta_k^((j)))) >= nu_i lr((g/g_k)),
    quad 1 <= j,k <= r,
  $
]<th:principal-character-value-valuation-bound>

#proof[
  We observe, first, that
  $bold(H) = attach(bold(Phi)^(-1), tl: t)attach(bold(Y), tl: t)$. Equating
  $k$th columns on both sides, we obtain
  $
    vec(eta_k^((1)), dots.v, eta_k^((r)))
    = attach(bold(Phi)^(-1), tl: t) dot g/g_k vec(0, dots.v, 1, dots.v, 0)
  $
  where the $1$ occurs at position $k^*$. Since $bold(Phi)$ is unimodular over
  each $R_(P_i)$, $1 <= i <= u$, this implies that
  $ nu_i lr((g/g_k)) = min_(1<=j<=r) nu_i lr((eta_k^((j)))), $
  and the theorem is proved.
]

Taking $k = 1$ in the above, we obtain $nu_i lr((g)) = min_j nu_i lr((u_j))$.
But $g$ and the ${u_j}$ are rational integers, so we have \[see also Corollary
@cor:principal-indecomposable-sylow-divisor\]

#corollary(title: [Dickson])[
  $nu(g) = min_(1<=j<=r) nu(u_j)$.
  #idx(
    "Dickson corollary",
    target: [@cor:dickson-minimal-projective-degree-valuation],
  )
]<cor:dickson-minimal-projective-degree-valuation>

We shall now use the theory of induced characters developed in
§@sec:brauers-theorem-on-induced-characters to prove that $abs(bold(C))$ is a
power of $p$.

#lemma[
  Let $phi$ be the Brauer character of some modular representation of $G$, and
  define
  $
    theta(x) = cases(
      p^e phi(x)\, quad & x thin #[$p$-regular]\, e = nu(g),
      0\, & "otherwise."
    )
  $
  Then $theta$ is a generalized character of $G$.
]<lem:p-regular-brauer-character-integral-extension>

#proof[
  Clearly $theta$ is a class function on $G$. To show that $theta in char(G)$,
  it suffices \[in view of Theorem
  @th:generalized-character-elementary-restrictions\] to show that for every
  elementary subgroup $E$ of $G$, $theta | E in char(E)$. The subgroup
  #source(616)
  $E$ may be $p$-elementary or $q$-elementary for some prime $q != p$. In either
  case we may write $E = A times B$ where $B$ is a $p$-group and $p ∤ [A:1]$. By
  remark @case:nonmodular-all-representations-lift following
  @eq:principal-character-cartan-orthogonality, we see that $phi | A$ is an
  ordinary $K$-character of $A$. Let $rho$ be the character of the left regular
  representation of $K B$, so that $rho(1) = [B:1] = p^n$, whereas $rho(b) = 0$
  for $b in B$, $b != 1$. Define $psi$ on $E$ by
  $ psi(a b) = phi(a)rho(b), quad a in A, b in B. $
  We have seen \[§@sec:introduction-induced-characters and
  @def:outer-tensor-product\] that $psi in char(E)$. For $p$-regular $x in E$,
  we have $x = a in A$, and so
  $ psi(x) = phi(a)rho(1) = p^n phi(a) = p^(n-e)theta(x), $
  which gives
  $ theta(x) = p^(e-n)psi(x). $
  But this also holds for $p$-irregular $x in E$, since then $x = a b$,
  $a in A$, $b in B$, $b != 1$, and then both $theta(x)$ and $psi(x)$ vanish.
  This proves that $theta | E = p^(e-n)psi in char(E)$, and the lemma is
  established.
]

#theorem(title: [Brauer [@bib:Brauer1941b], [@bib:Brauer1953]])[
  $abs(bold(C)) =$ power of $p$.
]<th:cartan-determinant-p-power>
#idx("Brauer theorem", target: [@th:cartan-determinant-p-power])
#idx(
  "Non-singularity of the Cartan matrix",
  target: [@th:cartan-determinant-p-power],
)

#proof[
  For each $phi^((i))$, $1 <= i <= r$, define $theta_i$ as in the preceding
  lemma. Since each $theta_i in char(G)$, we have
  $
    theta_i = sum_(j=1)^s a_(i j)zeta^((j)),
    quad a_(i j) in Z, 1 <= i <= r.
  $
  Evaluating both sides on all $p$-regular classes of $G$ and expressing the
  result in matrix form, we obtain $p^e bold(Phi) = bold(A)bold(Z)$, where
  $bold(A) = (a_(i j))$. But also $p^e bold(Phi)
  = p^e bold(C)^(-1)attach(bold(D), tl: t)bold(Z)$, and by the orthogonality
  relations for ordinary characters, we obtain
  $ bold(A) = p^e bold(C)^(-1)attach(bold(D), tl: t). $
  From this it follows that
  $
    bold(A) dot attach(bold(A), tl: t)
    = p^(2 e)bold(C)^(-1)attach(bold(D), tl: t)bold(D)bold(C)^(-1)
    = p^(2 e)bold(C)^(-1),
  $
  and thus
  $
    abs(bold(C))abs(bold(A) dot attach(bold(A), tl: t))
    = abs(p^(2 e)bold(I)) = "power of" p.
  $
  But $abs(bold(A) dot attach(bold(A), tl: t)) in Z$, and thus also
  $abs(bold(C))$ is a power of $p$. This completes the proof.
]

#corollary[
  The first $r$ determinantal divisors of $bold(D)$ are all equal to $1$, where
  the $k$th determinantal divisor $d_k$ is the G.C.D. of the $k times k$ minors
  of $bold(D)$ (see §@sec:modules-over-principal-ideal-domains).
]<cor:decomposition-matrix-determinantal-divisors>

#proof[
  Since $d_i divides d_(i+1)$, $i = 1,dots,r-1$, we need show only that
  $d_r = 1$. Now $p ∤ d_r$ because $bold(D)$ has $p$-rank $r$. On the other
  hand,
  #source(617)
  let $q$ be any prime not equal to $p$, and suppose $q divides d_r$. Then
  $bold(D)$ has $q$-rank less than $r$, and hence also
  $bold(C) = attach(bold(D), tl: t)bold(D)$ has $q$-rank less than $r$. This is
  impossible since $abs(bold(C))$ is relatively prime to $q$, and so the result
  is proved.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $overline(overline(bold(X)))$ be obtained from the complex matrix
  $bold(X)$ by replacing each entry of $bold(X)$ by its complex conjugate. Prove
  that
  $
    attach(overline(overline(bold(Phi))), tl: t)bold(C)bold(Phi)
    = attach(overline(overline(bold(Z))), tl: t)bold(Z)
    = (g/g_i delta_(i j)).
  $
]<exc:modular-character-complex-conjugate-orthogonality>

#exercise[
  (Nakayama [@bib:Nakayama1938a], Brauer and Nesbitt [@bib:Brauer1941e].) Let
  $hat(G)$ be a subgroup of $G$, and let $hat(phi)$, $hat(eta)$, etc., have the
  same significance for $hat(G)$ as $phi$, $eta$, etc., have for $G$. Let
  $hat(gamma)^G$ denote an induced character, as in Chapter
  @ch:induced-characters. Show that there exist non-negative integers
  ${alpha_(i j)}$ and ${beta_(i j)}$ such that on all $p$-regular elements of
  $G$, we have
  $
    hat(eta)^((i)G) = sum_j alpha_(i j)eta^((j)),
    quad phi^((j)) | hat(G) = sum_i alpha_(i j)hat(phi)^((i)),
  $
  $
    hat(phi)^((i)G) = sum_j beta_(i j)phi^((j)),
    quad eta^((j)) | hat(G) = sum_i beta_(i j)hat(eta)^((i)).
  $
  It can also be shown that if $hat(bold(U))$ is a $overline(K)$-representation
  of $hat(G)$ which affords the Brauer character $hat(eta)$, then $hat(eta)^G$
  is the Brauer character afforded by $hat(bold(U))^G$ (see Brauer and Nesbitt
  [@bib:Brauer1941e], §25).
]<exc:brauer-principal-characters-induction-reciprocity>

#exercise[
  (Brauer and Nesbitt [@bib:Brauer1941e].) Keep the notation of the preceding
  problem and let $phi^((1))$, $hat(phi)^((1))$ be $1$-characters. In the above
  formulas, $alpha_(1 1) = 1$, $alpha_(i 1) = 0$ for $i != 1$. Hence $eta^((1))$
  occurs in the character $hat(eta)^((1)G)$, and this latter character has
  degree $hat(u)_1 [G:hat(G)]$. Therefore $u_1 <= hat(u)_1 [G:hat(G)]$. Deduce
  from this that $u_1 <= [G:hat(G)]$ whenever $p ∤ [hat(G):1]$.
]<exc:principal-indecomposable-trivial-degree-subgroup-bound>

#exercise[
  (Brauer [@bib:Brauer1953].) Using the notation of Theorem
  @th:cartan-decomposition-matrix-relation for the moment, let $tau_j$ be the
  character of the $K^* G$-module $K^* G dot e_j$. Since $K^* Z_i^*$ occurs as
  composition factor of $K^* G dot e_j$ with multiplicity $d_(i j)$, we have
  $tau_j = sum_i d_(i j)zeta^((i))$. Use this to show that $tau_j$ vanishes on
  all $p$-irregular elements of $G$.
  #hint[@exc:lifted-principal-character-p-irregular-vanishing][
    From the orthogonality relations, we get
    $
      g^(-1)sum_(y in G) abs(tau_j lr((y)))^2
      = sum_i d_(i j)^2 = c_(j j).
    $
    On the other hand,
    $
      g^(-1)sum_(x in G \ x thin #[$p$-regular]) abs(tau_j lr((x)))^2
      = g^(-1)sum_(x in G \ x thin #[$p$-regular])
      abs(eta^((j)) lr((x)))^2 = c_(j j),
    $
    by @eq:principal-character-cartan-orthogonality. This implies that
    $tau_j lr((y)) = 0$ for $y$ $p$-irregular.
  ] <hint:lifted-principal-character-p-irregular-vanishing>
]<exc:lifted-principal-character-p-irregular-vanishing>

#exercise[
  (Brauer [@bib:Brauer1953].) Let $theta$ be a complex-valued class function on
  $G$ which vanishes on the $p$-irregular elements of $G$. Show that there exist
  complex numbers $alpha_1,dots,alpha_r$ such that
  #source(618)
  $ theta = alpha_1 tau_1 + dots + alpha_r tau_r, $
  <eq:p-regular-supported-class-function-expansion>
  where the ${tau_i}$ are defined above. Furthermore, $theta in char(G)$ implies
  that each $alpha_i in Z$.
  #hint[@exc:p-regular-supported-generalized-character-projective-basis][
    For $p$-regular $x$ in $G$ we have $tau_i lr((x)) = eta^((i)) lr((x))$. If
    $x_1,dots,x_r$ are chosen from the $r$ $p$-regular classes of $G$, we may
    solve the equations
    $
      theta(x_i) = alpha_1 eta_i^((1)) + dots + alpha_r eta_i^((r)),
      quad 1 <= i <= r,
    $
    for the complex numbers $alpha_1,dots,alpha_r$. For these ${alpha_i}$, it is
    clear that @eq:p-regular-supported-class-function-expansion holds. By
    @eq:brauer-principal-character-orthogonality, we get
    $alpha_j = g^(-1)sum_(i=1)^r g_i theta(x_i)
    phi^((j)) lr((x_i^(-1)))$. But $phi^((j))$ is a $Z$-linear combination of
    the ${zeta^((k))}$ by @cor:decomposition-matrix-determinantal-divisors, so
    that $alpha_j$ is a sum (with coefficients from $Z$) of combinations of the
    form
    $
      g^(-1)sum_(i=1)^r g_i theta(x_i)zeta^((k)) lr((x_i^(-1)))
      = g^(-1)sum_(y in G) theta(y)zeta^((k)) lr((y^(-1))),
    $
    and each such expression lies in $Z$ because $theta in char(G)$.
  ] <hint:p-regular-supported-generalized-character-projective-basis>
]<exc:p-regular-supported-generalized-character-projective-basis>
