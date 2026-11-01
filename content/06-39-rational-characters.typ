#import "main-defs.typ": *
#import "statements.typ": *

== Rational Characters <sec:rational-characters>

Let $Q$ be the rational field, $G$ a finite group. A _rational character_ of $G$
is the character afforded by some $Q G$-module. If $phi$ is a rational character
then $phi(g) in Z$ for each $g in G$, since $phi(g)$ is an algebraic integer
lying in $Q$. We shall again let $T(G)$ denote the set of all linear
combinations $sum a_i psi_i^G$, $a_i in Z$, where the $psi_i$ are $1$-characters
of cyclic subgroups of $G$. In his work on generalized $L$-series, Artin
[@bib:Artin1924], [@bib:Artin1931] proved the following remarkable result:
#idx("Characters, rational")
#idx("Characters, rational", "definition of")

#idx(
  "Artin theorem of induced characters",
  target: [@th:artin-rational-induction],
)
#idx(
  "Induced characters",
  "Artin's theorem of",
  target: [@th:artin-rational-induction],
)
#theorem[
  Let $phi$ be any rational character of a finite group $G$. Then
  $[G:1] phi in T(G)$; in other words, there exist rational integers ${a_i}$ and
  cyclic subgroups ${H_i}$ of $G$ such that
  $ phi = sum_i frac(a_i, [G:1]) psi_i^G $
  where $psi_i$ is the $1$-character of $H_i$.
]<th:artin-rational-induction>

We shall devote this section to the proof of Artin's theorem. In later sections
we shall deal with more complicated types of induction theorems. These theorems,
and the methods used in deriving them, yield significant results in the theory
of group representations.

#source(292)
For $H$ a cyclic subgroup of $G$, define $f_H: H -> Z$ by
$
  f_H lr((x)) = cases(
    [H:1] quad "if" x "generates" H,
    0 quad "if" x in H "and" x "does not generate" H.
  )
$<eq:rational-induction-generator-function>
We have shown in @prop:cyclic-generator-trivial-induction that $f_H in T(H)$, so
that by the transitivity of the induction map we may conclude that each induced
character $f_H^G (= (f_H)^G)$ lies in $T(G)$. To prove the theorem it therefore
suffices to show for each rational character $phi$ of $G$, that $[G:1] phi$ is
expressible as a $Z$-linear combination $sum a_i f_(H_i)^G$, where the ${H_i}$
are cyclic subgroups of $G$.

For convenience we write $x scripts(=)_c y$ to indicate that $x$ and $y$ are
conjugate elements of $G$; the notation $x scripts(!=)_c y$ indicates that $x$
and $y$ are not conjugate in $G$.

Let us now prove

#lemma[
  If $H$ is a cyclic subgroup of $G$, then
  $
    f_H^G lr((x)) = cases(
      [N(H):1] quad "if" x scripts(=)_c "some generator of" H,
      0 quad "if" x scripts(!=)_c "any generator of" H
    )
  $
  where $N(H)$ is the normalizer of $H$ in $G$.
]<lem:induced-generator-function-values>

#proof[
  Let us write $f$ instead of $f_H$ for convenience, and let $dot(f)$ coincide
  with $f$ on $H$ and vanish outside $H$. We have
  $ f^G lr((x)) = [H:1]^(-1) sum_(t in G) dot(f)(t^(-1) x t), quad x in G. $

  Since $f$ vanishes on all elements of $H$ which do not generate $H$, it
  follows at once that
  $ f^G lr((x)) = 0 quad "if" x scripts(!=)_c "any generator of" H. $

  On the other hand let $x scripts(=)_c y$, where $y$ is some generator of $H$.
  Then $f^G lr((x)) = f^G lr((y))$ since $f^G$ is a class function. To calculate
  $f^G lr((y))$, we observe that $[y]$ and $[t^(-1) y t]$ are cyclic groups of
  the same order, and hence $t^(-1) y t$ generates $H$ if and only if
  $t^(-1) y t in H$. Further, $t^(-1) y t in H$ if and only if $t in N(H)$,
  since $y$ generates $H$. Thus
  $
    f^G lr((y)) & = frac(1, [H:1]) sum_(t in N(H)) dot(f)(t^(-1) y t) \
                & = frac(1, [H:1]) dot.op [N(H):1] [H:1],
  $
  #source(293)
  which proves the lemma.
]

We also need

#lemma[
  If $phi$ is a rational character of $G$ and if $x,y in G$ are such that
  $[x] = [y]$, then $phi(x) = phi(y)$.
]<lem:rational-character-cyclic-generators>

#proof[
  Let $H = [x] = [y]$, and set $theta = phi|H$. Then $theta$ is a rational
  character of $H$, and suppose it is afforded by the matrix representation
  $bold(U): H -> Q_n$. Then
  $
    phi(x) = theta(x) = "trace of" bold(U)(x), quad
    phi(y) = theta(y) = "trace of" bold(U)(y).
  $
  But if $y = x^a$ then $bold(U)(y) = bold(U)(x)^a$, and the characteristic
  roots of $bold(U)(y)$ are the $a$th powers of those of $bold(U)(x)$. The
  characteristic roots of $bold(U)(x)$, say $epsilon_1,dots,epsilon_n$, are
  $h$th roots of $1$, where $h = [H:1]$. Thus
  $
    theta(x) = epsilon_1 + dots + epsilon_n, quad
    theta(y) = epsilon_1^a + dots + epsilon_n^a.
  $
  On the other hand we have $op("G.C.D.")(a,h) = 1$, since $y$ generates $H$,
  and thus the map $zeta -> zeta^a$ gives an automorphism of $Q(zeta)$, where
  $zeta$ is a primitive $h$th root of $1$. This map carries $theta(x)$ into
  $theta(y)$. But $theta(x) in Q$ since $theta$ is a rational character, and
  hence $theta(x) = theta(y)$. This proves the lemma.
]

Let us proceed with the proof of the induction theorem. Let $H_1,dots,H_m$ be a
full set of non-conjugate cyclic subgroups of $G$, and set $H_i = [x_i]$,
$1 <= i <= m$. Let $phi$ be any rational character of $G$, and define
$tau in cf(G)$ by means of
$ tau = sum_(i=1)^m frac([G:1] phi(x_i), [N(H_i):1]) f_(H_i)^G. $
Since each $f_(H_i)^G in T(G)$ and each coefficient lies in $Z$, it is clear
that also $tau in T(G)$. Artin's theorem will be proved as soon as we verify
that $tau(x) = [G:1] phi(x)$ for each $x in G$, for $[G:1] phi$ will then lie in
$T(G)$.

Let $x$ be any element of $G$. The cyclic group $[x]$ is conjugate to exactly
one $H_j$, and so there is a unique index $j$ (between $1$ and $m$) for which
$x$ is conjugate to some generator of $H_j$. Therefore
$
  f_(H_i)^G lr((x)) = 0 quad "if" i != j, quad
  f_(H_j)^G lr((x)) = [N(H_j):1],
$
and so
$
  tau(x) = frac([G:1] phi(x_j) [N(H_j):1], [N(H_j):1]) = [G:1] phi(x_j).
$
#source(294)
But $x$ is conjugate to a generator of $H_j$, say, $x scripts(=)_c y$, where
$[y] = H_j$. By the preceding lemma we have $phi(y) = phi(x_j)$, and thus
$phi(x) = phi(y) = phi(x_j)$. Therefore
$ tau(x) = [G:1] phi(x), $
and the theorem is established.

A striking consequence of this theorem is as follows:

#corollary[
  The number of non-isomorphic irreducible $Q G$-modules coincides with the
  number of non-conjugate cyclic subgroups of $G$.
]<cor:rational-irreducible-count-cyclic-subgroups>

#proof[
  Let $chi_1,dots,chi_t$ be a full set of irreducible rational characters of
  $G$, and let $H_1,dots,H_m$ be a full set of non-conjugate cyclic subgroups of
  $G$. We must show that $m = t$.

  On the one hand, each $f_(H_i)^G$ lies in $T(G)$, and hence is a $Z$-linear
  combination of the ${chi_j}$. Furthermore, the formula
  $ f_(H_i)^G lr((x_j)) = delta_(i j) [N(H_i):1] $
  shows that the ${f_(H_i)^G: 1 <= i <= m}$ are linearly independent over $Q$.
  This implies that $m <= t$.

  On the other hand, we know from § @sec:introduction-group-characters that the
  ${chi_j}$ are linearly independent over $Q$. Furthermore, by the proof of
  @th:artin-rational-induction, each $chi_j$, being a rational character, is a
  $Q$-linear combination of the ${f_(H_i)^G}$. Therefore $t <= m$. Together
  these inequalities show that $t = m$, which proves the result.
]

Further results on rational characters may be found in Takahashi
[@bib:TakahashiUndatedA].

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Verify the conclusion of Artin's theorem for the case $G = S_3$.
]<exc:artin-induction-symmetric-three>

#exercise[
  Let $G$ be a cyclic group of order $n$, generated by an element $x$. For each
  $d$ dividing $n$, let $theta_d$ denote a primitive $d$th root of $1$ over $Q$,
  and make $Q(theta_d)$ into a $Q G$-module by defining
  $ x dot.op alpha = theta_d alpha, quad alpha in Q(theta_d). $
  Prove that the modules ${Q(theta_d): d divides n}$ give a full set of
  non-isomorphic irreducible $Q G$-modules.
]<exc:rational-cyclic-group-cyclotomic-modules>

#exercise[
  Let $phi: G -> Z$ be a class function with the property that if $x,y in G$
  #source(295)
  are such that $[x] = [y]$, then $phi(x) = phi(y)$. Prove that
  $[G:1] phi in T(G)$.
]<exc:rationally-constant-class-function-induction>
