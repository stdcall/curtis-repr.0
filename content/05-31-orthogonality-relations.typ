#import "main-defs.typ": *
#import "statements.typ": *

== Orthogonality Relations <sec:orthogonality-relations>

#idx("Orthogonality relations", target: [@sec:orthogonality-relations])
Let us assume throughout this section that $K$ is a splitting field for the
finite group $G$. (Later in this section we shall choose $K$ to be the complex
field, but we do not make that assumption at the outset.) Let $Z_1, dots, Z_s$
be a full set of non-isomorphic irreducible $K G$-modules. For each $i$ between
$1$ and $s$, let $Z_i$ afford the matrix representation $bold(Z)_i$, where
$ bold(Z)_i lr((g)) = (a_(j k)^((i)) lr((g))), quad g in G, $
and let $zeta^((i))$ be the character of $Z_i$, so that
$ zeta^((i))(g) = sum_j a_(j j)^((i)) lr((g)), quad g in G. $
Set
$ z_i = (Z_i: K) = zeta^((i))(1). $

#source(230)We shall now obtain orthogonality relations which interconnect the
irreducible characters ${zeta^((i))}$. Rather than attempt to motivate each
step, we shall just manipulate freely so as to derive the desired relations. Let
$bold(C)$ be an arbitrary $z_m times z_n$ matrix over $K$, and set
$
  bold(B) = sum_(g in G) bold(Z)_m lr((g)) bold(C)
  bold(Z)_n lr((g^(-1))).
$<eq:representation-intertwining-average>
Using the fact that $bold(Z)_m$ and $bold(Z)_n$ are homomorphisms, we find at
once that
$ bold(Z)_m lr((h)) bold(B) = bold(B) bold(Z)_n lr((h)), quad h in G, $
so that $bold(B)$ intertwines the representations $bold(Z)_m$ and $bold(Z)_n$.
By Schur's lemma @th:schur-algebra-endomorphisms, we have $bold(B)=bold(0)$ when
$m != n$, whereas if $m=n$ it follows from the fact that $K$ is a splitting
field that $bold(B)$ is a scalar matrix $b_m I$, where $b_m$ is a constant
depending upon $m$ and upon the choice of $bold(C)$. Set $bold(C)=(c_(i l))$,
and compare the $(j,k)$-entry on both sides of
@eq:representation-intertwining-average, thereby obtaining
$
  sum_(g,t,l) a_(j t)^((m)) lr((g)) c_(t l) a_(l k)^((n)) lr((g^(-1)))
  = b_m delta_(j k) delta_(m n).
$
In particular, fix $u$ and $i$, and set $c_(t l)=delta_(t u) delta_(i l)$; then
we find
$
  sum_g a_(j u)^((m)) lr((g)) a_(i k)^((n)) lr((g^(-1)))
  = b_m delta_(j k) delta_(m n),
$<eq:coordinate-orthogonality-unspecialized>
and in particular
$
  sum_g a_(j u)^((m)) lr((g)) a_(i k)^((m)) lr((g^(-1)))
  = b_m delta_(j k)
$<eq:coordinate-orthogonality-same-representation>
where $b_m$ depends upon $m,u$, and $i$, say $b_m=b_m lr((u,i))$. In
@eq:coordinate-orthogonality-same-representation, set $g=h^(-1)$ so as to get
$
  sum_h a_(i k)^((m)) lr((h)) a_(j u)^((m)) lr((h^(-1)))
  = b_m lr((u,i)) delta_(j k).
$<eq:coordinate-orthogonality-inverse-substitution>
But, by @eq:coordinate-orthogonality-same-representation, the left-hand side of
the above equation is equal to $b_m lr((k,j)) delta_(i u)$. Therefore
$b_m lr((u,i)) delta_(j k)=b_m lr((k,j)) delta_(u i)$ for all $m,u,i,j,k$; thus
$b_m lr((i,i))$ is independent of $i$, and depends only upon $m$. Writing $b_m$
instead of $b_m lr((i,i))$, we have
$
  sum_g a_(j u)^((m)) lr((g)) a_(i k)^((n)) lr((g^(-1)))
  = b_m delta_(j k) delta_(u i) delta_(m n),
$<eq:matrix-coordinate-orthogonality>
and in this equation $b_m$ depends only on $m$ but not on $j,u,i$, or $k$. Now
fix $h in G$, multiply the above by $a_(l j)^((m)) lr((h))$, and sum on $j$.
Making use of the formula
$
  a_(l u)^((m)) lr((h g))
  = sum_j a_(l j)^((m)) lr((h)) a_(j u)^((m)) lr((g)),
$
#source(231)which is a consequence of
$ bold(Z)_m lr((h g)) = bold(Z)_m lr((h)) bold(Z)_m lr((g)), $
we then obtain
$
  sum_g a_(l u)^((m)) lr((h g)) a_(i k)^((n)) lr((g^(-1)))
  = a_(l k)^((m)) lr((h)) b_m delta_(i u) delta_(m n).
$
Now set $l=u$, $k=i$, and sum on $u$ from $1$ to $z_m$, on $i$ from $1$ to
$z_n$; the above yields
$
  sum_g zeta^((m))(h g) zeta^((n))(g^(-1))
  = zeta^((m))(h) b_m delta_(m n).
$<eq:translated-character-orthogonality>
In particular, when $h=1$, this becomes
$
  sum_g zeta^((m))(g) zeta^((n))(g^(-1)) = z_m b_m delta_(m n).
$<eq:character-orthogonality-unevaluated>
In order to evaluate $b_m$, we set $u=i$, and $j=k$ in
@eq:coordinate-orthogonality-same-representation, and then sum on $i$ from $1$
to $z_m$, thereby obtaining
$
  sum_(g,i) a_(j i)^((m)) lr((g)) a_(i j)^((m)) lr((g^(-1))) = z_m b_m.
$
The left-hand side is just the $(j,j)$-entry of
$ sum_g bold(Z)_m lr((g)) bold(Z)_m lr((g^(-1))). $
Since $bold(Z)_m lr((g)) bold(Z)_m lr((g^(-1)))=I$, we conclude that
$ b_m z_m = [G:1] quad "for each" m. $
Thus @eq:character-orthogonality-unevaluated may be rewritten in the form
$
  sum_g zeta^((m))(g) zeta^((n))(g^(-1)) = [G:1] delta_(m n),
$<eq:first-character-orthogonality>
which is our first orthogonality relation for the group characters.

Before proceeding with our discussion, we make the simplifying assumption that
$char K divides.not [G:1]$. Since $K$ is a splitting field for $G$ and since
$K G$ is semi-simple, the proof of
Theorem~@th:irreducible-number-conjugate-classes shows that the number of
non-isomorphic irreducible $K G$-modules coincides with the number of conjugate
classes in $G$. Let us denote these classes by
$ frak(C)_1 (=1), frak(C)_2, dots, frak(C)_s. $
By @prop:group-character-class-function, the value $zeta^((m))(g)$ depends only
upon the class to which $g$ belongs, so we may define
$
  zeta_i^((m)) = zeta^((m))(g) quad "for any" g in frak(C)_i.
$<eq:character-conjugacy-class-values>

#source(232)Let us also introduce the symbol $frak(C)_(i^*)$ which is to denote
the class consisting of the inverses of the elements in $frak(C)_i$.
Specifically, we have

#definition[
  Let $G$ be a group with conjugate classes $frak(C)_1, dots, frak(C)_s$. For
  each $i$, define an integer $i^*$ by the rule
  $ g in frak(C)_i quad "if and only if" quad g^(-1) in frak(C)_(i^*). $
]<def:inverse-conjugacy-class>

In that case we have for each $m$,
$ zeta^((m))(g^(-1)) = zeta_(i^*)^((m)) quad "for all" g in frak(C)_i. $
For the remainder of this chapter, let
$ h_i = "number of elements in" frak(C)_i, quad 1 <= i <= s. $
By grouping the terms in @eq:first-character-orthogonality according to the
class in which $g$ lies, we obtain
$
  sum_(i=1)^s h_i zeta_i^((m)) zeta_(i^*)^((n)) = [G:1] delta_(m n).
$<eq:class-character-row-orthogonality>
Let $bold(Z)$ be the $s times s$ matrix whose $(i,j)$-entry is $zeta_j^((i))$,
and let $bold(W) in K_s$ have $(i,j)$-entry $h_i zeta_(i^*)^((j))$. Then
equation @eq:class-character-row-orthogonality is equivalent to the statement
that
$ bold(Z) bold(W) = [G:1] I. $
Since we are assuming that $[G:1] != 0$ in $K$, we may conclude that $bold(Z)$
and $bold(W)$ are non-singular and that
$ bold(W) = [G:1] bold(Z)^(-1). $
Therefore we have $bold(W) bold(Z)=[G:1] I$, which yields
$
  sum_(n=1)^s h_i zeta_(i^*)^((n)) zeta_j^((n)) = [G:1] delta_(i j).
$<eq:class-character-column-orthogonality-weighted>
Now $h_i divides [G:1]$ so that $h_i != 0$ in $K$, and we may therefore divide
by $h_i$ in the above equation. Letting $g_i$ denote an element of class
$frak(C)_i$, $1 <= i <= s$, we have consequently
$
  sum_(n=1)^s zeta^((n))(g_i) zeta^((n))(g_j^(-1))
  = frac([G:1], h_i) delta_(i j).
$<eq:second-character-orthogonality>
This is our second important orthogonality relation.

Setting $g_i=g_j=1$, so that also $h_i=1$, the above yields the familiar
relation [see @eq:group-order-sum-square-degrees]
#source(233)
$ sum_(n=1)^s z_n^2 = [G:1]. $<eq:character-degrees-square-sum>
The orthogonality relations @eq:matrix-coordinate-orthogonality and
@eq:second-character-orthogonality are by no means independent of one another,
and indeed Nagao [@bib:Nagao1959] has shown that by assuming only
@eq:second-character-orthogonality with $g_i=1$, it is possible to derive
formulas @eq:matrix-coordinate-orthogonality and
@eq:second-character-orthogonality.

As a simple consequence of the orthogonality relations, we give a criterion for
the irreducibility of a $K G$-module in terms of its character.

#claim[
  Let $M$ be a $K G$-module with character $mu$, where $K$ is a splitting field
  for $G$ such that $char K=0$. Then $M$ is irreducible if and only if
  $ sum_(g in G) mu(g) mu(g^(-1)) = [G:1]. $
]<prop:character-irreducibility-criterion>
#proof[
  In terms of the earlier notation, we may write
  $
    M approx a_1 Z_1 + dots + a_s Z_s, quad
    mu=a_1 zeta^((1))+dots+a_s zeta^((s)).
  $
  Then
  $
    sum_g mu(g) mu(g^(-1))
    &= sum_g sum_(i,j) a_i a_j zeta^((i))(g) zeta^((j))(g^(-1)) \
    &= sum_(i,j) a_i a_j [G:1] delta_(i j) \
    &= [G:1] sum_(i=1)^s a_i^2,
  $
  which at once implies the desired result.
]

Finally we turn to the case where $K$ is the complex field. For $alpha in K$,
let $overline(alpha)$ be its complex conjugate. If $alpha$ is a root of unity,
then
$ abs(alpha)^2 = alpha overline(alpha) = 1, $
so that
$ overline(alpha) = alpha^(-1). $
But if $bold(T)$ is a matrix representation of $G$ in $K$, each characteristic
root of $bold(T)(g)$, $g in G$, is a root of unity. Since the characteristic
roots of $bold(T)(g^(-1))$ are the inverses of those of $bold(T)(g)$, we
conclude that
$ tr bold(T)(g^(-1)) = overline(tr bold(T)(g)). $
Hence if $tau$ is the character of $bold(T)$, we have
$ tau(g^(-1)) = overline(tau(g)), quad g in G. $

#source(234)In terms of complex conjugates, our main orthogonality relations now
become
$
  sum_(g in G) zeta^((m))(h g) overline(zeta^((n))(g))
  = frac(zeta^((m))(h) [G:1], z_m) delta_(m n),
$<eq:complex-translated-character-orthogonality>
$
  sum_(g in G) zeta^((m))(g) overline(zeta^((n))(g)) = [G:1] delta_(m n),
$<eq:complex-character-row-orthogonality>
$
  sum_(i=1)^s h_i zeta_i^((m)) overline(zeta_i^((n))) = [G:1] delta_(m n),
$<eq:complex-class-row-orthogonality>
$
  sum_(n=1)^s zeta_i^((n)) overline(zeta_j^((n)))
  = sum_(n=1)^s zeta_i^((n)) zeta_(j^*)^((n))
  = frac([G:1], h_i) delta_(i j).
$<eq:complex-character-column-orthogonality>
It is convenient to introduce the following terminology

#definition[
  The representation $g mapsto (1)$, $g in G$, is called the _1-representation_
  of $G$. Its character $zeta^((1))$ is the _1-character_ (or _principal
  character_) of $G$.
  #idx("One-character", target: [@def:principal-group-character])
  #idx("One-representation", target: [@def:principal-group-character])
  #idx("Principal character", target: [@def:principal-group-character])
]<def:principal-group-character>

#theorem[
  For $1 <= i <= s$, define $overline(zeta^((i))): K G -> K$ by means of
  $ overline(zeta^((i))): g mapsto overline(zeta^((i))(g)), quad g in G, $
  where $K$ is the complex field. Then $overline(zeta^((i)))$ is one of the
  irreducible characters ${zeta^((j))}$.
]<th:conjugate-irreducible-character>
#proof[
  Let $zeta^((i))$ be the character of the matrix representation $bold(Z)_i$.
  The mapping
  $ bold(U): g mapsto attach(bold(Z)_i, tl: t) lr((g^(-1))), quad g in G, $
  where $attach(bold(Z), tl: t)$ is the transpose of $bold(Z)$, is again an
  irreducible matrix representation of $G$. The character $eta$ afforded by
  $bold(U)$ is given by
  $
    eta(g) & = tr attach(bold(Z)_i, tl: t) lr((g^(-1))) \
           & = tr bold(Z)_i lr((g^(-1))) = overline(zeta^((i))(g)).
  $
  This completes the proof.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $mu$ and $nu$ be complex-valued functions on $G$. Define their inner
  product by
  $ (mu,nu) = [G:1]^(-1) sum_(g in G) mu(g) nu(g^(-1)). $
  #idx("Inner product of characters")
  Prove that
  #source(235)
  $ (zeta^((i)),zeta^((j))) = (zeta^((j)),zeta^((i))) = delta_(i j). $
  Moreover prove that $zeta^((1)), dots, zeta^((s))$ form a basis for the
  complex vector space of class functions on $G$, and that if $phi$ is any class
  function on $G$, we have
  $ phi = sum_(i=1)^s (phi,zeta^((i))) zeta^((i)). $
  Now let ${a_(t u)^((i))}$ denote the coordinate functions of the irreducible
  representations $bold(Z)_1, dots, bold(Z)_s$, given by the formulas
  $
    bold(Z)_i lr((g)) = (a_(t u)^((i)) lr((g))), quad
    1 <= i <= s, 1 <= t,u <= z_i.
  $
  Prove that
  $
    (a_(t u)^((i)),a_(v w)^((j)))
    = frac(delta_(i j) delta_(t w) delta_(u v), z_i).
  $
  Finally prove that any complex-valued function $psi$ on $G$ can be expressed
  as a linear combination of the coordinate functions
  $ psi(g) = sum xi_(j k)^i a_(j k)^((i)) lr((g)), quad g in G, $
  where the coefficients are given by
  $ xi_(j k)^i = z_i (psi,a_(k j)^((i))). $
]<exc:coordinate-function-expansion>

#exercise[
  Let $[G:1]=2 N-1$, and let $zeta$ be any $zeta^((i))$ distinct from the
  1-character $zeta^((1))$. Prove that $zeta != overline(zeta)$ and hence that
  $zeta$ is not the character of any real irreducible representation of $G$.
  Therefore the only real absolutely irreducible representation of $G$ is the
  1-representation. #hint[@exc:odd-order-real-absolutely-irreducible][
    Suppose $zeta=overline(zeta)$ and $zeta != zeta^((1))$. Then by
    @eq:first-character-orthogonality we have $sum_g zeta(g)=0$, so
    $ sum_(g != 1) zeta(g) = -zeta(1). $
    We shall show later that $zeta(1) divides [G:1]$ [see
    @th:irreducible-degree-divides-group-order], so that $zeta(1)$ is an odd
    rational integer. On the other hand, the elements of $G$ distinct from $1$
    may be arranged in $N-1$ disjoint pairs
    $ {g_2,g_2^(-1)}, {g_3,g_3^(-1)}, dots, {g_N,g_N^(-1)} $
    since only the identity element of a group of odd order can coincide with
    its inverse. Thus
    $
      sum_(g != 1) zeta(g) & = sum_(i=2)^N {zeta(g_i)+zeta(g_i^(-1))}
                             = sum_i {zeta(g_i)+overline(zeta(g_i))} \
                           & = 2 sum_(i=2)^N zeta(g_i),
    $
    using $zeta=overline(zeta)$. Therefore
    $ sum_(i=2)^N zeta(g_i) = -frac(1, 2) zeta(1), $
    #source(236)which is impossible since the left-hand side is an algebraic
    integer.
  ]<hint:odd-order-real-absolutely-irreducible>
]<exc:odd-order-real-absolutely-irreducible>

#exercise[
  Let $zeta$ be any $zeta^((i))$ such that $z=zeta(1)>1$. Then $zeta(g)=0$ for
  at least one element $g in G$. (Burnside [@bib:Burnside1904]).
  #hint[@exc:nonlinear-irreducible-character-zero][
    Assume $zeta(g) != 0$ for all $g in G$. We shall obtain a contradiction by
    using the orthogonality relation @eq:complex-class-row-orthogonality:
    $ z^2 + sum_(i=2)^s h_i abs(zeta(g_i))^2 = [G:1] $
    where $g_i in frak(C)_i$. For fixed $x in G$ of order $m$ (say), the
    elements ${x^r: 1 <= r <= m, (r,m)=1}$ fall into $u$ classes (say), each
    class containing the same number $t$ of these elements, with $t u=phi(m)$.
    Let $y_1, dots, y_u$ be representatives chosen from these classes. Then
    $
      t dot sum abs(zeta(y_i))^2 = sum_(1 <= r <= m, (r,m)=1) abs(zeta(x^r))^2.
    $
    Now $zeta(x) overline(zeta(x))$ is a sum of $m$th roots of $1$, and lies in
    $Q(root(m, 1))$. Considered as an element of this field, it has $phi(m)$
    algebraic conjugates, given by the terms on the right-hand side of the above
    equation. Therefore this right-hand side is the sum of all the algebraic
    conjugates of $abs(zeta(x))^2$; since $zeta(x) != 0$ by hypothesis, the
    right-hand side is a rational integer greater than or equal to $phi(m)$ by
    Exercise~@exc:conjugate-absolute-squares-bound. Each $x in G$, $x != 1$,
    determines a collection $W(x)$ of classes of $G$, and two such collections
    $W(x),W(x')$ either coincide or are disjoint. Let $x != 1$ range over a
    system of elements of $G$ such that $union.big_x W(x)$ contains each class
    not equal to ${1}$ exactly once. Then
    $
      sum_(j != 1) h_j abs(zeta(g_j))^2
      &= sum_x sum_(W(x)) h_i abs(zeta(y_i))^2 \
      &>= sum_x sum_(W(x)) h_i dot 1 = sum_(j != 1) h_j = [G:1]-1.
    $
    Thus
    $ [G:1] = z^2 + sum_(i=2)^s h_i abs(zeta(g_i))^2 >= z^2 + [G:1]-1, $
    which gives a contradiction.
  ]<hint:nonlinear-irreducible-character-zero>
]<exc:nonlinear-irreducible-character-zero>
