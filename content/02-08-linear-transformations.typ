#import "main-defs.typ": *
#import "statements.typ": *

== Linear Transformations <sec:linear-transformations>

#idx("Linear transformations", target: [@sec:linear-transformations])

#source(38)
Let $M$ and $N$ be commutative groups, written additively, and let

$ Hom(M, N) $

denote the set of all homomorphisms of $M$ into $N$. If we define the sum of two
homomorphisms $f$ and $g$ by the rule

$ (f + g)m = f(m) + g(m), quad m in M, $<eq:homomorphism-addition>

then $Hom(M, N)$ becomes a commutative group.

The additive group $Hom(M, M)$ becomes a ring with an identity element if we
define multiplication of homomorphisms by composition, namely

$ (f g)m = f(g(m)), quad m in M. $<eq:homomorphism-composition>

Now let $M$ and $N$ be vector spaces over a field $K$. Then

$ Hom_K lr((M, N)) $

denotes the subgroup of $Hom(M, N)$ consisting of all mappings $f in Hom(M, N)$
such that

$ f(alpha m) = alpha f(m), quad alpha in K, m in M. $

The mappings in $Hom_K lr((M, N))$ are called _linear transformations_ #idx(
  "Linear transformations",
  "definition of",
) or sometimes _$K$-homomorphisms_#idx("K-homomorphisms") or _$K$-linear
transformations_.#idx("K-linear transformations") The group $Hom_K lr((M, N))$
becomes a vector space over $K$ if we define for each $alpha in K$ and each
$f in Hom_K lr((M, N))$,

$ (alpha f)m = alpha f(m), quad m in M. $

In particular, $Hom_K lr((M, M))$ is simultaneously a ring and a vector space
over $K$, with the ring multiplication and the scalar multiplication linked by
the relation

$
  alpha(f g) = (alpha f)g = f(alpha g), quad
  f, g in Hom_K lr((M, M)), alpha in K.
$

Now let $M$ be a finite-dimensional space, and let $B = {m_1, dots.c, m_n}$ be a
basis of $M$ over $K$. We shall usually denote the linear transformations of $M$
by $T, U, dots.c$. For $T in Hom_K lr((M, M))$, let

$
  T m_i = alpha_(1 i) m_1 + dots.c + alpha_(n i) m_n
  = sum_(j=1)^n alpha_(j i) m_j, quad
  1 <= i <= n,
$<eq:linear-transformation-coordinates>

where the ${alpha_(j i)}$ are elements of $K$ which are uniquely determined
#source(39)
by $T$ and the basis $B$. Let $bold(T)$ denote the $n times n$ matrix whose
$(j, i)$ entry is $alpha_(j i)$, where in general the $(r, s)$ entry of a matrix
means the element appearing in the $r$th row and $s$th column. Then the
constants ${alpha_(k i), 1 <= k <= n}$ given in
@eq:linear-transformation-coordinates form the $i$th column of $bold(T)$. For
example, let

$
  T m_1 = 3 m_1 - m_2, \
  T m_2 = m_2 + 2 m_3, \
  T m_3 = -m_1 + m_3;
$

then the matrix $bold(T)$ of $T$ with respect to the basis ${m_1, m_2, m_3}$ is

$ bold(T) = mat(delim: "[", 3, 0, -1; -1, 1, 0; 0, 2, 1). $

The action of the linear transformation $T$ on any vector $m in M$ is completely
determined by the matrix $bold(T)$; for, letting $m = sum xi_i m_i$,
$xi_i in K$, we have

$
  T m = sum_(i=1)^n xi_i T m_i
  = sum_(i=1)^n xi_i sum_(j=1)^n alpha_(j i) m_j
  = sum_(j=1)^n sum_(i=1)^n xi_i alpha_(j i) m_j.
$

We call $bold(T)$ the _matrix of $T$ with respect to the basis $B$_.
#idx("Matrix with respect to a basis")

The set of all $n times n$ matrices with coefficients in $K$ is a ring and a
vector space over $K$, provided that we define addition, multiplication, and
scalar multiplication by the familiar formulas

$
  (alpha_(i j)) + (beta_(i j)) = (alpha_(i j) + beta_(i j)), \
  (alpha_(i j))(beta_(i j)) = (gamma_(i j)), quad "where"
  gamma_(i j) = sum_(k=1)^n alpha_(i k) beta_(k j), \
  xi(alpha_(i j)) = (xi alpha_(i j)), quad xi in K.
$

We denote this ring by $K_n$ throughout this book, and shall sometimes speak of
the matrices in $K_n$ as _matrices over $K$_.#idx("Matrices over a field")

The mapping $T -> bold(T)$ which assigns to each linear transformation $T$ its
matrix with respect to a fixed basis $B$, is easily seen to be a one-to-one
mapping of $Hom_K lr((M, M))$ onto $K_n$, which is both a ring isomorphism and a
vector space isomorphism. We shall leave as an exercise the task of checking
most of these assertions and shall work out in detail only the fact that the
mapping preserves products, since this requirement dictated the original
definition of the matrix of $T$. We have to show that if

#source(40)
$ (T U)m_i = sum_(j=1)^n gamma_(j i) m_j, $

then the matrix $(gamma_(i j)) = bold(T) bold(U)$. Let

$
  T m_i = sum alpha_(j i) m_j quad "and" quad
  U m_i = sum beta_(j i) m_j;
$

then

$
  T U m_i & = T(U m_i) = T(sum beta_(j i) m_j) \
          & = sum_(j=1)^n beta_(j i)(T m_j)
            = sum_(j=1)^n beta_(j i)(sum_(k=1)^n alpha_(k j) m_k) \
          & = sum_(k=1)^n sum_(j=1)^n alpha_(k j) beta_(j i) m_k.
$

Then $gamma_(k i) = sum_(j=1)^n alpha_(k j) beta_(j i)$, and our assertion is
proved.

A _unit_#idx("Unit") in a ring $R$ with 1 is any element $x in R$ which has a
two-sided multiplicative inverse $y$ in $R$. Thus $x$ is a unit if and only if
for some $y in R$,

$ x y = y x = 1. $

We also say that $x$ is an _invertible element_#idx("Invertible element") of $R$
in this case and write $y = x^(-1)$. The set of all units in $R$ is obviously a
multiplicative group.

The group of units in $Hom_K lr((M, M))$ is called the _general linear
group_#idx("General linear group") $GL(M)$. Therefore an element $T$ of
$Hom_K lr((M, M))$ is in $GL(M)$ if and only if $T$ is invertible; i.e., for
some $T^(-1) in Hom_K lr((M, M))$, we have

$ T T^(-1) = T^(-1) T = 1, $

where 1 denotes the identity operator on $M$.

Let us fix a basis of $M$; then, to each $T in Hom_K lr((M, M))$, there
corresponds a matrix $bold(T)$. The mapping $T -> bold(T)$ maps $GL(M)$ onto the
group of units of $K_n$, which we denote by $GL(n, K)$.

It is necessary for us to determine what effect a change of basis in $M$ has on
the matrix $bold(T)$ associated with a linear transformation $T$. Let
$bold(T) = (alpha_(i j))$ and $bold(T)' = (alpha'_(i j))$ be the matrices of $T$
with respect to the bases $B = {m_1, dots.c, m_n}$ and
$B' = {m'_1, dots.c, m'_n}$, respectively. We may write

$ m_i = sum_(j=1)^n sigma_(j i) m'_j, $<eq:basis-change-coordinates>

where $bold(S) = (sigma_(i j))$ is an invertible matrix in $K_n$. By
@eq:linear-transformation-coordinates and @eq:basis-change-coordinates,
#source(41)
we have for every $i$,

$
  T m_i & = sum_(j=1)^n sigma_(j i)(T m'_j)
          = sum_(j=1)^n sigma_(j i)(sum_(k=1)^n alpha'_(k j) m'_k) \
        & = sum_(k=1)^n (sum_(j=1)^n alpha'_(k j) sigma_(j i)) m'_k,
$

whereas, on the other hand,

$
  T m_i & = sum_(j=1)^n alpha_(j i) m_j
          = sum_(j=1)^n alpha_(j i)(sum_(k=1)^n sigma_(k j) m'_k) \
        & = sum_(k=1)^n (sum_(j=1)^n sigma_(k j) alpha_(j i)) m'_k.
$

We obtain by comparison $bold(T)' bold(S) = bold(S) bold(T)$, and therefore

$ bold(T)' = bold(S) bold(T) bold(S)^(-1). $<eq:matrix-basis-change>

Conversely, for any invertible matrix $bold(S) = (sigma_(i j))$ in $K_n$, we may
define a new basis of $M$ by @eq:basis-change-coordinates. The matrix of $T$
with respect to the new basis ${m'_1, dots.c, m'_n}$ is then
$bold(S) bold(T) bold(S)^(-1)$.

We can use the mapping $T -> bold(T)$ to define the determinant of a linear
transformation $T$.#idx("Determinant of a linear transformation") If we set

$ |T| = |bold(T)| = det bold(T), $

the multiplication theorem for determinants applied to @eq:matrix-basis-change
guarantees that $|T|$ is independent of the choice of the basis $B$. The
determinant gives us a useful criterion for membership in $GL(M)$, namely,
$T in GL(M)$ if and only if $|T| != 0$.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Define the _trace_ of a matrix $bold(A) = (alpha_(i j))$ in $K_n$ by
  $tr bold(A) = sum_(i=1)^n alpha_(i i)$. Prove that
  $tr(bold(A) bold(B)) = tr(bold(B) bold(A))$ for $bold(A), bold(B)$ in $K_n$.
  Hence prove that, if we define the trace of a linear transformation#idx(
    "Trace of a matrix",
    target: [@exc:linear-transformation-trace],
  ) by

  $ tr T = tr bold(T), $<eq:linear-transformation-trace>

  the trace function is a well-defined additive map of $Hom_K lr((M, M))$ into
  $K$ such that $tr(T_1 T_2) = tr(T_2 T_1)$, $T_i in Hom_K lr((M, M))$.
]<exc:linear-transformation-trace>

#exercise[
  Let $bold(T)$ be the matrix of a linear transformation $T$ in
  $Hom_K lr((M, M))$. Let $lambda$ be a transcendental element over $K$, and
  define the _characteristic polynomial_ of $T$ to be $|lambda I - bold(T)|$,
  where $I$ is the identity matrix in $K_n$. Show that the characteristic
  polynomial does not depend on the choice of a basis of $M$;
  #source(42)
  that is, if $bold(T)'$ is the matrix of $T$ relative to some other basis of
  $M$, then

  $ |lambda I - bold(T)'| = |lambda I - bold(T)|. $

  Also prove that

  $
    |lambda I - bold(T)| = lambda^n - (tr bold(T))lambda^(n-1)
    + dots.c + (-1)^n |bold(T)|
  $

  for $bold(T) in K_n$.
]<exc:linear-transformation-characteristic-polynomial>
