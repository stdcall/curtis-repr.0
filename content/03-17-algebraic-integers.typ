#import "main-defs.typ": *
#import "statements.typ": *

== Algebraic Integers <sec:algebraic-integers>

We assume that the reader is familiar with the rudiments of Galois theory, as
well as with the material in the preceding section of this chapter and in the
early sections of Chapter~@ch:representations-and-modules. Let $Q$ denote the
rational field throughout this chapter, and let $Z$ be the ring of rational
integers. Let $x$ be an indeterminate over $Q$. A polynomial in $R[x]$ is
_monic_ if its leading coefficient is 1. For an element $alpha$ of a finite
extension of $Q$, let $op("Irr")(alpha, Q)$ denote the unique monic irreducible
polynomial in $Q[x]$ of which $alpha$ is a zero. #idx("Algebraic integers")#idx(
  "Integers, algebraic",
)
#idx("Monic polynomial")

#definition[
  #source(115)An _algebraic integer_ is an element $alpha$ of some finite
  extension of $Q$ for which $op("Irr")(alpha, Q) in Z[x]$. Obviously, all
  elements of $Z$ are algebraic integers.
  #idx("Algebraic integers", "definition of")
]<def:algebraic-integer>

#theorem[
  Any zero of a monic polynomial in $Z[x]$ is an algebraic integer.
]<th:monic-polynomial-integrality>

#proof[
  Let $alpha$ be a zero of the monic polynomial $h(x) in Z[x]$, where $h(x)$ may
  be reducible. If $f(x) = op("Irr")(alpha, Q)$, we have
  $ h(x) = f(x) g(x), quad g(x) in Q[x]. $<eq:monic-minimal-factor>
  The polynomial $f(x)$ has rational coefficients; let us write
  $f(x) = c F(x) slash a$, where $a$ and $c$ are positive integers, and where
  $F(x) in Z[x]$ is a _primitive_ polynomial (that is, the G.C.D. of the
  coefficients of $F(x)$ is 1). Similarly, write $g(x) = d G(x) slash b$, where
  $G(x) in Z[x]$ is primitive and $b$ and $d$ are positive integers. From
  @eq:monic-minimal-factor we obtain
  $ c d F(x) G(x) = a b h(x). $<eq:primitive-factor-clearing>
  If we can show that the product $F(x) G(x)$ of the two primitive polynomials
  $F(x)$, $G(x)$ is again primitive, then @eq:primitive-factor-clearing will
  imply that $a b = c d$, whence $F(x) G(x) = h(x)$. Therefore $F(x)$ must be
  monic, so $c = a$, and $f(x) in Z[x]$. This implies the desired conclusion.
  #idx("Primitive polynomial")

  Suppose $F(x) G(x)$ were not primitive; there would then exist a rational
  prime $p$ such that
  $ F(x) G(x) ≡ 0 quad (mod p) $<eq:primitive-product-mod-prime>
  coefficientwise. Let $overline(Z)$ be the finite field $Z slash p Z$, and let
  $overline(F)(x) in overline(Z)[x]$ be gotten from $F(x)$ by replacing each
  coefficient of $F(x)$ by its residue class mod $p$. Since $F(x)$ and $G(x)$
  are both primitive, we have $overline(F)(x) != 0$, $overline(G)(x) != 0$.
  However, $overline(F G) = overline(F) overline(G)$, so
  @eq:primitive-product-mod-prime implies $overline(F)(x) overline(G)(x) = 0$.
  This is a contradiction: we have two non-zero polynomials in $overline(Z)[x]$
  whose product is zero.
]

We now obtain a second characterization of algebraic integers, which is more
useful for our purposes.

#theorem[
  An element $alpha$ of an extension field of $Q$ is an algebraic integer if and
  only if $Z[alpha]$ is a finitely generated $Z$-module.
]<th:integer-finite-generated-ring>

#proof[
  If $alpha$ is an algebraic integer, then clearly
  $ Z[alpha] = Z ⊕ Z alpha ⊕ Z alpha^2 ⊕ dots ⊕ Z alpha^(m-1), $
  where $m$ is the degree of $op("Irr")(alpha, Q)$.

  #source(116)Suppose, conversely, that $Z[alpha]$ is a finitely generated
  $Z$-module, say
  $ Z[alpha] = Z f_1 lr((alpha)) + dots + Z f_n lr((alpha)), $
  with each $f_i lr((x)) in Z[x]$. Choose $N$ greater than the degrees of all
  the ${f_i lr((x))}$. Since $alpha^N in Z[alpha]$, we may write
  $
    alpha^N = a_1 f_1 lr((alpha)) + dots + a_n f_n lr((alpha)),
    quad a_i in Z.
  $
  But this shows that $alpha$ is a zero of a monic polynomial in $Z[x]$, and so
  $alpha$ is an algebraic integer. This completes the proof.
]

#corollary[
  Let $alpha$, $beta$ be elements of a finite extension of $Q$. If $alpha$ and
  $beta$ are algebraic integers, so are $alpha ± beta$ and $alpha beta$.
]<cor:integers-ring-closure>

#proof[
  From the hypothesis we see that $Z[alpha]$ and $Z[beta]$ are finitely
  generated $Z$-modules, say $Z[alpha] = sum_i Z alpha_i$,
  $Z[beta] = sum_j Z beta_j$. Then
  $Z[alpha, beta] = Z[alpha][beta] = sum_i Z[beta] alpha_i
  = sum_(i,j) Z beta_j alpha_i$, so $Z[alpha, beta]$ is finitely generated. Then
  every $Z$-submodule of $Z[alpha, beta]$ is also finitely generated. Since
  $Z[alpha + beta]$, $Z[alpha - beta]$, and $Z[alpha beta]$ are all submodules
  of $Z[alpha, beta]$, the result now follows from
  Theorem~@th:integer-finite-generated-ring.
]

#definition[
  An _algebraic number field_ is a finite extension field of $Q$.
]<def:algebraic-number-field>

Let $R = op("alg. int."){K}$ denote the set of all algebraic integers contained
in an algebraic number field $K$. By @cor:integers-ring-closure, $R$ is a
subring of $K$, and so $R$ is obviously an integral domain. We claim that $K$ is
the quotient field of $R$. For let $r in K$ be a zero of the primitive
irreducible polynomial $g(x) in Z[x]$, and let
$
  g(x) = a_0 x^n + a_1 x^(n-1) + dots + a_n,
  quad a_i in Z, a_0 != 0.
$
Then $a_0 r$ is a zero of
$ y^n + a_1 y^(n-1) + a_0 a_2 y^(n-2) + dots + a_0^(n-1) a_n, $
a monic polynomial in $Z[y]$. Hence $a_0 r in R$, and, since
$a_0 in Z subset R$, this shows that $r$ is a quotient of elements of $R$. (In
fact, it establishes the stronger result that every element of $K$ is the
quotient of an algebraic integer and a rational integer.)

#theorem[
  Let $R = op("alg. int."){K}$, where $K$ is an algebraic number field. Then $R$
  is a finitely generated $Z$-module, and $(R: Z) = (K: Q)$.
]<th:ring-integers-finite-free>

#proof[
  Since $K$ is a finite separable extension of $Q$, there exists an element
  $r in K$ such that $K = Q(r)$. By the above discussion, we #source(117)may
  then choose $a in Z$, $a != 0$ such that $a r in R$. Set $alpha = a r$; we
  then have $K = Q(alpha)$ and $Z[alpha] subset R$.

  Now let $beta in R$; we may write
  $ beta = sum_(i=0)^(n-1) b_i alpha^i, quad b_i in Q, $
  where $n = (K: Q)$. Let $alpha = alpha_1, alpha_2, dots, alpha_n$ be the
  distinct conjugates of $alpha$ in some normal extension $L$ of $Q$ which
  contains $K$. Then the conjugates of $beta$ in $L$ are
  $beta = beta_1, beta_2, dots, beta_n$ (not necessarily distinct) where
  $
    beta_j = sum_(i=0)^(n-1) b_i alpha_j^i,
    quad 1 <= j <= n.
  $<eq:integer-conjugate-linear-system>
  Let $A$ denote the $n times n$ matrix whose $(i, j)$ entry is $alpha_j^(i-1)$;
  since ${alpha_1, dots, alpha_n}$ are distinct, the van der Monde determinant
  $abs(A)$ is not 0. Further, $abs(A)^2$ is unchanged by all automorphisms in
  the Galois group of $L$ over $Q$ and so must lie in $Q$. On the other hand,
  $abs(A)^2$ is a polynomial with rational integral coefficients in the
  algebraic integers ${alpha_j^i}$. Therefore, $abs(A)^2$ is also an algebraic
  integer. However, the only rational numbers which are algebraic integers are
  the rational integers, and therefore $abs(A)^2 in Z$. Thus, setting
  $c = abs(A)^2$, we see that $c$ is a non-zero element of $Z$.
  #idx("Van der Monde determinant")

  We now use Cramer's rule to solve equations
  @eq:integer-conjugate-linear-system for the coefficients ${b_i}$, obtaining
  $
    b_i = abs(A)^(-1) sum_(j=1)^n gamma_(i j) beta_j,
    quad 0 <= i <= n - 1,
  $
  where the ${gamma_(i j)}$ are polynomials with rational integral coefficients
  in the ${alpha_j^i}$. Therefore each $gamma_(i j)$ is an algebraic integer
  (lying in $L$, but not necessarily in $K$); since each $beta_j$ is an
  algebraic integer, we deduce that, for each $i$, $c b_i$ is an algebraic
  integer. However, $c b_i in Q$, and consequently $c b_i in Z$ (see
  Exercise~@exc:rational-integer-criterion). Thus, every $beta in R$ is
  expressible in the form
  $ beta = c^(-1) sum_(i=0)^(n-1) a_i alpha^i, quad a_i in Z, $
  which shows that $R subset c^(-1) Z[alpha]$. Since $c^(-1) Z[alpha]$ is a
  finitely generated $Z$-module, each of its submodules is also finitely
  generated. Therefore $R$ is a finitely generated torsion-free $Z$-module and
  so must have a $Z$-basis. Finally, it is easily seen that any $Z$-basis of $R$
  is also a $Q$-basis for $K$.
]

#source(118)The preceding proof also establishes

#claim[
  Let $R = op("alg. int."){K}$, where $(K: Q) = n$, and let $alpha in R$ be such
  that $K = Q(alpha)$. Let $alpha_1, dots, alpha_n$ be the conjugates of $alpha$
  over $Q$, and set
  $ c = product_(1 <= i < j <= n) (alpha_i - alpha_j)^2. $
  Then
  $ c dot R subset Z[alpha]. $
]<prop:discriminant-clears-denominators>

We now make the following definition:

#definition[
  A ring is _noetherian_ if its left ideals satisfy the A.C.C.
  #idx("Noetherian ring")
]<def:noetherian-ring>

We have shown in §@ss:module-finiteness-conditions that if a ring $R$ is
noetherian, the submodules of an $R$-module $M$ satisfy the A.C.C. if and only
if $M$ is finitely generated, and that any submodule of a finitely generated
$R$-module is also finitely generated.

Now let $R$ be the ring of all algebraic integers in the algebraic number field
$K$. We shall show that $R$ is a noetherian ring. Let $L$ be an ideal in $R$.
Since $Z subset R$, clearly $L$ is a $Z$-submodule of $R$, and so $L$ is
finitely generated as $Z$-module. Therefore $L$ is also finitely generated as
$R$-module. We have thus established that any submodule of $lmodule(R, R)$ is
finitely generated, which implies by @th:noetherian-equivalences that the
submodules of $lmodule(R, R)$ satisfy the A.C.C. Hence $R$ is noetherian.

#definition[
  Let $R$ be an integral domain with quotient field $K$. We say that $R$ is
  _integrally closed_ in $K$ if, whenever $r in K$ is such that the ring $R[r]$
  is a finitely generated $R$-module, then $r in R$.
  #idx("Integrally closed")
]<def:integrally-closed>

We show that if $R = op("alg. int."){K}$, where $K$ is a finite extension field
of $Q$, then indeed $R$ is integrally closed in $K$. Let $r in K$ be such that
$R[r]$ is finitely generated as $R$-module. Since $R$ is a finitely generated
$Z$-module, it follows that $R[r]$ is also a finitely generated $Z$-module. But
then any $Z$-submodule of $R[r]$ is finitely generated, so in particular $Z[r]$
is a finitely generated $Z$-module. By Theorem~@th:integer-finite-generated-ring
it follows that $r in R$.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Prove that a rational number is an algebraic integer if and only if it is a
  rational integer.
]<exc:rational-integer-criterion>

#exercise[
  The _content_ of a polynomial $f(x) in Z[x]$ is defined to be the G.C.D. of
  #source(119)its coefficients. Prove that for $f(x), g(x) in Z[x]$, {content of
  $f(x)$} {content of $g(x)$} = content of $f(x) g(x)$. #idx(
    "Content of a polynomial",
  )#idx("Polynomial, content of")
]<exc:polynomial-content-product>

#exercise[
  Let $alpha$ be an algebraic integer, $alpha != 0$, and let
  $f(x) = op("Irr")(alpha, Q) in Z[x]$. Show that $1 slash alpha$ is an
  algebraic integer if and only if $f(0) = ±1$.
]<exc:integer-reciprocal-criterion>

#exercise[
  Let $alpha_1, dots, alpha_m$ be algebraic integers, and let $theta$ be a zero
  of the polynomial $x^m + alpha_1 x^(m-1) + dots + alpha_m$. Prove that $theta$
  is also an algebraic integer. (Show successively that
  $Z[alpha_1, dots, alpha_m]$, $Z[alpha_1, dots, alpha_m, theta]$, $Z[theta]$
  are all finitely generated $Z$-modules.)
]<exc:integrality-transitive-polynomial>

#exercise[
  Let $f(x) in Z[x]$ be monic, and let $alpha$ be an element algebraic over $Q$
  such that $f(alpha)$ is an algebraic integer. Prove that $alpha$ is also an
  algebraic integer.
]<exc:monic-preimage-integrality>

#exercise[
  Is a subring of a noetherian ring necessarily noetherian?
]<exc:noetherian-subring>

#exercise[
  Let $K_1 subset K_2$ be algebraic number fields, and set
  $R_i = op("alg. int."){K_i}$, $i = 1, 2$. Considering $R_1$ and $R_2$ as
  $Z$-modules, show that $R_1$ is a pure submodule of $R_2$ and hence that any
  $Z$-basis of $R_1$ can be completed to a $Z$-basis of $R_2$.
]<exc:integers-subfield-pure>
