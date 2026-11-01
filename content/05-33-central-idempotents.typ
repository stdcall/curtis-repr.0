#import "main-defs.typ": *
#import "statements.typ": *

== Central Idempotents <sec:central-idempotents>

#idx("Central idempotents", target: [@sec:central-idempotents])
Throughout this section, we take $K$ to be a splitting field of characteristic
zero for $G$. For example, $K$ may be the field of complex numbers. By
@th:group-algebra-number-splitting-field, it is also possible to choose for $K$
an algebraic number field. As in §@sec:algebraic-integers, we let
$op("alg. int."){K}$ denote the set of elements $alpha$ of $K$ which are
algebraic over the field of rational numbers $Q$ and for which
$op("Irr")(alpha,Q) in Z[x]$. Then $op("alg. int."){K}$ is a subring of $K$
whose intersection with $Q$ is the set of rational integers $Z$. Moreover,
$op("alg. int."){K}$ contains all elements of $K$ which are zeros of monic
polynomials in $Z[x]$.

Keeping the notation of the preceding section, let $Z_1,dots,Z_s$ be a full set
of non-isomorphic irreducible $K G$-modules. Let $zeta^((i))$ be the character
afforded by $Z_i$, and $bold(Z)_i$ a matrix representation afforded by $Z_i$.
Then
$ z_i=zeta^((i))(1)=(Z_i:K) $
is the degree of $bold(Z)_i$, $1 <= i <= s$. Because each $zeta^((i))(g)$,
$g in G$, is a sum of $[G:1]$-th roots of $1$, it follows that for all $g in G$,
$zeta^((i))(g) in op("alg. int."){K}$.

#source(246)The group algebra $K G$ can be expressed as a direct sum of $s$
simple components $A_1,dots,A_s$, and for each $i$, $Z_i$ may be taken to be a
minimal left ideal in $A_i$. Because $K$ is a splitting field, each
$A_i ≅ K_(z_i)$ [see @eq:split-group-algebra-components]. If we write
$ 1=c_1+dots+c_s, quad c_i in A_i, $
then the ${c_i}$ are a set of mutually orthogonal central idempotents (see
Exercise~@exc:central-idempotents-two-sided-decompositions), and each central
idempotent of $K G$ is a sum of a subset of the ${c_i}$. We have $A_i=K G c_i$,
$1 <= i <= s$.

We shall devote this section to the problem of determining the central
idempotents ${c_i}$ once the characters ${zeta^((j))}$ are known. As by-products
of our investigation, we shall show that each $z_i$ divides $[G:1]$, a result
which is itself of considerable importance (see
Exercise~@exc:odd-order-real-absolutely-irreducible, for example). Finally we
shall show how, in theory at least, the values of the characters on the
conjugate classes of $G$ may be obtained from the multiplication formulas for
these classes.

For $1 <= i <= s$, let $g_i$ denote an element of the class $frak(C)_i$, and
suppose there are $h_i$ elements in $frak(C)_i$. We had defined in
@eq:group-algebra-conjugacy-class-sum
$ C_i=sum_(x in frak(C)_i) x $
and had shown in Theorem~@th:group-algebra-center-class-sums that
${C_1,dots,C_s}$ is a $K$-basis for the center of $K G$. Obviously $C_i C_j$
also lies in the center of $K G$, and so it may be expressed as a $K$-linear
combination of the ${C_k}$, say
$ C_i C_j=sum_(k=1)^s c_(i j k) C_k, quad c_(i j k) in K. $
<eq:conjugacy-class-sum-structure-constants>
Both $C_i$ and $C_j$ are sums of elements of $G$, so that the product $C_i C_j$
is also a sum of elements of $G$, each element occurring a non-negative integral
number of times. Therefore each $c_(i j k)$ is a non-negative integer.

We may interpret the ${c_(i j k)}$ as “structure constants” connecting the
conjugate classes of $G$. If we let $frak(C)_i frak(C)_j$ denote the collection
of products
$ {x y: x in frak(C)_i, y in frak(C)_j}, $
_counted according to multiplicities_, then each element of $frak(C)_k$ occurs
$c_(i j k)$ times in $frak(C)_i frak(C)_j$. In other words, if we fix an element
$z in frak(C)_k$, then $c_(i j k)$ is the number of solutions $(x,y)$ of
$ x y=z, quad x in frak(C)_i, y in frak(C)_j. $

#source(247)As before we define for $1 <= i,j <= s$,
$ zeta_i^((j))=zeta^((j))(g_i), quad g_i in frak(C)_i. $
We have at once
$ zeta^((j))(C_i)=sum_(x in frak(C)_i) zeta^((j))(x)=h_i zeta_i^((j)). $
<eq:character-of-conjugacy-class-sum>
On the other hand, $C_i in "center of" K G$, and so if $Z_j$ affords the matrix
representation $bold(Z)_j$, then $bold(Z)_j lr((C_i))$ commutes with
${bold(Z)_j lr((x)): x in K G}$. Using
Theorem~@th:absolute-irreducibility-endomorphisms, we deduce that
$bold(Z)_j lr((C_i))$ is a scalar matrix, say
$
  bold(Z)_j lr((C_i))=omega_i^((j)) I^((z_j)), quad
  omega_i^((j)) in K, 1 <= i,j <= s.
$<eq:central-character-scalar-action>
Taking traces gives
$ h_i zeta_i^((j))=z_j omega_i^((j)), $<eq:central-character-trace-identity>
so that
$ omega_i^((j))=frac(h_i zeta_i^((j)), z_j), quad 1 <= i,j <= s. $
<eq:central-character-value>
Now apply $bold(Z)_r$ to both sides of
@eq:conjugacy-class-sum-structure-constants, getting
$
  bold(Z)_r lr((C_i)) bold(Z)_r lr((C_j))
  =sum_(k=1)^s c_(i j k) bold(Z)_r lr((C_k)).
$
If we use @eq:central-character-scalar-action, this yields
$ omega_i^((r)) omega_j^((r))=sum_k c_(i j k) omega_k^((r)). $
<eq:central-character-multiplication>
Let us rewrite @eq:central-character-multiplication as
$ sum_k (c_(i j k)-delta_(i k) omega_j^((r))) omega_k^((r))=0, $
a system of $s$ homogeneous equations in the variables
$omega_1^((r)),dots,omega_s^((r))$. Letting $frak(C)_1={1}$ as usual, we have
$ bold(Z)_r lr((C_1))=I, quad omega_1^((r))=1, $
so that the above system has a non-trivial solution. Therefore
$ abs(c_(i j k)-delta_(i k) omega_j^((r)))_(1 <= i <= s,1 <= k <= s)=0, $
showing that for each $r$ ($1 <= r <= s$), $omega_j^((r))$ is a characteristic
root of the matrix
$ V_j=[c_(i j k)]_(1 <= i <= s,1 <= k <= s). $

#source(248)Since each $c_(i j k) in Z$, this implies by
Theorem~@th:monic-polynomial-integrality that $omega_j^((r))$ is an algebraic
integer for all $j$ and all $r$. Since
$overline(zeta_j^((r))) in op("alg. int."){K}$, we have
$
  sum_(j=1)^s omega_j^((r)) overline(zeta_j^((r))) in op("alg. int."){K},
  quad 1 <= r <= s.
$
We may rewrite the above sum [by @eq:central-character-value] as
$ sum_j frac(h_j zeta_j^((r)) overline(zeta_j^((r))), z_r), $
which is just $[G:1] slash z_r$ as a consequence of
@eq:complex-class-row-orthogonality. Thus
$[G:1] slash z_r in op("alg. int."){K} ∩ Q=Z$, and we have established

#theorem[
  The degrees of the irreducible representations of a finite group $G$ in a
  splitting field of characteristic zero are divisors of $[G:1]$.
  #idx(
    "Degrees of the irreducible representations of a finite group $G$",
    target: [@th:irreducible-degree-divides-group-order],
  )
]<th:irreducible-degree-divides-group-order>

_Remark._ In §@sec:schurs-theory-of-projective-representations, we shall prove a
sharper result due to Ito [@bib:Ito1951b], namely that the degrees $z_i$ divide
the index in $G$ of every abelian normal subgroup of $G$. See
Exercise~@exc:irreducible-degree-modulo-center for a special case of Ito's
theorem.

Now we come to the connection between the central idempotents in $K G$ and the
irreducible characters of $G$.

#theorem[
  Let $K$ be a splitting field of characteristic zero for $G$, and let $Z_j$ be
  a minimal left ideal in the simple component $A_j$ of $K G$. Then
  $A_j=(K G)c_j$ for a uniquely determined central idempotent $c_j$ in $K G$,
  and we have
  $ c_j=frac(z_j, [G:1]) sum_(i=1)^s overline(zeta_i^((j))) C_i $
  <eq:central-idempotent-character-formula>
  where $zeta^((j))$ is the character afforded by $Z_j$, $z_j=(Z_j:K)$, and
  $C_i$ is the sum of the elements in the $i$th conjugate class of $G$.
]<th:central-idempotent-character-formula>
#proof[
  Let $K G=A_1 ⊕ dots ⊕ A_s$ be the decomposition of $K G$ into simple
  components, and
  $ 1=c_1+dots+c_s $
  the corresponding decomposition of $1$ as a sum of central idempotents. Then
  $c_j$ annihilates $A_k$ for $k != j$, and is the identity element for $A_j$,
  which proves that
  $ bold(Z)_k lr((c_i))=delta_(i k) I^((z_k)). $
  <eq:central-idempotent-simple-component-action>
  #source(249)On the other hand, $c_1,dots,c_s$ are linearly independent
  elements in the center of $K G$, hence form a $K$-basis of this center, and so
  each $C_i$ is a $K$-linear combination of the ${c_j}$. Since
  $ bold(Z)_k lr((C_i))=frac(h_i zeta_i^((k)), z_k) I^((z_k)) $
  by @eq:central-character-scalar-action and @eq:central-character-value, it
  follows immediately from this and
  @eq:central-idempotent-simple-component-action that
  $ C_i=sum_(k=1)^s frac(h_i zeta_i^((k)), z_k) c_k, quad 1 <= i <= s. $
  <eq:class-sum-central-idempotent-expansion>
  Therefore
  $
    frac(z_j, [G:1]) sum_i overline(zeta_i^((j))) C_i
    &=frac(z_j, [G:1]) sum_(i,k)
    frac(h_i overline(zeta_i^((j))) zeta_i^((k)), z_k) c_k \
    &=z_j sum_k frac(delta_(j k) c_k, z_k)=c_j,
  $
  using @eq:complex-class-row-orthogonality. This proves the theorem.
]

To conclude this section, we shall show briefly how we may determine the
character table of a group from a knowledge of the constants ${c_(i j k)}$
defined in @eq:conjugacy-class-sum-structure-constants. Suppose the classes
${frak(C)_i}$ are given, and suppose the $h_i$ are known. Setting
#idx("Character table of a group, as determined by constants")
$
  omega_i^((j))=frac(h_i zeta_i^((j)), z_j), quad 1 <= i,j <= s, \
  V_j=[c_(i j k)]_(1 <= i,k <= s),
$
we have shown that ${omega_j^((1)),dots,omega_j^((s))}$ are characteristic roots
of $V_j$, and that a characteristic vector belonging to the root $omega_j^((r))$
is the column vector
$ mat(delim: "[", omega_1^((r)); dots.v; omega_s^((r))). $
Thus, if some $V_j$ has $s$ distinct characteristic roots, we may obtain (up to
a constant factor) each of the above column vectors. But
$omega_1^((r))=h_1 zeta_1^((r)) slash z_r=1$ for each $r$, where
$frak(C)_1={1}$, and thus the above vectors are completely determined. From
@eq:complex-class-row-orthogonality, we have
$ z_j^2 sum_(i=1)^s frac(omega_i^((j)) overline(omega_i^((j))), h_i)=[G:1], $
which enables us to determine the degrees $z_1,dots,z_s$. We may then #source(
  250,
)find the values ${zeta_i^((j))}$ explicitly.

The assumption that some $V_j$ has distinct characteristic roots may be avoided
by introducing a set of $s$ indeterminates $lambda_1,dots,lambda_s$ and
considering the characteristic roots of the matrix
$ lambda_1 V_1+dots+lambda_s V_s. $
For details, we refer the reader to Burnside [@bib:Burnside1911], sections
223–224, pp.295–297, where the process is illustrated for the dihedral group of
order $10$, and to Burnside [@bib:Burnside1911], Example 3, p.318, where this
method is used to determine the character table of $A_5$.
#idx("Character tables", "of $A_5$")

#heading(level: 3, numbering: none, outlined: false)[Exercise]

#exercise[
  (Schur.) Prove that the degrees of the irreducible $K G$-modules, where $K$ is
  a splitting field of characteristic zero, are factors of the index $[G:C(G)]$
  where $C(G)$ is the center of the group $G$.
  #hint[@exc:irreducible-degree-modulo-center][
    We may assume that $K$ is an algebraic number field. Let $T:G -> GL(M)$ be
    an irreducible $K$-representation of $G$. In
    Chapter~@ch:integral-representations (see
    @cor:integral-representation-finite-extension) it is proved that for a
    suitable algebraic extension $L$ of $K$, there exists a basis for $M^L$ over
    $L$ such that the matrices of $T^L lr((g))$, computed with respect to this
    basis, have all their entries in $R=op("alg. int."){L}$. For simplicity, set
    $T=T^L$, and let $bold(T)(g)=(a_(i j) lr((g)))$, $g in G$,
    $a_(i j) lr((g)) in R$, be a matrix representation afforded by $T$. Because
    $T$ is absolutely irreducible, $x in C(G)$ implies
    $ bold(T)(x)=mat(delim: "[", a_(1 1) lr((x)), bold(0); bold(0), bold(A)) $
    where $bold(A)$ is a $(d-1) times (d-1)$ matrix and where $d=deg T$. Show
    that for all $g in G$,
    $ bold(T)(g x)=mat(delim: "[", a_(1 1) lr((g)) a_(1 1) lr((x)), *; *, *) $
    and that
    $
      bold(T)(x^(-1) g^(-1))=mat(
        delim: "[",
        a_(1 1) lr((x^(-1))) a_(1 1) lr((g^(-1))), *; *, *
      ).
    $
    Therefore
    $
      a_(1 1) lr((g_1)) a_(1 1) lr((g_1^(-1)))
      =a_(1 1) lr((g_2)) a_(1 1) lr((g_2^(-1)))
    $
    whenever $g_1 g_2^(-1) in C(G)$. By the orthogonality relations for the
    ${a_(i j) lr((g))}$ (Exercise~@exc:coordinate-function-expansion), we have
    $ sum_g a_(1 1) lr((g)) a_(1 1) lr((g^(-1)))=frac([G:1], d), quad d=deg T. $
    Then show that
    #source(251)
    $ [C(G):1] sum' a_(1 1) lr((g)) a_(1 1) lr((g^(-1)))=frac([G:1], d) $
    where $g$ ranges over a full set of coset representatives of $G$ modulo
    $C(G)$, and hence
    $
      sum' a_(1 1) lr((g)) a_(1 1) lr((g^(-1)))
      =frac([G:C(G)], d) in R ∩ Q=Z.
    $
    Therefore $d divides [G:C(G)]$.
  ]<hint:irreducible-degree-modulo-center>
]<exc:irreducible-degree-modulo-center>
