#import "main-defs.typ": *
#import "statements.typ": *

== Representations of Groups and Algebras
<sec:representations-of-groups-and-algebras>

#idx(
  "Algebras",
  "representations of",
  target: [@sec:representations-of-groups-and-algebras],
)

The notations introduced at the beginning of §
@sec:definitions-and-examples-of-representations will also be used in this
section. The basic method for the analysis of a representation $T: G -> GL(M)$
is the study of those $K$-subspaces $N$ of $M$ such that

$ T(x)n in N quad "for all" x in G "and" n in N. $

Such a subspace will be called a _$G$-subspace_ of $M$. If we define

$ T_1 lr((x)) = T(x) bar.v N, quad x in G, $<eq:subspace-representation>

where $T(x) bar.v N$ denotes the restriction of $T(x)$ to $N$, then $T_1$ is a
representation of $G$ with representation space $N$.

By way of illustration, consider the representation space $M$ for the symmetric
group $S_n$, where

$ M = K m_1 ⊕ dots.c ⊕ K m_n $

and where for each $sigma in S_n$ we define a linear transformation $P(sigma)$
by

$ P(sigma)m_i = m_(sigma(i)), quad 1 <= i <= n. $

(See § @sec:definitions-and-examples-of-representations, Example
@exm:permutation-representations). Then

$ N = K(m_1 + dots.c + m_n) $

is an $S_n$-subspace of $M$, since

$ P(sigma)(m_1 + dots.c + m_n) = m_1 + dots.c + m_n $

#source(51)
for each $sigma in S_n$.

In terms of $G$-subspaces, we can now give some important definitions.

#definition[
  A representation $T$ of $G$ with non-zero representation space $M$ is
  _irreducible_#idx("Irreducible representation", target: [@def:reducibility])
  if the only $G$-subspaces of $M$ are ${0}$ and $M$; otherwise $T$ is called
  _reducible_.#idx(
    "Reducible representation",
    target: [@def:reducibility],
  ) The representation $T$ is _completely reducible_#idx(
    "Completely reducible representation",
    target: [@def:reducibility],
  ) if for every $G$-subspace $N$ of $M$ there exists another $G$-subspace $N'$
  such that $M = N ⊕ N'$ (vector space direct sum). A $G$-subspace $N$ of $M$ is
  said to be _irreducible_ or _completely reducible_ according as the
  representation $T_1$ defined in @eq:subspace-representation is irreducible or
  completely reducible, respectively.
]<def:reducibility>

It should be remarked that a reducible representation need not be completely
reducible. (See Exercise @exc:modular-not-completely-reducible.)

Let us see what these definitions mean in terms of matrix representations. Let
$T: G -> GL(M)$ be a representation of $G$, and let $N$ be a $G$-subspace of $M$
such that $N != {0}$ or $M$. Then we may choose bases so that

$
  M = K m_1 ⊕ dots.c ⊕ K m_r, quad
  N = K m_1 ⊕ dots.c ⊕ K m_s, quad s < r.
$

Relative to these bases, $M$ affords the matrix representation $bold(T)$, say,
and $N$ the matrix representation $bold(T)_1$; we have, for each $x in G$,

$
  bold(T)(x) = mat(
    delim: "[",
    bold(T)_1 lr((x)), bold(V)(x);
    0, bold(T)_2 lr((x));
  ).
$<eq:reducible-block-matrix>

In order to obtain some insight into the significance of $bold(T)_2 lr((x))$,
$x in G$, let us observe that there is a representation
$T_2: G -> GL(M slash N)$ defined by

$ T_2 lr((x))(m + N) = T(x)m + N, quad x in G, $<eq:quotient-representation>

where $m + N$ ranges over all cosets in the factor space $M slash N$. The
mapping $T_2 lr((x))$ is a well-defined $K$-homomorphism of $M slash N$ into
itself because $N$ is a $G$-subspace of $M$. The cosets

$ {m_(s+1) + N, dots.c, m_r + N} $

form a basis for $M slash N$, and clearly $T_2$ affords the matrix
representation $bold(T)_2$ relative to this basis.

We shall postpone until much later (§
@sec:introduction-integral-representations) our discussion of the significance
of the matrices $bold(V)(x)$, $x in G$, and shall merely remark that these are
certain rectangular matrices.

If $bold(U)$ is any other matrix representation of $G$ afforded by $T$,
#source(52)
there exists a fixed matrix $bold(S) in GL(r, K)$ such that
$bold(S) bold(U)(x) bold(S)^(-1)$ has the form @eq:reducible-block-matrix for
all $x in G$.

Now suppose that $M$ is completely reducible. Then we may write

$
  M = N ⊕ N', quad N = K m_1 ⊕ dots.c ⊕ K m_s, quad
  N' = K m_(s+1) ⊕ dots.c ⊕ K m_r,
$

and relative to the basis ${m_1, dots.c, m_r}$, $T$ affords the matrix
representation

$
  bold(U)(x) = mat(
    delim: "[",
    bold(T)_1 lr((x)), 0; 0, bold(T)'_2 lr((x))
  ),
  quad x in G.
$<eq:completely-reducible-block-matrix>

It is easily verified from @eq:quotient-representation that the matrix
representations $bold(T)_2$ and $bold(T)'_2$ are equivalent. Thus, the complete
reducibility of $T$ implies that each matrix representation
@eq:reducible-block-matrix is equivalent to one of the form
@eq:completely-reducible-block-matrix.

With these calculations in mind, it is clear how to define the concepts of
irreducible or completely reducible matrix representations. A matrix
representation $bold(U): G -> GL(r, K)$ is _reducible_ #idx(
  "Reducible matrix representation",
) if $bold(U)$ is equivalent to a representation $bold(T)$ given by
@eq:reducible-block-matrix; if no such reduction exists, then $bold(U)$ is an
_irreducible matrix representation_.#idx("Irreducible matrix representation")
The representation $bold(U): G -> GL(r, K)$ is called a _completely reducible
matrix representation_#idx("Completely reducible matrix representation") if,
whenever $bold(U)$ is equivalent to a matrix representation of the form
@eq:reducible-block-matrix, $bold(U)$ is also equivalent to a representation
@eq:completely-reducible-block-matrix.

We shall now prove two basic theorems which indicate clearly the direction in
which the whole theory is to go, even though we shall not be able to exploit all
their consequences until the end of Chapter
@ch:semi-simple-rings-and-group-algebras.

#lemma[
  A $G$-subspace of a completely reducible $G$-space $M$ is completely
  reducible.
]<lem:completely-reducible-subspace>

#proof[
  Let $N$ be a $G$-subspace of $M$, and let $N_1$ be a $G$-subspace of $N$. Then
  $N_1$ is also a $G$-subspace of $M$ and there exists a $G$-subspace $L$ of $M$
  such that $M = N_1 ⊕ L$. Then $L_1 = L inter N$ is a $G$-subspace of $N$, and
  we have $N = N_1 ⊕ L_1$, proving the lemma.
]

#theorem[
  Let $T: G -> GL(M)$ be a completely reducible representation of $G$. Then $M$
  is a direct sum of irreducible $G$-subspaces.
]<th:irreducible-direct-sum>

#proof[
  Select a $G$-subspace $N != {0}$ of minimal dimension among all non-zero
  $G$-subspaces. Then $N$ is irreducible, and we can find
  #source(53)
  a $G$-subspace $L$ of $M$ such that $M = N ⊕ L$. If $L = {0}$, then $M$ itself
  is irreducible, and there is nothing to prove. If $L != {0}$, then, by Lemma
  @lem:completely-reducible-subspace, $L$ is completely reducible. Moreover
  $(M: K) > (L: K)$, so that we may conclude by an induction argument that $L$
  is a direct sum of irreducible $G$-subspaces. But a $G$-subspace of $L$ is
  also a $G$-subspace of $M$. Therefore $M$ is a direct sum of irreducible
  $G$-subspaces, and the theorem is proved.
]

#theorem(title: [Maschke [@bib:Maschke1898]])[
  #idx("Maschke's theorem", target: [@th:maschke])
  Let $T: G -> GL(M)$ be a representation of a finite group $G$ by linear
  transformations on a vector space $M$ over a field $K$, and assume that

  $ p = char(K) divides.not [G: 1]. $

  Then $T$ is completely reducible.
]<th:maschke>

#proof[
  Let $N != {0}$ be a $G$-subspace of $M$. We have to produce a $G$-subspace $L$
  of $M$ such that $M = N ⊕ L$. Because $M$ is a vector space, we can at least
  find a $K$-subspace $R$ such that

  $ M = N ⊕ R. $

  With such a decomposition is associated a $K$-linear map $E: M -> N$ defined
  as follows: For $m in M$, write

  $ m = n + r, quad n in N, r in R. $

  Then set

  $ E m = n $

  so that $E$ assigns to each $m in M$ its uniquely determined component in $N$.
  The linear transformation $E$ is called a _projection_#idx("Projection") of
  $M$ onto $N$ and is characterized by the properties that

  #enum(numbering: "(i)", [$E m = m$, $m in N$,], [$E M subset N$.])

  In fact, any $F in Hom_K lr((M, N))$ satisfying (i) and (ii) gives rise to a
  decomposition of $M$ into $K$-subspaces:

  $ M = F M ⊕ (1 - F)M $

  where $(1 - F)M = {m - F m: m in M}$. We claim now that if

  $ T(x) F = F T(x), quad x in G, $<eq:commuting-projection>

  the subspaces $F M$ and $(1 - F)M$ are $G$-subspaces of $M$. For, if $F m$ is
  an element of $F M$ and $x$ is in $G$, then

  $ T(x) F m = F T(x)m in F M, $

  #source(54)
  which shows that $F M$ is a $G$-subspace of $M$. A similar proof holds for
  $(1 - F)M$. Since $F M = N$, our theorem will be proved if we can construct
  from our given projection $E$ a new projection $F$ of $M$ onto $N$ satisfying
  @eq:commuting-projection. This is done by an “averaging” device;#idx(
    "Averaging over a finite group",
  ) namely, we define $F in Hom_K lr((M, M))$ by

  $ F = [G: 1]^(-1) sum_(x in G) T(x) E T(x)^(-1), $

  which is meaningful since $[G: 1] != 0$ in $K$. Then for all $y in G$ we have

  $
    T(y) F T(y)^(-1) & = [G: 1]^(-1) sum_(x in G) T(y) T(x) E
                       T(x)^(-1) T(y)^(-1) \
                     & = [G: 1]^(-1) sum_(x in G) T(y x) E
                       T(y x)^(-1) = F,
  $

  and hence @eq:commuting-projection holds.

  Next we note that, for $m in M$ and $x in G$, we have

  $ T(x) E T(x)^(-1)m in T(x) E M = T(x)N subset N $

  since $N$ is a $G$-subspace of $M$. Therefore

  $ F m = [G: 1]^(-1) sum_(x in G) T(x) E T(x)^(-1)m in N $

  for all $m in M$, which shows that $F in Hom_K lr((M, N))$. For each $n in N$,
  we have furthermore

  $ E T(x)^(-1)n = T(x)^(-1)n, quad x in G, $

  since $E bar.v N = 1$; therefore

  $
    F n = [G: 1]^(-1) sum T(x) E T(x)^(-1)n
    = [G: 1]^(-1)[G: 1]n = n.
  $

  Thus $F$ is a projection of $M$ onto $N$ for which @eq:commuting-projection
  holds, and the theorem is proved.
]

Theorems @th:irreducible-direct-sum and @th:maschke have the following
consequence in terms of matrix representations:

#corollary[
  Let $bold(T): G -> GL(n, K)$ be a matrix representation of $G$ by matrices
  with coefficients in a field $K$ whose characteristic $p divides.not [G: 1]$.
  Then there exists a fixed matrix $bold(S)$ in $GL(n, K)$ such that, for all
  $x in G$,

  $
    bold(S) bold(T)(x) bold(S)^(-1) = mat(
      bold(T)_1 lr((x)), , , 0;
      , bold(T)_2 lr((x)), , ;
      , , dots.down, ;
      0, , , bold(T)_h lr((x));
    )
  $

  where the ${bold(T)_i}$ are irreducible matrix representations.
]<cor:maschke-block-diagonalization>

#source(55)
The regular representation $bold(R)$ of the cyclic group discussed in Example
@exm:cyclic-representations of §
@sec:definitions-and-examples-of-representations illustrates some of these
ideas. If we view the representations $bold(R)$ and $bold(T)$ as having
coefficients in an algebraically closed field of characteristic not dividing the
order of the group, then @eq:cyclic-regular-diagonalization shows the splitting
of the regular representation $bold(R)$ as a direct sum of irreducible matrix
representations. On the other hand, suppose $G$ is cyclic of prime order $p$,
and let $K$ be the field of rational numbers. Then $bold(R)$ contains an
irreducible $K$-representation of degree $p - 1$ (see Exercise
@exc:rational-cyclic-irreducible), and the formula
@eq:cyclic-regular-diagonalization shows that an irreducible $K$-representation
may split up into irreducible $K'$-representations of lower degree if we view
the representation as a $K'$-representation instead, where $K'$ is an extension
field of $K$.

Let $T: G -> GL(M)$ be a representation of $G$. It is often desirable to
consider, instead of the linear transformations ${T(x)}$ themselves, the
$K$-subspace of $Hom_K lr((M, M))$ spanned by all the ${T(x), x in G}$. This
space, called the _enveloping algebra_#idx(
  "Enveloping algebra",
  "definition of",
) of $T$, consists of all linear combinations

$ alpha_1 T(x_1) + dots.c + alpha_r T(x_r), quad x_i in G, alpha_i in K. $

Because $T(x y) = T(x) T(y)$, it follows that the enveloping algebra is a
_subring_ of $Hom_K lr((M, M))$ as well as a subspace. It is also clear that the
$G$-subspaces of $M$ are identical with those subspaces $N$ such that
$f(N) subset N$ for all $f$ belonging to the enveloping algebra of $T$. These
remarks indicate that it is desirable to embed an abstract group $G$ in some
sort of ring such that every element of the ring is a linear combination of the
elements of $G$ with coefficients in some field. Our next objective is to give
this construction.

#definition[
  An _algebra_#idx("Algebra over a field", target: [@def:algebra]) $A$ over a
  field $K$ is a ring $A$ with an identity element which is at the same time a
  vector space over $K$. Moreover the scalar multiplication in the vector space
  and the ring multiplication are required to satisfy the axiom

  $ alpha(a b) = (alpha a)b = a(alpha b), quad alpha in K, quad a, b in A. $

  A subring of $A$ which is also a $K$-subspace of $A$ is called a
  _subalgebra_#idx("Subalgebra", target: [@def:algebra]) of $A$.
]<def:algebra>

Now we come to the construction of the _group algebra_ #idx("Group algebra") of
an arbitrary finite group $G$ with identity element $e$. We consider all formal
sums

$ sum alpha_g dot g, quad alpha_g in K, $

#source(56)
two such expressions being regarded as equal if and only if they have the same
coefficients. (The reader who finds formal sums unpalatable should note that a
formal sum is simply a function on $G$ to $K$, and that the coefficient
$alpha_g$ gives the value of the function at the element $g$ in $G$.) We then
define operations on the formal sums by the rules

$ sum alpha_g g + sum beta_g g = sum (alpha_g + beta_g)g $

and

$
  (sum_(g in G) alpha_g g)(sum_(h in G) beta_h h)
  &= sum_(g,h in G) alpha_g beta_h g h \
  &= sum_(t in G) gamma_t t,
$

where

$ gamma_t = sum_(g in G) alpha_g beta_(g^(-1)t). $

In other words, we are defining addition of functions on $G$ by

$ (f_1 + f_2)(g) = f_1(g) + f_2(g) $

and multiplication by convolution: $f_1 f_2 = f_3$ where

$ f_3(t) = sum_(g in G) f_1(g) f_2(g^(-1)t). $

Finally, we define

$ alpha(sum alpha_g g) = sum alpha alpha_g g, quad alpha in K. $

With these definitions, it is easily checked that the set of all formal sums
forms an algebra $K G$, called the _group algebra_ of $G$ over $K$. The formal
sum $1 dot e$, $1 in K$, $e in G$, is the identity element of $K G$. The formal
sums $g^* = 1 dot g$, $g in G$, which have all but one coefficient equal to
zero, are linearly independent and form a basis of the algebra $K G$ over $K$.
The mapping $g -> g^*$ is an isomorphism of $G$ into $K G$, and we shall
identify $G$ with its image under this isomorphism. We can then view $G$ as
embedded in $K G$ so that the elements of $G$ form a $K$-basis for $K G$. The
elements of $K G$ are multiplied according to the distributive law and the
multiplication defined for elements of $G$.

The same construction can be carried out with an arbitrary ring $R$ with an
identity in place of $K$ and yields the _group ring_ #idx("Group ring") $R G$ of
$G$ over $R$.

#source(57)
We have observed in § @sec:linear-transformations that $Hom_K lr((M, M))$ is an
algebra over $K$. This leads to

#definition[
  Let $A$ be a finite-dimensional algebra over a field $K$ and $M$ a
  finite-dimensional vector space over $K$. A _representation_#idx(
    "Representations",
    "of an algebra",
    target: [@def:algebra-representation],
  ) of $A$ with representation space $M$ is an algebra homomorphism

  $ T: A -> Hom_K lr((M, M)), $

  that is, a mapping $T$ which satisfies

  $
    T(a + b) = T(a) + T(b), quad T(a b) = T(a) T(b), \
    T(alpha a) = alpha T(a), quad T(e) = 1, quad a, b in A, alpha in K,
  $

  where $e$ is the identity element of $A$. Two representations $T$ and $T'$,
  with representation spaces $M$ and $M'$, are _equivalent_ if there exists a
  vector space isomorphism

  $ S: M ≅ M' $

  such that

  $ T'(a) S = S T(a) quad "for all" a in A. $
]<def:algebra-representation>

Now let $T$ be a representation of $G$ with representation space $M$, where $M$
is a vector space over the field $K$. Then there is a unique way to extend $T$
to a representation $T^*$ of $K G$ with representation space $M$, namely

$ T^* lr((sum alpha_g g)) = sum alpha_g T(g). $<eq:group-algebra-extension>

Conversely, every representation of $K G$, upon restriction to $G$, yields a
representation of $G$. There is thus a one-to-one correspondence between
$K$-representations of the _group_ $G$ and representations of the _group
algebra_ $K G$. Moreover, let $T: G -> GL(M)$ be a representation of $G$, and
let $T^*: K G -> Hom_K lr((M, M))$ be the corresponding representation of $K G$.
Let us call a $K$-subspace $N$ of $M$ a _$K G$-subspace_ if

$ T^* lr((a))N subset N quad "for all" a in K G. $

It is then clear that a $K$-subspace $N$ is a $K G$-subspace if and only if $N$
is a $G$-subspace. Let us also remark that the set ${T^* lr((a)): a in K G}$
forms the enveloping algebra of the linear transformations ${T(g): g in G}$.
Finally, we caution the reader that for $a in K G$ the linear transformation
$T^* lr((a))$ need not be invertible.

#source(58)
A _matrix representation of degree $n$_ of a finite-dimensional algebra $A$ is
an algebra homomorphism of $A$ into $K_n$. The remarks concerning the relation
between representations by linear transformations and matrix representations of
groups can be carried over verbatim to representations of algebras.

The final step in this process of abstraction was taken by Noether
[@bib:Noether1929], who showed that the systematic use of modules over rings and
algebras leads to simplifications in the terminology and conceptual framework of
the theory of representations. As we have said before, the module-theoretic
approach has been adopted in this book, and we proceed now to lay the
foundations of this theory.

Let $G$ be a group with identity element $e$, and let $T: G -> GL(M)$ be a
representation of $G$. For each $m in M$ and $g in G$, we define a new element
$g m$ of $M$ according to the rule

$ g m = T(g)m. $

The “product” $g m$ has the following properties:

$
  cases(
    g(m + m') = g m + g m',
    (g g')m = g(g' m)\, quad e m = m,
  )
$<eq:group-module-laws>

for $g, g' in G$, $m, m' in M$. These are simply restatements of the formulas

$
  T(g)(m + m') = T(g)m + T(g)m', \
  T(g g')m = T(g) T(g')m, quad T(e)m = m.
$

Thus each representation yields a $G$-module in the sense of

#definition[
  Let $G$ be a group and $M$ an additive abelian group. The group $M$ is called
  a _left $G$-module_#idx("Left G-module", target: [@def:group-module]) if, for
  each $g in G$ and $m in M$, a product $g m in M$ is defined such that the
  relations @eq:group-module-laws hold.
]<def:group-module>

Similarly, let $T: A -> Hom_K lr((M, M))$ be a representation of an algebra $A$
over $K$. Then, for each $a in A$ and $m in M$, we define

$ a m = T(a)m $

and observe that, because of the properties of the representation $T$, we have
for all $a, a' in A$, $m, m' in M$, $alpha in K$,

$
  cases(
    a(m + m') = a m + a m'\, quad (a + a')m = a m + a' m,
    (a a')m = a(a' m)\, quad e m = m,
    (alpha a)m = alpha(a m) = a(alpha m),
  )
$<eq:algebra-module-laws>

where $e$ is the identity element in $A$.

#definition[
  #source(59)
  Let $A$ be an algebra over $K$, and let $M$ be a vector space over $K$. We say
  that $M$ is a _left $A$-module_#idx(
    "Left A-module",
    target: [@def:algebra-module],
  ) (or a _module over $A$_) if for each $a in A$ and $m in M$, a “product”
  $a m in M$ is defined which satisfies the rules @eq:algebra-module-laws.
]<def:algebra-module>

In this book all $K$-spaces which are modules over $K$-algebras are assumed to
be finite-dimensional vector spaces over $K$.

The observation which led to the definition of module works equally well in
reverse. For example, let $M$ be a $K$-space which is a left $A$-module for an
algebra $A$ over $K$. For each $a in A$, define a mapping $T(a): M -> M$ by
setting

$ T(a)m = a m, quad a in A, m in M. $

Then the formulas @eq:algebra-module-laws assert that

$ T(a)(m + m') = T(a)m + T(a)m', quad T(a)(alpha m) = alpha T(a)m, $

so that $T(a) in Hom_K lr((M, M))$ for each $a in A$. Moreover, we have

$
  T(a_1 + a_2) = T(a_1) + T(a_2), \
  T(a_1 a_2) = T(a_1) T(a_2), \
  T(alpha a) = alpha T(a), \
  T(e) = 1,
$

which shows that $T$ is indeed a representation of $A$.

Let ${m_1, dots.c, m_n}$ be a basis of $M$ over $K$. Then for each $a in A$ we
have

$ a m_i = sum_(j=1)^n alpha_(j i) lr((a))m_j, quad 1 <= i <= n. $

Let $bold(T)(a)$ be the matrix $(alpha_(i j) lr((a)))$; then our remarks show
that $bold(T)$ is a matrix representation of $A$, called a _matrix
representation afforded by the $A$-module_ $M$.
#idx("Matrix representation", "afforded by an A-module")

#definition[
  Let $M$ and $M'$ be left $A$-modules where $A$ is an algebra over the field
  $K$. The modules $M$ and $M'$ are said to be _$A$-isomorphic_ if there exists
  a vector space isomorphism $S$ of $M$ onto $M'$ such that for all $a in A$ and
  $m in M$ we have

  $ a(S m) = S(a m). $
]<def:algebra-module-isomorphism>

Our definitions have been set up in such a way that two modules are
$A$-isomorphic if and only if the representations afforded by them are
equivalent.

#source(60)
The most important example of a left $A$-module over an algebra $A$ is the
vector space $A$ itself, with the module product defined to be the ordinary ring
multiplication in $A$. This module will be denoted by $lmodule(A, A)$ and is
called the _left regular module_ #idx("Left regular module") of $A$.

#definition[
  Let $M$ be a left $A$-module over a $K$-algebra $A$ where $K$ is a field. A
  $K$-subspace $N$ of $M$ is called a _submodule_ if $a n in N$ for all $a in A$
  and $n in N$.
]<def:algebra-submodule>

For example, the submodules of the left regular module $lmodule(A, A)$ are the
_left ideals_ of $A$.

Finally, let $A = K G$ be the group algebra of a finite group $G$ over a field
$K$. From the results of this section, we see that there is a one-to-one
correspondence between the $K$-representations of $G$ and the left $K G$-modules
$M$. For such a module $M$, the corresponding representation $T: G -> GL(M)$ of
$G$ is given by

$ T(g)m = g m, quad g in G, m in M. $

The $K G$-submodules of $M$ are precisely the $G$-subspaces of $M$ introduced at
the beginning of this section. Two left $K G$-modules are isomorphic if and only
if the corresponding representations of $G$ are equivalent.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $A$ be an algebra, and let the _center_ of $A$ be defined as

  $ C = {c in A: c a = a c quad "for all" a in A}. $

  Prove that $C$ is a subalgebra of $A$.
]<exc:algebra-center>

#exercise[
  Let $K G$ be the group algebra of a finite group. Show that $sum_(x in G) x$
  belongs to the center of $K G$. More generally, show that, if $frak(C)$ is a
  fixed conjugate class in $G$, then $sum_(x in frak(C)) x$ belongs to the
  center of $K G$.
]<exc:group-algebra-class-sums>

#exercise[
  Let $K$ be a field of characteristic $p > 0$ and let $G$ be the cyclic group
  $[x]$ of order $p$. Show that the matrix representation given in
  @eq:modular-cyclic-jordan-representation,

  $ x -> mat(1, 1; 0, 1) $

  is reducible but not completely reducible. (Thus Theorem @th:maschke is not
  true in general if $p divides [G: 1]$.)
]<exc:modular-not-completely-reducible>

#exercise[
  Is the regular representation of a finite group $G$ ever irreducible?
]<exc:regular-irreducibility>

#exercise[
  Let $K G$ be the group algebra of a finite group $G$ over a field $K$. Show
  that the matrix representation of $G$ afforded by the left $K G$-module
  $lmodule(K G, K G)$ is equivalent to the regular representation of $G$.
]<exc:regular-module-representation>

The next two problems give another approach to Maschke's theorem for
#source(61)
representations over the fields of real or complex numbers. We begin with some
definitions. A complex-valued function $f$, defined on pairs of vectors $(m, n)$
belonging to a vector space $M$ over the field of complex numbers, is called a
_positive definite hermitian form_ #idx("Positive definite hermitian form") if
for all vectors $m, n, q$,

$
  cases(
    f(m + n, q) = f(m, q) + f(n, q)\, quad
    f(m, n + q) = f(m, n) + f(m, q),
    f(alpha m, n) = alpha f(m, n)\, quad f(m, n) = overline(f(n, m)),
    f(m, m) > 0 quad "for" m != 0.
  )
$<eq:positive-hermitian-form>

In this discussion $overline(alpha)$ denotes the complex conjugate of $alpha$.
The assumption $f(m, n) = overline(f(n, m))$ implies that $f(m, m)$ is always a
real number, so that the last condition makes sense. The standard example of
such a form is given by

$ f(m, n) = sum alpha_i overline(beta)_i $

where ${alpha_i}$ and ${beta_i}$ are the coefficients of $m$ and $n$ with
respect to some fixed basis of $M$. For any form $f$ satisfying
@eq:positive-hermitian-form, the set of all $K$-automorphisms $U$ such that
$f(U m, U n) = f(m, n)$, $m, n in M$, is a subgroup of $GL(M)$ called the
_unitary group_#idx("Unitary group") of $M$ with respect to $f$, and its
elements are called _unitary transformations_.
#idx("Unitary transformation")

#exercise[
  Let $T: G -> GL(M)$ be an arbitrary representation of $G$ by linear
  transformations of a complex vector space $M$. Prove that there exists a
  positive definite hermitian form $f$ such that each linear transformation
  $T(g)$ is a unitary transformation with respect to $f$.
  #hint[@exc:invariant-hermitian-form][Start with any positive definite
    hermitian form $phi$ on $M$, and define

    $ f(m, n) = sum phi(T(x)m, T(x)n). $
  ] <hint:invariant-hermitian-form>
]<exc:invariant-hermitian-form>

#exercise[
  Let $T: G -> GL(M)$ be a representation of a finite group $G$, by linear
  transformations of a complex vector space $M$ such that each of the
  transformations ${T(g), g in G}$ is a unitary transformation with respect to a
  positive definite hermitian form $f$. Prove that $T$ is completely reducible
  by showing that if $N$ is a $G$-subspace of $M$, so is
  $N^perp = {m in M: f(N, m) = 0}$, and that $M = N ⊕ N^perp$.
]<exc:unitary-complete-reducibility>

#exercise[
  Let $T: G -> GL(M)$ be a representation of a possibly infinite group $G$,
  where $M$ is a vector space over a field $K$ of characteristic $p$. Suppose
  that $G$ contains a subgroup $H$ of finite index such that
  $p divides.not [G: H]$ and for which $T bar.v H$ (the restriction of $T$ to
  $H$) is completely reducible. Prove that $T$ is itself completely reducible.
  [The proof is almost the same as that of Maschke's theorem.]
]<exc:finite-index-maschke>

#exercise[
  Let $G = [x]$ be a cyclic group of prime order $p$, and let $K$ be the field
  of rational numbers. Let $M$ be a $p$-dimensional vector space over $K$ with
  basis ${m_0, m_1, dots.c, m_(p-1)}$. Define $R(x)$ by $m_i -> m_(i+1)$,
  $0 <= i < p - 1$, $m_(p-1) -> m_0$. Then $R$ is the regular representation of
  $G$. Let $u_0 = sum_0^(p-1) m_i$, and let $u_i = m_i - m_(i-1)$,
  $1 <= i <= p - 1$. Prove that $N_1 = K u_0$ and $N_2 = sum_1^(p-1) K u_i$ are
  irreducible $G$-subspaces of $M$, and that $M = N_1 ⊕ N_2$. (The proof uses
  the fact that the polynomial $lambda^(p-1) + dots.c + lambda + 1$ is
  irreducible in $K[lambda]$.)
]<exc:rational-cyclic-irreducible>
