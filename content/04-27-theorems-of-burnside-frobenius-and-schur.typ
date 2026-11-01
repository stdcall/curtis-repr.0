#import "main-defs.typ": *
#import "statements.typ": *

== Theorems of Burnside, Frobenius, and Schur
<sec:theorems-of-burnside-frobenius-and-schur>

#idx(
  "Frobenius theorem",
  target: [@sec:theorems-of-burnside-frobenius-and-schur],
)
In this section, we shall apply the theory of semi-simple rings to obtain some
results concerning group representations. For the first few paragraphs, however,
we find it more convenient to adopt a slightly more general viewpoint.

Throughout this section, let $K$ be a field and $A$ an algebra over $K$ with
unity element $1_A$, but we do not assume $(A: K)$ finite. Let $M$ be a left
$A$-module, which we make into a vector space over $K$ by defining
$ alpha dot m = (alpha 1_A)m, quad alpha in K, m in M, $
<eq:algebra-module-scalar-action>
and assume that $(M: K)$ is finite. For each $a in A$, we let
$ a_L: m mapsto a m, quad m in M. $
Then
$ a_L in Hom_K lr((M, M)), $
#source(192)and the map $a mapsto a_L$ maps the algebra $A$ homomorphically onto
$ A_L = {a_L: a in A}. $
Note that $A_L$ is a subalgebra of $Hom_K lr((M, M))$ since $A_L$ contains in
its center all the scalar multiplications of $M$ by elements of $K$. We observe
at once that $M$ can also be viewed as a left $A_L$-module, and that the
subspaces of $M$ which are $A$-submodules are precisely the same as the
subspaces which are $A_L$-submodules. The advantages of working with $A_L$
instead of $A$ are twofold:
#enum(
  numbering: "(i)",
  [$A_L$ is a finite-dimensional algebra over $K$, and indeed
    $ (A_L: K) ≤ (M: K)^2. $],
  [$M$ is a _faithful_ $A_L$-module; that is, a non-zero element in $A_L$ cannot
    annihilate every element of $M$. (This is true because the elements of $A_L$
    are linear transformations on $M$ and only the zero linear transformation
    annihilates all of $M$.)],
)

Let us remark that $A ≅ A_L$ if and only if $M$ is a faithful $A$-module.

Now consider
$ D = Hom_A lr((M, M)). $
Each $f in D$ is a homomorphism $f: M arrow M$ such that
$ f(a m) = a f(m), quad a in A, m in M. $
In particular, letting $a = alpha 1_A$, $alpha in K$, and using
@eq:algebra-module-scalar-action, we get
$ f(alpha m) = alpha f(m), quad m in M. $
This shows that $f in Hom_K lr((M, M))$, and so
$ D = Hom_A lr((M, M)) subset Hom_K lr((M, M)). $
Furthermore, $D$ contains all scalar multiplications of $M$ by elements of $K$;
hence $D$ is also a subalgebra of $Hom_K lr((M, M))$, and
$ (D: K) ≤ (M: K)^2. $
We note finally that
$ Hom_A lr((M, M)) = Hom_(A_L) lr((M, M)). $

#definition[
  Let $D$ be a skewfield and $K$ a field. We call $D$ a _division algebra_ over
  $K$ if $K$ is a subfield of the center of $D$, that is,
  $ alpha d = d alpha quad "for all" alpha in K, d in D. $
  #idx("Division algebra")
]<def:division-algebra>

Consequently, an algebra over $K$ is a division algebra if and #source(193)only
if each non-zero element of the algebra has a two-sided inverse with respect to
multiplication. Note that we do not require $(D: K)$ to be finite.

Suppose now that $M$ is an irreducible $A$-module and hence also an irreducible
$A_L$-module. Since $M$ is a faithful $A_L$-module, it follows from
Exercise~@exc:faithful-irreducible-module-simple-ring that $A_L$ must be a
simple ring and $M$ is isomorphic (as an $A_L$-module) to a minimal left ideal
$A_L e$ of $A_L$, where $e$ is an idempotent in $A_L$. In the proof of
Theorem~@th:wedderburn-simple-ring we showed that
$ D = Hom_(A_L) lr((M, M)) ≅ e A_L e $
and that $e A_L e$ is a skewfield. (See also Schur's lemma,
Exercise~@exc:schur-module-endomorphisms.) Hence $D$ is a finite-dimensional
division algebra over $K$, and we have proved in
Theorem~@th:wedderburn-simple-ring that
$ A_L = Hom_D lr((M, M)). $

The following results are basic for the theory of group representations:

#idx(
  "Finite-dimensional algebra",
  "over an algebraically closed field",
  target: [@th:schur-algebra-endomorphisms],
)
#statement("Schur's Lemma", "th", italic: true)[
  Let $A$ be a finite-dimensional algebra over an algebraically closed field
  $K$, and let $M$ and $N$ be irreducible left $A$-modules. Then
  $Hom_A lr((M, N)) = (0)$ if $M$ and $N$ are not isomorphic, whereas
  $Hom_A lr((M, M)) = K dot 1_M$ (where $1_M$ is the identity map on $M$). In
  terms of matrix representations, let $bold(T)$ and $bold(U)$ be irreducible
  matrix representations of $A$, and let $bold(S)$ be a matrix such that
  $ bold(T)(a) bold(S) = bold(S) bold(U)(a), quad a in A. $
  Then $bold(S) = 0$ if $bold(T)$ and $bold(U)$ are inequivalent, and
  $bold(S) = xi dot bold(I)$ for some $xi in K$ if $bold(T) = bold(U)$.
  #idx(target: [@th:schur-algebra-endomorphisms], "Schur's lemma")
]<th:schur-algebra-endomorphisms>

#proof[
  First let $f in Hom_A lr((M, N))$ where $M$ and $N$ are inequivalent. If
  $f ≠ 0$, then because $M$ and $N$ are irreducible, it follows that $f$ is an
  $A$-isomorphism of $M$ onto $N$, contrary to our assumption.

  Now let $D = Hom_A lr((M, M))$, and let $d in D$. The elements
  $1, d, d^2, dots$ cannot all be linearly independent over $K$; hence there
  exists a non-zero monic polynomial $f(x) in K[x]$ such that $f(d) = 0$. Since
  $K$ is algebraically closed, there exist elements
  $alpha_1, dots, alpha_m in K$ such that
  $ f(x) = (x - alpha_1) dots (x - alpha_m). $
  But then
  $ 0 = f(d) = (d - alpha_1) dots (d - alpha_m) $
  since $d$ commutes with all the elements of $K$. Because $D$ is a skewfield,
  #source(194)the last equation implies that some $d - alpha_i = 0$, so
  $d in K$.

  The results for matrix representations are immediate corollaries of the
  results on modules we have just proved. This completes the proof of Schur's
  lemma.
]

#statement("Burnside's Theorem", "th", italic: true, title: emph[Burnside
  [@bib:Burnside1911]])[
  Let $A$ be an algebra over an algebraically closed field $K$, and let $M$ be
  an irreducible left $A$-module. Then
  $ A_L = Hom_K lr((M, M)). $
  #idx(target: [@th:burnside-algebra], "Burnside theorem")
]<th:burnside-algebra>

#proof[
  By Schur's lemma, we have,
  $ D = Hom_A lr((M, M)) = K dot 1_M. $
  By Theorem~@th:wedderburn-simple-ring, it follows that
  $ A_L = Hom_D lr((M, M)) = Hom_K lr((M, M)), $
  and the theorem is proved.
]

#statement("Remark", "prop")[
  Keeping the above notation, let us fix a $K$-basis $B$ of $M$. Relative to
  this basis, $M$ affords a matrix representation $bold(T)$ of $A$, and in fact
  $bold(T)(a)$ is just the matrix of the linear transformation $a_L$ relative to
  the basis $B$. Thus $a_L mapsto bold(T)(a)$ gives an isomorphism of $A_L$ into
  an algebra of matrices. Theorem~@th:burnside-algebra states that if we set
  $n = (M: K)$, then there corresponds to each matrix $bold(X) in K_n$ an
  element $a in A$ such that
  $ bold(T)(a) = bold(X). $
  Let us set
  $ bold(T)(a) = (f_(i j) lr((a)))_(1 ≤ i, j ≤ n), quad a in A. $
  Then each $f_(i j)$ is a $K$-homomorphism of $A$ into $K$. We shall call
  ${f_(i j): 1 ≤ i, j ≤ n}$ the _coordinate functions_ of the matrix
  representation $bold(T)$.#idx("Coordinate functions")
]<prop:representation-coordinate-functions>

#definition[
  A set of functions ${g_1, dots, g_m}$ from $A$ to $K$ is called _linearly
  dependent_ over $K$ if there exist scalars $alpha_1, dots, alpha_m in K$, not
  all zero, such that
  #idx("Linearly dependent set of functions")
  $
    alpha_1 g_1 lr((a)) + dots + alpha_m g_m lr((a)) = 0
    quad "for all" a in A.
  $<eq:coordinate-function-linear-relation>
  On the other hand, if @eq:coordinate-function-linear-relation implies that
  each $alpha_i = 0$, we call ${g_1, dots, g_m}$ _linearly independent_ over
  $K$.
]<def:function-linear-independence>

We are now ready to prove what may be regarded as a generalization of Burnside's
theorem~@th:burnside-algebra.

#source(195)
#theorem(title: emph[Frobenius and Schur [@bib:Frobenius1906b]])[
  Let $K$ be algebraically closed, $A$ an algebra over $K$, and $M_1, dots, M_k$
  a set of pairwise non-isomorphic irreducible left $A$-modules, with
  $(M_r: K) = n_r$, $1 ≤ r ≤ k$. For each $r$, let $M_r$ afford a matrix
  representation $bold(T)_r$ of $A$ with coordinate functions
  ${f_(i j)^((r)): 1 ≤ i, j ≤ n_r}$. Then the set
  $ {f_(i j)^((r)): 1 ≤ i, j ≤ n_r, 1 ≤ r ≤ k} $
  <eq:inequivalent-coordinate-functions>
  of all coordinate functions is linearly independent over $K$.
  #idx(
    target: [@th:frobenius-schur-coordinate-independence],
    "Frobenius-Schur theorem",
  )
]<th:frobenius-schur-coordinate-independence>

#proof[
  Setting
  $ M = M_1 ∔ dots ∔ M_k, $
  we obtain a completely reducible left $A$-module $M$. The map $a mapsto a_L$
  maps $A$ homomorphically onto a subalgebra $A_L$ of $Hom_K lr((M, M))$ and
  makes $M$ into a left $A_L$-module. Since $A M_r subset M_r$, we have
  $A_L M_r subset M_r$, from which we deduce at once that each $M_r$ is an
  irreducible left $A_L$-module. Furthermore, $M_1, dots, M_k$ are a set of
  pairwise non-isomorphic $A_L$-modules.

  Next we observe that from $A_L M_r subset M_r$ we obtain an embedding
  $ A_L arrow Hom_K lr((M_1, M_1)) ∔ dots ∔ Hom_K lr((M_k, M_k)). $
  We shall now show that indeed
  $ A_L ≅ Hom_K lr((M_1, M_1)) ∔ dots ∔ Hom_K lr((M_k, M_k)); $
  <eq:simultaneous-irreducible-endomorphisms>
  that is, given any elements $lambda_1, dots, lambda_k$ with
  $lambda_r in Hom_K lr((M_r, M_r))$, $1 ≤ r ≤ k$, there exists an $a_L in A_L$
  such that
  $ a_L bar.v M_r = lambda_r, quad 1 ≤ r ≤ k. $
  In order to establish @eq:simultaneous-irreducible-endomorphisms we note first
  that $M$ is a completely reducible $A_L$-module; hence, by
  Exercise~@exc:completely-reducible-radical-annihilation, $rad A_L$ annihilates
  $M$. But $M$ is a faithful $A_L$-module, and so $rad A_L = 0$ and $A_L$ is a
  semi-simple ring. However, over a semi-simple ring a module which is a direct
  sum of non-isomorphic irreducible modules is faithful if and only if the
  summands constitute a _full_ set of non-isomorphic modules. Thus there are
  precisely $k$ non-isomorphic minimal left ideals in $A_L$, and these are
  $A_L$-isomorphic to $M_1, dots, M_k$, respectively. Furthermore, there are $k$
  simple components of $A_L$, and for each $r$, the simple component
  corresponding to $M_r$ is isomorphic to $Hom_K lr((M_r, M_r))$ [by
  @th:burnside-algebra]. Therefore
  $ A_L ≅ sum_(r=1)^k Hom_K lr((M_r, M_r)), $
  #source(196)which proves @eq:simultaneous-irreducible-endomorphisms.

  To complete the proof of our theorem, let us suppose we have a relation
  $
    sum_(r=1)^k sum_(i,j=1)^(n_r) alpha_(i j)^((r))
    f_(i j)^((r)) lr((a)) = 0 quad "for all" a in A.
  $
  <eq:inequivalent-coordinate-relation>
  Let us fix $i$, $j$, and $r$, and choose matrices $bold(X)_1, dots, bold(X)_k$
  such that $bold(X)_s = 0$ for $s ≠ r$ and $bold(X)_r$ consists entirely of
  zeros except for $1$ at position $(i, j)$. Then
  @prop:representation-coordinate-functions and
  @eq:simultaneous-irreducible-endomorphisms imply the existence of an element
  $a in A$ such that
  $ bold(T)_1 lr((a)) = bold(X)_1, dots, bold(T)_k lr((a)) = bold(X)_k. $
  <eq:simultaneous-matrix-units>
  Substituting this $a$ into @eq:inequivalent-coordinate-relation, we conclude
  from @eq:simultaneous-matrix-units that
  $ alpha_(i j)^((r)) = 0. $
  But this shows that each coefficient $alpha_(i j)^((r))$ in
  @eq:inequivalent-coordinate-relation is zero, and so the functions given in
  @eq:inequivalent-coordinate-functions are linearly independent over $K$.
]

#idx("Frobenius-Schur theorem", target: [@cor:group-coordinate-independence])
#corollary[
  Let $G$ be a group (not necessarily finite), and let $K$ be an algebraically
  closed field. Suppose $bold(T)_1, dots, bold(T)_k$ are inequivalent
  irreducible matrix representations of $G$ in $K$, and let
  $
    bold(T)_r lr((g)) = (f_(i j)^((r)) lr((g)))_(1 ≤ i,j ≤ n_r),
    quad g in G.
  $
  Then the coordinate functions
  $ {f_(i j)^((r)): 1 ≤ i, j ≤ n_r, 1 ≤ r ≤ k} $
  are linearly independent over $K$; that is,
  $
    sum_(i,j,r) alpha_(i j)^((r)) f_(i j)^((r)) lr((g)) = 0
    quad "for all" g in G
  $<eq:group-coordinate-relation>
  implies that each $alpha_(i j)^((r)) = 0$.
]<cor:group-coordinate-independence>

#proof[
  Let us set $A = K G$, the group algebra of $G$ over $K$. Each representation
  $bold(T)_r$ can be extended by linearity to a representation of $A$. The
  hypothesis implies that the representation spaces which afford
  $bold(T)_1, dots, bold(T)_k$ are irreducible pairwise non-isomorphic
  $A$-modules. The coordinate functions defined above as maps from $G$ into $K$
  can also be extended by linearity to maps of $A$ into $K$. But then
  @eq:group-coordinate-relation implies @eq:inequivalent-coordinate-relation,
  and so by the theorem just proved each $alpha_(i j)^((r)) = 0$.
]

#statement("Remark", "prop")[
  The proof of the preceding corollary holds not only when $G$ is a group but
  also when $G$ is a multiplicative semi-#source(197)group, that is, a system
  closed under multiplication for which the associative law holds and which
  contains an identity element. Thus the above corollary is still valid when $G$
  is a (possibly infinite) semi-group.
]<prop:semigroup-coordinate-independence>

We turn our attention to obtaining some important consequences of the preceding
results.

Let us start with a semi-simple algebra which is a finite-dimensional vector
space over a field $K$. Then all left, right, and two-sided ideals of $A$ are
$K$-subspaces of $A$. In particular, let $M_1, dots, M_n$ be a full set of
non-isomorphic minimal left ideals of $A$; each $M_i$ is then a
finite-dimensional vector space over $K$. Set
$ D^((i)) = Hom_A lr((M_i, M_i)), $
a finite-dimensional division algebra over $K$. If $A_i$ denotes the simple
component of $A$ which contains $M_i$, then $M_i$ is a faithful irreducible
$A_i$-module, and
$ A_i ≅ Hom_(D^((i))) lr((M_i, M_i)). $
Let us define $u_i = (M_i: D^((i)))$; the above shows that
$ A_i ≅ D_(u_i)^((i)), $
a full matrix ring over the division algebra $D^((i))$. Furthermore, it follows
from the proof of Wedderburn's theorem, and also from the discussion at the
beginning of §@sec:the-structure-of-simple-rings, that $A_i$ is a direct sum of
$u_i$ copies of $M_i$. Thus we have
#idx(
  "Frobenius-Schur theorem",
  target: [@eq:semi-simple-algebra-division-components],
)
$ A = A_1 ⊕ dots ⊕ A_n, quad A_i ≅ D_(u_i)^((i)), $
<eq:semi-simple-algebra-division-components>
and $M_i$ may be taken to be a minimal left ideal in the simple ring $A_i$.

We shall equate the $K$-dimensions of both sides of
@eq:semi-simple-algebra-division-components and begin by calculating $(D_u: K)$.
We have already remarked (see Exercise~@exc:tensor-matrices-over-algebra) that
$ D_u ≅ D ⊗_K K_u, quad (D_u: K) = (D: K)u^2. $
Therefore
$ (A: K) = sum_(i=1)^n u_i^2 (D^((i)): K). $
<eq:semi-simple-algebra-dimension>

Suppose for the remainder of this section that $K$ is algebraically closed. From
@th:schur-algebra-endomorphisms it follows that each $D^((i))$ above coincides
with $K$, so that for this case we have
$ A = A_1 ⊕ dots ⊕ A_n, quad A_i ≅ K_(u_i), quad u_i = (M_i: K), $
<eq:split-semi-simple-algebra-components>
#source(198)and
$ (A: K) = sum_(i=1)^n u_i^2. $<eq:split-algebra-sum-square-dimensions>
Furthermore, $M_i$ occurs with multiplicity $u_i = (M_i: K)$ in the
decomposition of $A$ into a direct sum of minimal left ideals.

Now let $G$ be a finite group of order $[G: 1]$, and suppose $K$ is
algebraically closed and
$ char K ∤ [G: 1]. $
By Maschke's theorem @th:maschke-modules and
@prop:semi-simple-all-modules-reducible, we conclude that the group algebra
$K G$ is semi-simple. If $M_1, dots, M_n$ are a full set of non-isomorphic
irreducible $K G$-modules, we have
$
  K G = A_1 ⊕ dots ⊕ A_n, quad
  {A_i} = "simple components of" K G,
$<eq:split-group-algebra-components>
and
$ A_i ≅ K_(u_i), quad u_i = (M_i: K). $
Further, $K G$ contains $u_i$ copies of $M_i$ in its decomposition into minimal
left ideals. From @eq:split-algebra-sum-square-dimensions, we then deduce
#idx("Frobenius-Schur theorem", target: [@eq:group-order-sum-square-degrees])
$ [G: 1] = sum_(i=1)^n u_i^2 $<eq:group-order-sum-square-degrees>
since $K G$ has $K$-dimension $[G: 1]$.

On the other hand, we may view @eq:split-group-algebra-components as giving a
method for obtaining a full set of non-isomorphic irreducible $K G$-modules, or
equivalently, a full set of inequivalent irreducible matrix representations of
$G$ in $K$. Namely, we have only to find a full set of non-isomorphic minimal
left ideals in the group algebra $K G$; these are the desired $K G$-modules, and
the matrix representations they afford are the desired $K$-representations of
$G$.

One test for determining whether a set of inequivalent irreducible
representations of $G$ in $K$ is a complete set is given by
@eq:group-order-sum-square-degrees, namely, such a set is complete if and only
if the sum of the squares of the dimensions equals the order of $G$.

We cannot give any straightforward general method for obtaining the minimal left
ideals of the group algebra $K G$. We can, however, give an intrinsic
determination of the number $n$ of inequivalent irreducible $K$-representations
of $G$. This formula is given by the following striking result:

#theorem[
  Let $G$ be a finite group, and $K$ an algebraically closed field such that
  $char K ∤ [G: 1]$. Then the number of #source(199)non-isomorphic irreducible
  $K G$-modules is the same as the number of conjugate classes of $G$.
]<th:irreducible-number-conjugate-classes>

To prove this, we observe first that the rings $A_i$ in
@eq:split-group-algebra-components annihilate each other, so that we have
$ "center of" K G = ("center of" A_1) ⊕ dots ⊕ ("center of" A_n). $
Now $A_i ≅ K_(u_i)$, and it is easily verified that the only matrices which
commute with all matrices in the full matrix ring $K_(u_i)$ are the scalar
matrices (that is, scalar multiples of the identity matrix). Therefore the
center of $K_(u_i)$ is one dimensional over $K$, and so
$ ("center of" A_i: K) = 1. $
Consequently, we have
$ n = (("center of" K G): K) $

Now let $frak(C)_1, dots, frak(C)_s$ denote the conjugate classes of $G$. For
each $i$, define the element $C_i$ in the group algebra $K G$ by
$ C_i = sum_(x in frak(C)_i) x. $<eq:group-algebra-conjugacy-class-sum>
We shall show that $s = n$ by proving

#idx(
  "Conjugate classes",
  "of $G$",
  target: [@th:group-algebra-center-class-sums],
)
#theorem[
  The elements $C_1, dots, C_s$ of $K G$ form a $K$-basis for the center of
  $K G$. (This holds for an arbitrary field $K$, assuming only that $G$ is a
  finite group.)
]<th:group-algebra-center-class-sums>

#proof[
  First of all, the elements ${C_i}$ belong to the center of $K G$ since for all
  $h in G$ (see Exercise~@exc:group-algebra-class-sums),
  $ h C_i h^(-1) = sum_(x in frak(C)_i) h x h^(-1) = C_i. $
  Moreover, the elements ${C_1, dots, C_s}$ are linearly independent over $K$
  since they are sums of non-overlapping sets of group elements. Finally, let
  $y = sum alpha_g g$ belong to the center of $K G$. Then for each $h in G$ we
  have
  $ sum alpha_g g = y = h y h^(-1) = sum alpha_g dot h g h^(-1), $
  and comparing coefficients we obtain
  $ alpha_(h^(-1) g h) = alpha_g quad "for all" g in G. $
  Thus $alpha_g = alpha_(g')$ whenever $g, g'$ are in the same conjugate class
  of $G$, and so $y$ is a $K$-linear combination of the ${C_i}$. This completes
  the proof of Theorems @th:group-algebra-center-class-sums and
  @th:irreducible-number-conjugate-classes.
]

#source(200)
#statement("Remark", "prop")[
  This argument shows that given a field $K$, not assumed to be algebraically
  closed, and such that $char K ∤ [G: 1]$, the number of non-isomorphic
  irreducible left $K G$-modules is always less than or equal to the number of
  conjugate classes in $G$.
]<prop:irreducible-number-conjugacy-bound>

We conclude this section with a basic theorem on non-semi-simple group algebras.
We require first some preliminary results. Let $A$ be a finite-dimensional
algebra#idx("Finite-dimensional algebra") over a field $K$, but $A$ is not
assumed to have a unity element. A _left ideal_ in $A$ is defined to be a
$K$-subspace of $A$ which is a left ideal in the ring $A$. Right ideals and
two-sided ideals are defined similarly. Because $A$ is a finite-dimensional
$K$-space, $A$ satisfies both the D.C.C. and A.C.C. for left and right ideals.
The reader may check that the proofs of Theorems
@th:non-nilpotent-left-ideal-idempotent and @th:largest-nilpotent-ideal hold for
such an algebra $A$. Define $rad A$ by @def:radical-semi-simple-ring. Then we
shall prove

#lemma[
  Let $A ≠ 0$ be a finite-dimensional algebra such that $rad A = (0)$. Then $A$
  has a unity element $1$.
]<lem:radical-zero-algebra-unity>

#proof[
  The proof of @prop:minimal-left-ideal-direct-summand holds as before if
  $A(1 - e)$ is taken to mean the set of elements $x in A$ such that $x e = 0$.
  Then from @th:semi-simple-regular-module we obtain
  $ A = A e_1 ⊕ dots ⊕ A e_n $
  where the ${e_i}$ are orthogonal idempotents. Let $e = e_1 + dots + e_n$. Then
  $x e = x$ for all $x in A$, and we have
  $ A = e A ⊕ A_0 $
  where $A_0 = {x in A: e x = 0}$. Since $A = A e$, we have $A A_0 = 0$, and it
  follows that $A_0$ is a two-sided ideal in $A$ such that $A_0^2 = 0$. Since
  $rad A = (0)$, we have $A_0 = 0$, and we have proved that $e$ is a unity
  element in $A$.
]

#theorem(title: emph[Wedderburn])[
  If a finite-dimensional algebra $A$ over an algebraically closed field $K$ has
  a basis consisting of nilpotent elements, then $A$ is a nilpotent algebra;
  i.e., $A^m = 0$ for some positive integer $m$.
  #idx(target: [@th:wedderburn-nilpotent-basis], "Wedderburn structure theorem")
]<th:wedderburn-nilpotent-basis>

#proof[
  We note first that if $A$ has a basis of nilpotent elements, so does any
  homomorphic image of $A$. We shall use induction on $(A: K)$, and may assume
  that $(A: K) > 1$ and that the result is valid for any algebra with a
  nilpotent basis of fewer than $(A: K)$ elements. If $rad A ≠ (0)$, then
  $(A slash rad A: K) < (A: K)$, and by the #source(201)induction hypothesis,
  $A slash rad A$ is nilpotent. This can happen only if $rad A = A$, and thus
  $A$ is nilpotent in this case. The proof will be completed if we can show that
  the possibility $rad A = (0)$ cannot occur. Indeed, suppose $A$ has a basis of
  nilpotent elements, and let $rad A = (0)$. By @lem:radical-zero-algebra-unity,
  $A$ has a unity element and is a semi-simple algebra. Since $K$ is
  algebraically closed, we deduce from @eq:split-semi-simple-algebra-components
  that $A$ has a homomorphic image which is isomorphic to a full matrix algebra
  $K_n$ for some $n > 0$, and hence $K_n$ has a basis of nilpotent elements.
  This implies that every matrix of $K_n$ has trace zero, which is a
  contradiction, since $e_(1 1)$ (for example) has a non-zero trace. The proof
  of Theorem~@th:wedderburn-nilpotent-basis is completed.
]

#theorem[
  Let $G$ be a $p$-group for some prime $p$, and let $K$ be an algebraically
  closed field of characteristic $p$. Then the elements ${g - 1: g in G, g ≠ 1}$
  form a basis of $rad K G$. Moreover, $K G$ has only one irreducible
  $K G$-module, namely the trivial one $K$ with $g alpha = alpha$, $alpha in K$,
  $g in G$.
]<th:p-group-modular-radical>

#proof[
  Let $N$ be the $K$-subspace of $K G$ generated by the elements
  ${g - 1, g in G, g ≠ 1}$. For each $g in G$, we have $g^(p^k) = 1$ for some
  positive integer $k$, and it follows that $(g - 1)^(p^k) = 0$ in $K G$. Thus
  $N$ is a subspace of $K G$ with a basis of nilpotent elements. For any
  $x in G$, $g in G$, we have $x(g - 1) = (x g - 1) - (x - 1) in N$, and
  $(g - 1)x = (g x - 1) - (x - 1) in N$. Therefore $N$ is a two-sided ideal in
  $K G$, and, by Theorem~@th:wedderburn-nilpotent-basis, $N$ is nilpotent. Since
  the elements ${g - 1: g in G, g ≠ 1}$ form a basis for $N$, we have
  $ K G = K dot 1 ⊕ N, $
  and it follows that $N = rad K G$. The second statement follows at once from
  Theorem~@th:irreducible-modules-radical-quotient, and the fact
  $K G slash (rad K G) ≅ K$.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#idx(
  "Schur's lemma",
  "converse of",
  target: [@exc:converse-schur-complete-reducibility],
)
#exercise[
  (Converse of Schur's lemma.) Let $M$ be a completely reducible $A$-module
  where $A$ is an algebra over $K$. Show that $Hom_A lr((M, M)) = K$ implies
  that $M$ is irreducible. Show further that this result need not be true when
  $M$ is not completely reducible, for example, when $M$ is a two-dimensional
  space which is a module over the algebra
  $ A = {mat(a, b; 0, c): a, b, c in K}. $
]<exc:converse-schur-complete-reducibility>

#exercise[
  #idx(
    "Irreducible representation",
    "of a direct product",
    target: [@exc:direct-product-irreducibles-tensor],
  )
  Let $G_i$ $(i = 1, 2)$ be finite groups, $G = G_1 times G_2$ their direct
  product. Let $M_i$ be an irreducible $K G_i$-module $(i = 1, 2)$ where $K$ is
  an algebraically closed field such that $char K ∤ [G: 1]$. Make $M_1 ⊗_K M_2$
  into a $K G$-module by setting #source(202)$
    (g_1, g_2)(m_1 ⊗ m_2) = g_1 m_1 ⊗ g_2 m_2
  $
  for $g_i in G_i$, $m_i in M_i$, $i = 1, 2$. Show that $M_1 ⊗_K M_2$ is an
  irreducible $K G$-module and that all irreducible $K G$-modules have this form
  #hint[@exc:direct-product-irreducibles-tensor][
    For arbitrary $bold(T)_i in Hom_K lr((M_i, M_i))$, show that there exists
    $x_i in K G_i$ such that $(x_i)_L = bold(T)_i$, $i = 1, 2$. Deduce from this
    that $(K G)_L$ contains all $K$-homomorphisms of $M_1 ⊗_K M_2$ of the form
    $bold(T)_1 ⊗ bold(T)_2$, and so
    $(K G)_L = Hom_K lr((M_1 ⊗_K M_2, M_1 ⊗_K M_2))$, thereby establishing the
    irreducibility of $M_1 ⊗_K M_2$. By @eq:group-order-sum-square-degrees, it
    is then sufficient to show that $M_1 ⊗_K M_2$ is not isomorphic to
    $M'_1 ⊗_K M'_2$ unless $M_1 ≅ M'_1$ and $M_2 ≅ M'_2$. For this, use the fact
    that if $M_1 ≇ M'_1$, then there is an idempotent $e in K G_1$ such that
    $e M_1 = M_1$ and $e M'_1 = 0$, and then
    $
      e(M_1 ⊗ M_2) = M_1 ⊗ M_2 quad "while"
      e(M'_1 ⊗ M'_2) = 0.
    $
  ]<hint:direct-product-irreducibles-tensor>
]<exc:direct-product-irreducibles-tensor>
