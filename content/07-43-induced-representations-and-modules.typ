#import "main-defs.typ": *
#import "statements.typ": *
#import "diagrams/07-43-induced-representations-and-modules.typ": *

== Induced Representations and Modules
<sec:induced-representations-and-modules>

#source(326)Let $H$ be a subgroup of a finite group $G$, and let $K$ be an
arbitrary field. For a left $K H$-module $L$, we shall denote by $L^G$ the left
$K G$-module
$ L^G=K G ⊗_(K H) L. $
On the other hand, if $M$ is a left $K G$-module, we denote by $M_H$ the left
$K H$-module obtained by restriction of the set of operators on $M$ from $K G$
to $K H$. (The elementary properties of _induced modules_ $L^G$ have already
been worked out in §@ss:induced-modules.) Similar terminology will be used for
representations. For example, if $bold(S)$ is the matrix representation of $H$
afforded by the left $K H$-module $L$, the matrix representation afforded by
$L^G$ is called the _induced matrix representation_ and will be denoted by
$bold(S)^G$. If $bold(T)$ is a matrix representation of $G$, then $bold(T)_H$
denotes the restriction of $bold(T)$ to $H$. We assume familiarity with all of
§@ss:induced-modules and shall use results from that section without always
pinpointing the reference.
#idx("Induced modules", target: [@sec:induced-representations-and-modules])
#idx("Induced matrix representation")

Some special kinds of induced representations are of interest by themselves. The
simplest is the representation induced from the 1-representation $T:H -> {1}$ of
a subgroup $H$. The degree of the induced representation $T^G$ is the index
$[G:H]$ of $H$ in $G$, and the matrices $T^G lr((g))$, $g in G$, all are
permutation matrices (see Exercise~@exc:induced-trivial-representation). $T^G$
is a _permutation representation_ in the sense of
§@sec:definitions-and-examples-of-representations,
Example~@exm:permutation-representations. Not every permutation representation,
however, is an induced representation (see
Exercise~@exc:transitive-monomial-induction).

Another representation which has proved to be useful is the _monomial
representation_, which is the name given to a matrix representation $bold(T)$ of
$G$ such that for each $g in G$, $bold(T)(g)$ has exactly one non-zero entry in
each row and column. For example, let $U$ be a one-dimensional representation of
a subgroup $H$ of $G$, and let $T=U^G$. Then it is easily seen from the
calculation of $U^G$ given in §@ss:induced-modules that $T$ is a monomial
representation. To express ourselves clearly on this point, we shall call an
_induced monomial representation_ any induced representation $U^G$, where $U$ is
a one-dimensional representation of a subgroup. In
Exercise~@exc:transitive-monomial-induction, we shall give a sufficient
condition for an arbitrary monomial representation to be an induced monomial
representation. In §@sec:imprimitive-modules, the concept of monomial
representation is generalized to the important notion of an imprimitive module,
and from this theory it follows in particular that every irreducible monomial
representation is an induced monomial representation.
#idx("Monomial representation")
#idx("Induced monomial representation")

#source(327)We consider now the operations of forming tensor products and
contragredient modules, and prove that these operations commute with the
operation of forming induced modules. We begin with tensor products.

#definition[
  Let $G_1$ and $G_2$ be finite groups, and let $P=G_1 times G_2$ be their
  direct product. Let $L_i$ be a left $K G_i$-module, $i=1,2$. Then the _outer
  tensor product_ $L_1 hash L_2$ of $L_1$ and $L_2$ is the left $K P$-module
  whose underlying vector space is $L_1 ⊗_K L_2$, with the module operation
  given by
  $
    (g_1,g_2)(l_1 ⊗ l_2)=g_1 l_1 ⊗ g_2 l_2,
    quad (g_1,g_2) in P,l_i in L_i,i=1,2,
  $
  and extended to $K P$ and $L_1 ⊗_K L_2$ by linearity.
  #idx("Outer tensor product", target: [@def:outer-tensor-product])
]<def:outer-tensor-product>

In terms of representations, let $T_1$ and $T_2$ be the representations of $G_1$
and $G_2$ afforded by the modules $L_1$ and $L_2$, respectively. Then the module
$L_1 hash L_2$ affords the representation $T_1 hash T_2$ of $P$, where
$
  (T_1 hash T_2)(g_1,g_2)=T_1 lr((g_1)) ⊗ T_2 lr((g_2)),
  quad (g_1,g_2) in P.
$
From §@ss:tensor-vector-spaces we recall that if both $L_1$ and $L_2$ are
$K G$-modules, we define a left $K G$-module $L_1 ⊗_K L_2$ where the action of
$G$ is given by
$ g(l_1 ⊗ l_2)=g l_1 ⊗ g l_2, quad g in G,l_i in L_i,i=1,2. $
If $L_1$ and $L_2$ afford the representations $T_1$ and $T_2$, then $L_1 ⊗ L_2$
affords the _(inner) tensor product representation_
$ T_1 ⊗ T_2:(T_1 ⊗ T_2)(g)=T_1 lr((g)) ⊗ T_2 lr((g)). $
#idx("Inner tensor product")

We may relate the concepts of outer and inner tensor products in the following
manner. Let $G_0$ be the _diagonal subgroup_ of $G times G$; that is,
$ G_0={(g,g):g in G}. $
#idx("Diagonal subgroup")
Then $G_0$ is isomorphic to $G$, and if we identify $G_0$ with $G$, we have
$ (L_1 hash L_2)_(G_0) ≅ L_1 ⊗_K L_2, $
as left $K G$-modules, or in terms of representations, letting “$≅$” denote
equivalence,
$ (T_1 hash T_2)_(G_0) ≅ T_1 ⊗ T_2. $
A further comparison between outer and inner tensor products comes if we
identify $K P=K(G_1 times G_2)$ with $K G_1 ⊗_K K G_2$ (see
Exercise~@exc:tensor-group-algebra-product). Then the reader may verify that on
$L_1 hash L_2$, we have
$
  (a_1 ⊗ a_2)(l_1 ⊗ l_2)=a_1 l_1 ⊗ a_2 l_2,
  quad a_i in K G_i,l_i in L_i,i=1,2
$
#source(328)whereas it is _not_ true for $L_1 ⊗ L_2$ that
$ a(l_1 ⊗ l_2)=a l_1 ⊗ a l_2 $
for all $a in K G$, although it is true for $a in G$.

#theorem[
  Let $H_i$ be a subgroup of $G_i$, $i=1,2$, and let $L_i$ be a left
  $K H_i$-module, $i=1,2$. Then
  $ (L_1 hash L_2)^(G_1 times G_2) ≅ L_1^(G_1) hash L_2^(G_2). $
  <eq:outer-tensor-induction>
]<th:outer-tensor-induction>
#proof[
  We first exploit the basic property of tensor products
  [Theorem~@th:tensor-product-existence] to construct a
  $K(G_1 times G_2)$-homomorphism of $(L_1 hash L_2)^(G_1 times G_2)$ into
  $L_1^(G_1) hash L_2^(G_2)$. In this discussion we shall identify
  $K(G_1 times G_2)$ with $K G_1 ⊗ K G_2$ and shall ask the reader to tell from
  the context over what ring the various tensor products are taken. The whole
  argument is clear from the diagram:

  $ #outer-induction-factorization() $

  where $t$ is the canonical bilinear map of the cartesian product
  $(K G_1 ⊗ K G_2) times (L_1 hash L_2) ->
  (L_1 hash L_2)^(G_1 times G_2)$, and $eta$ is the balanced map with respect to
  $K H_1 ⊗ K H_2$ given by
  $
    eta(a_1 ⊗ a_2, l_1 ⊗ l_2)=(a_1 ⊗ l_1) ⊗ (a_2 ⊗ l_2),
    quad a_i in K G_i,l_i in L_i,i=1,2.
  $
  By Theorem~@th:tensor-product-existence, there exists a $K$-homomorphism
  $eta'$ of $(L_1 hash L_2)^(G_1 times G_2)$ into $L_1^(G_1) hash L_2^(G_2)$
  such that $eta' t=eta$, that is
  $
    eta'((a_1 ⊗ a_2) ⊗ (l_1 ⊗ l_2))=(a_1 ⊗ l_1) ⊗ (a_2 ⊗ l_2),
    quad a_i in K G_i,l_i in L_i,i=1,2.
  $
  The mapping $eta'$ is clearly a $K G_1 ⊗ K G_2$-homomorphism of
  $(L_1 hash L_2)^(G_1 times G_2)$ onto $L_1^(G_1) hash L_2^(G_2)$. Since the
  dimensions over $K$ of $(L_1 hash L_2)^(G_1 times G_2)$ and
  $L_1^(G_1) hash L_2^(G_2)$ are equal by @eq:induced-module-dimension, it
  follows that $eta'$ is an isomorphism, and Theorem~@th:outer-tensor-induction
  is proved.
]

Now we come to contragredient modules and representations. The contragredient
representation has already appeared in Chapter~@ch:group-characters [see
@th:conjugate-irreducible-character] as the representation whose character is
the complex conjugate of a given character. For our purposes in this chapter, we
shall take a somewhat more general point of view.

First, we recall that the _dual space_ $L^*$ of a finite-dimensional vector
space $L$ over $K$ is the space $Hom_K (L,K)$ of all linear functions #source(
  329,
)$psi:L -> K$. If ${l_1,dots,l_s}$ is a $K$-basis of $L$, then $L^*$ has a dual
basis consisting of the functions ${psi_1,dots,psi_s}$ such that
$ psi_i lr((l_j))=delta_(i j), quad 1 <= i,j <= s. $
<eq:dual-basis-pairing>
#idx("Dual space")
If $T in Hom_K (L,L)$, the _transpose_ $T^*$ of $T$ is the element of
$Hom_K (L^*,L^*)$ such that
$ (T^* psi)(l)=psi(T l), quad psi in L^*,l in L. $
#idx("Transpose")
Let $bold(T)=(a_(i j))$ be the matrix of $T$ with respect to the basis
${l_1,dots,l_s}$, so that
$ T l_i=sum_(j=1)^s a_(j i) l_j, quad 1 <= i <= s. $
Then the matrix $bold(T)^*$ of $T^*$ with respect to the basis
${psi_1,dots,psi_s}$ satisfying @eq:dual-basis-pairing is the _transpose matrix_
$attach(bold(T), tl: t)$ of $bold(T)$, and the $(i,j)$ entry of
$attach(bold(T), tl: t)$ is $a_(j i)$.
#idx("Transpose matrix")

#definition[
  Let $A$ be an algebra over $K$ and $L$ a left $A$-module. Let $L^*$ be the
  dual space of $L$. Then $L^*$ becomes a right $A$-module if we define
  $ (psi a)(l)=psi(a l), quad psi in L^*,a in A,l in L. $
  The right $A$-module $L^*$ is called the _dual_ of $L$. Similarly, we may
  associate with any right $A$-module its dual, which is a left $A$-module.
  #idx("Dual module", target: [@def:dual-algebra-module])
]<def:dual-algebra-module>

#claim[
  $L^*$ is an irreducible right $A$-module if and only if $L$ is an irreducible
  left $A$-module.
]<prop:dual-irreducibility>
#proof[
  Let $U$ be an $A$-submodule of $L$, and let
  $ U^perp={psi in L^*:psi(U)=0}. $
  Then $U^perp$ is an $A$-submodule of $L^*$, whose dimension over $K$ is
  $(L:K)-(U:K)$, as is easily seen by taking suitable dual bases
  @eq:dual-basis-pairing in $L$ and $L^*$. Similarly, an $A$-submodule $U^*$ of
  $L^*$ gives rise to an $A$-submodule $U$ of $L$ where
  $ U={l in L:psi(l)=0 "for all" psi in U^*}, $
  and we have $(U:K)=(L:K)-(U^*:K)$. The statement @prop:dual-irreducibility is
  an immediate consequence of these remarks.
]

In general, the construction of dual modules has the unpleasant feature of
forming right modules from left modules. If $A=K G$ is the group algebra of a
finite group, however, we can make the dual $L^*$ of a left $K G$-module $L$
into a left $K G$-module in the following way.

#definition[
  #source(330)Let $L$ be a left $K G$-module. The _contragredient module_ $L^*$
  of $L$ is the left $K G$-module in which the underlying vector space is the
  dual space $L^*$ of $L$ and with the module operation given by
  $ (g psi)(l)=(psi g^(-1))(l)=psi(g^(-1) l), $
  <eq:contragredient-module-action>
  for $g in G$, $psi in L^*$, $l in L$. The operation is then extended to all
  $K G$ by linearity.
  #idx("Contragredient module", target: [@def:contragredient-module])
]<def:contragredient-module>

It is easily verified that if $L$ affords a matrix representation $bold(T)$,
then relative to the dual basis, $L^*$ affords a matrix representation $bold(W)$
(called the _contragredient representation_ of $bold(T)$), given by
$ bold(W)(g)=attach(bold(T), tl: t) lr((g^(-1))), quad g in G, $
where $attach(bold(T), tl: t)$ denotes the transpose of the matrix $bold(T)$.
[See @th:conjugate-irreducible-character.]
#idx("Contragredient representation")
Now we prove

#theorem[
  Let $H$ be a subgroup of $G$ and $L$ a left $K H$-module. Then
  $ (L^G)^* ≅ (L^*)^G $
  as left $K G$-modules.
]<th:contragredient-induction>
#proof[
  Once again it is clear that both modules have the same dimension over $K$, so
  that it is sufficient to set up a $K G$-homomorphism of one onto the other. We
  first define a balanced map, with respect to $K H$, of $K G times L^*$ into
  the dual space of $L^G$ as follows: Let ${g_1,dots,g_t}$ be a set of left
  coset representatives of $H$ in $G$; then, from §@ss:induced-modules, every
  element of $K G$ can be expressed uniquely in the form $sum g_i b_i$,
  $b_i in K H$, whereas every element of $L^G$ can be expressed uniquely in the
  form $sum g_i ⊗ l_i$, $l_i in L$. Now let $(sum g_i b_i,psi)$ be a pair
  belonging to $K G times L^*$. To this pair we assign the element
  $phi in (L^G)^*$ whose action on an element $x=sum g_i ⊗ l_i in L^G$ is given
  by
  $ phi(x)=sum_(i=1)^t (b_i psi)(l_i) $
  where $b_i psi$ is defined by @eq:contragredient-module-action. Evidently the
  pairs
  $ (sum g_i b_i b,psi) quad "and" quad (sum g_i b_i,b psi), $
  for a fixed $b in K H$, are mapped onto the same linear function on $L^G$.
  Therefore the map is balanced, and there exists a $K$-homomorphism $eta$ of
  $(L^*)^G$ into $(L^G)^*$ such that
  $ [eta(sum g_i ⊗ psi_i)](sum g_i ⊗ l_i)=sum_(i=1)^t psi_i lr((l_i)) $
  <eq:induced-dual-pairing>
  #source(331)for $psi_i in L^*$ and $l_i in L$. Let $g in G$; then we have for
  each $i$,
  $ g g_i=g_j h_(j i) $
  for some $j$ depending on $i$, and some $h_(j i) in H$. Then
  $
    [eta(g(g_i ⊗ psi))](sum g_i ⊗ l_i) & =eta(g_j ⊗ h_(j i) psi)
                                         (sum g_i ⊗ l_i) \
                                       & =(h_(j i) psi)(l_j)
                                         =psi(h_(j i)^(-1) l_j),
  $
  whereas, since $g^(-1) g_j=g_i h_(j i)^(-1)$, we have
  $
    [g(eta(g_i ⊗ psi))](sum g_i ⊗ l_i)
    =[eta(g_i ⊗ psi)](sum g^(-1) g_i ⊗ l_i)
    =psi(h_(j i)^(-1) l_j).
  $
  Therefore $eta$ is a $K G$-homomorphism. From @eq:induced-dual-pairing it is
  clear that $eta((L^*)^G)$ has the same dimension as $(L^G)^*$. Therefore $eta$
  is a $K G$-isomorphism of $(L^*)^G$ onto $(L^G)^*$, and
  Theorem~@th:contragredient-induction is proved.
]
Theorem~@th:contragredient-induction is also easily proved if one works
exclusively with matrix representations.

The next concept to be introduced is that of intertwining number, which is used
to count the number of times one module appears as a component of another.

#definition[
  Let $L$ and $M$ be left $K G$-modules. Then $Hom_(K G) (L,M)$ is a vector
  space over $K$, and its dimension is called the _intertwining number_ $i(L,M)$
  of $L$ and $M$.
  #idx("Intertwining number", target: [@def:intertwining-number])
]<def:intertwining-number>
The basic properties of the intertwining number are that it is additive:
$ i(L_1 ⊕ L_2,M)=i(L_1,M)+i(L_2,M); $
and, if $K G$ is semi-simple, $i(L,M)$ is symmetric:
$ i(L,M)=i(M,L). $
The proofs of these facts require some preliminary discussion and are given
later in this section [Corollary~@cor:intertwining-number-additivity and
Exercise~@exc:intertwining-number-symmetry]. If $bold(T)$ and $bold(U)$ are
matrix representations afforded by $L$ and $M$, respectively, then $i(L,M)$ is
equal to the dimension over $K$ of the set of intertwining matrices $bold(S)$
such that
$ bold(S) bold(T)(g)=bold(U)(g) bold(S) $
<eq:intertwining-matrix-space>
for all $g in G$. (See §@sec:extension-of-the-ground-field.)

#definition[
  Let $L$ be a left $K G$-module. An _invariant_ (or _G-invariant_) of $L$ is an
  element $l in L$ such that $g l=l$ for all $g in G$. The set of all invariants
  of $L$ forms a $K G$-submodule of $L$.
  #idx("Invariant", target: [@def:module-invariant])
]<def:module-invariant>

#theorem[
  #source(332)Let $L$ and $M$ be left $K G$-modules. The intertwining number
  $i(L,M)$ is equal to the dimension of the space of invariants of the
  $K G$-module $L^* ⊗_K M$.
]<th:intertwining-number-invariants>
#proof[
  We begin with the observation (see Exercise~@exc:tensor-dual-hom) that, if we
  define for $psi in L^*$, $m in M$, the linear transformation
  $psi compose m in Hom_K (L,M)$ by
  $ (psi compose m)(l)=psi(l)m, quad l in L,m in M,psi in L^*, $
  the mapping
  $ sum psi_i ⊗ m_i mapsto sum psi_i compose m_i $
  <eq:tensor-dual-hom-map>
  is a $K$-isomorphism of $L^* ⊗ M$ onto $Hom_K (L,M)$. The linear
  transformation $sum psi_i compose m_i$ belongs to $Hom_(K G) (L,M)$ if and
  only if for all $l in L$ and $g in G$, we have
  $ (sum psi_i compose m_i)(g l)=g[(sum psi_i compose m_i)(l)]; $
  in other words
  $ sum psi_i lr((g l))m_i=sum psi_i lr((l))g m_i. $
  This implies that for all $g in G$,
  $ sum (g^(-1) psi_i)(l)g^(-1) m_i=sum psi_i lr((l))m_i. $
  Because of the isomorphism @eq:tensor-dual-hom-map, it follows that
  $ sum g^(-1) psi_i ⊗ g^(-1) m_i=sum psi_i ⊗ m_i $
  for all $g in G$, and hence $sum psi_i ⊗ m_i$ is an invariant of $L^* ⊗_K M$.
  Conversely, any invariant of $L^* ⊗_K M$ corresponds to an element of
  $Hom_(K G) (L,M)$ under the isomorphism @eq:tensor-dual-hom-map. This
  completes the proof of @th:intertwining-number-invariants.
]

#corollary[
  If $L=L_1 ⊕ L_2$, then $i(L,M)=i(L_1,M)+i(L_2,M)$ for any left $K G$-module
  $M$.
]<cor:intertwining-number-additivity>
#proof[
  It is only necessary to remark that $L^* ≅ L_1^* ⊕ L_2^*$ as left
  $K G$-modules, and that the dimension of the space of $G$-invariants of a
  direct sum is the sum of the dimensions of the spaces of invariants in the
  components.
]

#definition[
  Let $L$ be a completely reducible $K G$-module, and let $M$ be an irreducible
  $K G$-module. We say that an integer $m$ is the _number of times that M is
  contained in L_ if a decomposition of $L$ into irreducible components contains
  exactly $m$ submodules isomorphic to $M$.
]<def:irreducible-module-multiplicity>

#source(333)For example, if $bold(T)$ and $bold(U)$ are matrix representations
of $G$ such that $bold(T)^* ⊗ bold(U)$ is completely reducible,
Theorem~@th:intertwining-number-invariants asserts that the intertwining number
$i(bold(T),bold(U))$ is equal to the number of times the 1-representation is
contained in $bold(T)^* ⊗ bold(U)$.

#theorem[
  Let $L$ be a completely reducible $K G$-module, where $K$ is an algebraically
  closed field, and let $M$ be an irreducible $K G$-module. Then the number of
  times $M$ is contained in $L$ is equal to the intertwining number $i(L,M)$. A
  completely reducible module $L$ is irreducible if and only if $i(L,L)=1$.
]<th:intertwining-number-multiplicity>
#proof[
  Let $L=L_1 ⊕ dots ⊕ L_r$ where the ${L_i}$ are irreducible. By
  @cor:intertwining-number-additivity we have
  $ i(L,M)=i(L_1,M)+dots+i(L_r,M). $
  Since $K$ is algebraically closed, the results of
  §@sec:theorems-of-burnside-frobenius-and-schur imply that
  $ i(L_j,M)=cases(0 & quad "if" L_j ≇ M, 1 & quad "if" L_j ≅ M). $
  Both assertions of the theorem follow from these remarks. (See
  Exercise~@exc:converse-schur-complete-reducibility.)
]

_Remark._ In Theorem~@th:intertwining-number-multiplicity, it is only necessary
to assume that $K$ is a splitting field for $G$.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $M$ be a vector space over $K$ with basis $B={m_1,dots,m_n}$, and let $T$
  be a permutation representation of a finite group $G$ by linear
  transformations on $M$ such that for each $g in G$, $T(g)$ is a permutation of
  the basis $B$. The representation $T$ is called a _transitive permutation
  representation_ if for every $i$ and $j$, $1 <= i,j <= n$, there exists a
  $g in G$ such that $T(g)m_i=m_j$. Prove that $T=U^G$ where $U$ is the
  1-representation of the subgroup $H$ of $G$ defined by
  $ H={g in G:T(g)m_1=m_1}. $<eq:monomial-basis-stabilizer>
  Is every permutation representation an induced representation? More generally,
  a representation $T$ is called a _monomial representation_ if
  $T(g)m_i=alpha_(j i) lr((g))m_j$ for each $g in G$ and $1 <= i <= n$, where
  $j$ is an index depending on $i$ and $g$, and $alpha_(j i) lr((g)) in K$. Then
  each $T(g)$ defines a permutation of the basis $B$, and, if the permutations
  given by the $T(g)$, $g in G$, are transitive on $B$, then $T ≅ U^G$ where $U$
  is a certain one-dimensional representation of the subgroup
  $H={g in G:T(g)m_1 in K m_1}$ of $G$.
  #idx(
    "Transitive permutation representation",
    target: [@exc:transitive-monomial-induction],
  )
  #idx("Monomial representation", target: [@exc:transitive-monomial-induction])
]<exc:transitive-monomial-induction>

#exercise[
  By Exercise~@exc:invariant-hermitian-form, every complex representation of a
  finite group $G$ is equivalent to a unitary representation. Prove that every
  matrix representation of $G$ by _real orthogonal_ matrices is equivalent to
  its contragredient representation.
]<exc:orthogonal-contragredient-equivalence>

#exercise[
  (#source(334)Mackey [@bib:Mackey1951]). Let $H$ be a subgroup of $G$, and let
  $L$ be a left $K H$-module. Let $hat(L)$ be the set of all functions
  $f:G -> L$ such that $f(h g)=h f(g)$, $h in H$, $g in G$. The set $hat(L)$
  becomes a vector space over $K$ if we define
  $
    (f_1+f_2)(g) & =f_1 lr((g))+f_2 lr((g)), quad f_i in hat(L),g in G, \
    (alpha f)(g) & =alpha f(g), quad alpha in K,
  $
  and a left $K G$-module if we define
  $ (g f)(x)=f(x g), quad g,x in G,f in hat(L). $
  Prove that $hat(L) ≅ L^G$ as left $K G$-modules.
]<exc:induced-functions-model>

#exercise[
  (Higman [@bib:Higman1955a]). Let $H$ be a subgroup of $G$, and suppose that to
  every left $K H$-module $L$ there corresponds a left $K G$-module $I(L)$ such
  that the following conditions hold:
  #case-list(
    numbering: "(i)",
    [#case[
      there exists a $K H$-isomorphism $epsilon$ of $L$ into $I(L)_H$ such that
      $I(L)$ is generated as a $K G$-module by $epsilon(L)$;
    ]<case:induction-universal-generator>],
    [#case[
      for any left $K G$-module $M$ and any $K H$-homomorphism
      $lambda:L -> M_H$, there exists a $K G$-homomorphism $lambda':I(L) -> M$
      such that
      $ lambda' epsilon=lambda. $
    ]<case:induction-universal-map>],
  )
  Prove that $I(L)$ is uniquely determined up to $K G$-isomorphism by the
  properties @case:induction-universal-generator and
  @case:induction-universal-map. Prove that if we set $I(L)=L^G$, then
  @case:induction-universal-generator and @case:induction-universal-map are
  satisfied.
]<exc:induction-universal-property>

#exercise[
  If $H subset G$ and $L$ is a left $K H$-module, prove that the dimension of
  the space of $H$-invariants of $L$ is equal to the dimension of the space of
  $G$-invariants of $L^G$.
]<exc:induction-invariants-dimension>

#exercise[
  Let $K G$ be a semi-simple algebra. Prove that, for any two $K G$-modules $L$
  and $M$, $i(L,M)=i(M,L)$. #hint[@exc:intertwining-number-symmetry][
    Prove that $(L^* ⊗_K M)^* ≅ M^* ⊗_K L$, and apply
    Theorem~@th:intertwining-number-invariants. Finally prove that if $K G$ is
    semi-simple, the dimension of the space of $G$-invariants of $N$ is equal to
    the dimension of the space of $G$-invariants of $N^*$, for all $K G$-modules
    $N$.
  ]<hint:intertwining-number-symmetry>
]<exc:intertwining-number-symmetry>

#exercise[
  Let $T_1$ be an induced monomial representation of a group $G_1$ and $T_2$ an
  induced monomial representation of a group $G_2$. Prove that $T_1 hash T_2$ is
  an induced monomial representation of the direct product $G_1 times G_2$.
]<exc:outer-induced-monomial>

#exercise[
  Let $T$ be a permutation matrix representation of a finite group $G$ over a
  field $K$ with $"char" K divides.not [G:1]$, by permutations acting on a set
  $X$ of $n$ elements. Prove that the number of times the 1-representation
  appears in $T$ is equal to the number of orbits in $X$ relative to $G$.
  #hint[@exc:permutation-trivial-multiplicity-orbits][
    Apply Theorem~@th:intertwining-number-multiplicity to show that the number
    of times the 1-representation appears is equal to the dimension of the space
    of invariants of $1 ⊗ T ≅ T$ and that the space of invariants of $T$ is
    spanned by the sums of basis vectors belonging to the different orbits.
  ]<hint:permutation-trivial-multiplicity-orbits>
  [See @th:permutation-character-principal-multiplicity.]
]<exc:permutation-trivial-multiplicity-orbits>

#exercise[
  Let $L$ and $M$ be $K G$-modules where $"char" K divides.not [G:1]$, and
  suppose that $L$ is irreducible. Show that if $M ⊗_K L^*$ contains the
  1-representation of $G$, then $M$ contains $L$ as a direct summand. Is the
  converse true?
]<exc:trivial-tensor-irreducible-summand>
