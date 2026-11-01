#import "main-defs.typ": *
#import "statements.typ": *

== Modules over Quasi-Frobenius Rings
<sec:modules-over-quasi-frobenius-rings>

#idx(
  "Modules",
  "over quasi-Frobenius rings",
  target: [@sec:modules-over-quasi-frobenius-rings],
)
#idx(
  "Quasi-Frobenius rings",
  "modules over",
  target: [@sec:modules-over-quasi-frobenius-rings],
)
#idx(
  "Double centralizer property",
  target: [@sec:modules-over-quasi-frobenius-rings],
)

This section contains two results on modules over quasi-Frobenius rings which
generalize familiar theorems for semi-simple rings. The first is the result that
any faithful module over a quasi-Frobenius ring has the double centralizer
property. The argument we give is due to Nesbitt and Thrall [@bib:Nesbitt1946],
and has already been used in our proof of Wedderburn's theorem
@th:wedderburn-simple-ring. This theorem has two noteworthy special cases.
First, it implies that any module over a semi-simple ring has the double
centralizer property (see Exercise @exc:semi-simple-module-double-centralizer).
On the other hand, let $V$ be a vector space over a field $K$, and $T$ a linear
transformation of $V$. By Exercise @exc:quasi-frobenius-ring-examples
@case:quasi-frobenius-polynomial-transformation-ring, the ring $K[T]$ of
polynomials in $T$ is a quasi-Frobenius ring, and the double centralizer theorem
for the pair $(V,K[T])$ states that the only linear transformations of $V$ which
commute with every linear transformation which commutes with $T$ are polynomials
in $T$. This result is a well-known theorem of Wedderburn#idx(
  "Wedderburn's theorem",
) ([@bib:Wedderburn1934], p. 106). However, not every algebra of linear
transformations $A$ on a vector space $V$ has the double centralizer property
(see Exercise @exc:triangular-algebra-not-double-centralizer), and no
characterization of algebras with this property is known at present (see Thrall
#source(416) [@bib:Thrall1948] and Morita [@bib:Morita1958b]).

The second result has as its starting point the fact that if $M$ is any finitely
generated left module over a semi-simple ring $A$, then $Hom_A lr((M,M))$ is a
semi-simple ring (this result follows easily from Exercise
@exc:isotypic-endomorphism-ring and the material in Chapter
@ch:semi-simple-rings-and-group-algebras). We give in this section a sufficient
condition for $Hom_A lr((M,M))$ to be quasi-Frobenius when $A$ is a
quasi-Frobenius ring.

We begin the section with an important lemma.

#lemma[
  Let $e$ be a primitive idempotent in a quasi-Frobenius ring $A$, and let $I$
  be the unique minimal subideal of $A e$. Let $V$ be a left $A$-module such
  that $I V != 0$. Then $V$ contains a direct summand isomorphic to $A e$.
]<lem:socle-action-principal-indecomposable-summand>

#proof[
  By Theorem @th:quasi-frobenius-socle-indecomposables, $A e$ does have a unique
  minimal submodule $I=l(N)e$. The hypothesis of the lemma implies that there
  exists an element $v in V$ such that $I v != 0$, and we may assume $v=e v$.
  Then
  $ theta:a e arrow a e v=a v $
  is an $A$-homomorphism of $A e$ onto $A v$. The kernel of $theta$ is either
  zero or contains $I$. Since $I v != 0$, the kernel is zero, and $A v ≅ A e$.
  By Theorem @th:quasi-frobenius-socle-indecomposables, $A e$ is an injective
  module; hence $A v$ is a direct summand of $V$, and the lemma is proved.
]

#definition[
  Let $A$ be a ring with minimum condition, and let $A_0$ be the direct sum of a
  full set of non-isomorphic left principal indecomposable modules of $A$. Then
  $A_0$ is called the _reduced regular module_ of $A$.
]<def:reduced-regular-module>
#idx("Reduced regular module", target: [@def:reduced-regular-module])

#theorem[
  Let $M$ be a faithful, finitely generated left module over a quasi-Frobenius
  ring $A$. Then $M$ has a direct summand $M_1$ which is isomorphic to the
  reduced regular module $A_0$ of $A$.
]<th:faithful-module-reduced-regular-summand>

#proof[
  Because $M$ is finitely generated, $M$ has a composition series so that the
  Krull-Schmidt theorem#idx("Krull-Schmidt theorem") applies to direct
  decompositions of $M$. Now let $A e_1,dots,A e_r$ be a full set of
  non-isomorphic principal indecomposable modules of $A$. Suppose that for some
  $i$, $0<=i<r$, $M$ contains a direct summand $M_i$ isomorphic to
  $A e_1 ∔ dots ∔ A e_i$.
  #footnote(numbering: _ => "*")[
    When $i=0$, it is understood that $A e_1 ∔ dots ∔ A e_i=0$.
  ]
  We show how to obtain a direct summand isomorphic to
  $A e_1 ∔ dots ∔ A e_(i+1)$. Let $M=M_i ⊕ M'_i$ where
  $M_i ≅ A e_1 ∔ dots ∔ A e_i$. Let $I$ be the #source(417)unique minimal
  subideal of $A e_(i+1)$. Because $M$ is a faithful $A$-module, either
  $I M_i != 0$ or $I M'_i != 0$. If $I M_i != 0$, then by Lemma
  @lem:socle-action-principal-indecomposable-summand, $M_i$ contains a direct
  summand isomorphic to $A e_(i+1)$, and we contradict the Krull-Schmidt theorem
  since $A e_(i+1)$ is not isomorphic to $A e_j$ for $1<=j<=i$. Therefore
  $I M'_i != 0$, and again by Lemma
  @lem:socle-action-principal-indecomposable-summand, $M'_i$ contains a direct
  summand isomorphic to $A e_(i+1)$. This summand together with $M_i$ forms a
  direct summand of $M$ isomorphic to $A e_1 ∔ dots ∔ A e_(i+1)$. This completes
  the proof of the theorem.
]

#lemma[
  Let $A$ be any ring with unity element, $N$ any left $A$-module, and consider
  the left $A$-module $M$ given by
  $ M=lmodule(A, A) ∔ N quad "(external direct sum)." $
  <eq:regular-module-external-summand>
  Then $(A,M)$ has the double centralizer property.
]<lem:regular-summand-double-centralizer>
#idx(
  "Double centralizer property",
  target: [@lem:regular-summand-double-centralizer],
)

#proof[
  Let $D_1=Hom_A lr((lmodule(A, A),lmodule(A, A)))$. Each $lambda in D_1$ may be
  extended to an element $lambda' in D=Hom_A lr((M,M))$ by letting
  $lambda'|lmodule(A, A)=lambda$, $lambda'|N=0$. This map
  $lambda mapsto lambda'$ then imbeds $D_1$ in $D$; call $E$ the image of $D_1$.
  Then surely $Hom_D lr((M,M)) subset Hom_E lr((M,M))$.

  Next let $pi$ be the projection of $M$ on $lmodule(A, A)$ defined by
  @eq:regular-module-external-summand. Then $pi in D$, so that for
  $f in Hom_D lr((M,M))$ we have
  $ f(m pi)=(f m)pi, quad m in M, $
  which shows that $f(lmodule(A, A)) subset A$. Surely $f|lmodule(A, A)$
  commutes with every element of $D_1$; but by
  @lem:regular-module-double-centralizer the pair $(A,lmodule(A, A))$ has the
  double centralizer property, and so there exists an element $a_0 in A$ such
  that $f|lmodule(A, A)=(a_0)_L$.

  For each $n in N$, define
  $ (a,n')mu_n=(0,a n), quad (a,n') in lmodule(A, A)+N. $
  We find readily that $mu_n in D$, and so the above $f$ satisfies
  $ f(m mu_n)=(f m)mu_n, quad m in M. $
  Choosing $m=(1,0) in M$, we have $f m=(a_0,0)$, and so $f(0,n)=(0,a_0 n)$.
  Therefore $f$ on $M$ is precisely $(a_0)_L$, which proves that
  $Hom_D lr((M,M)) subset A_L$. This proves the result.
]

Now we come to the double centralizer theorem.

#theorem[
  Let $M$ be a faithful, finitely generated left module over a quasi-Frobenius
  ring $A$. Then $(A,M)$ has the double centralizer property.
]<th:quasi-frobenius-double-centralizer>
#idx(
  "Double centralizer theorem",
  target: [@th:quasi-frobenius-double-centralizer],
)

#source(418)
#proof[
  By Lemmas @lem:direct-power-double-centralizer and
  @lem:regular-summand-double-centralizer, it is sufficient to prove that the
  direct sum of $M$ with itself a certain number of times contains a direct
  summand isomorphic to $lmodule(A, A)$, and this is immediate by Theorem
  @th:faithful-module-reduced-regular-summand. This completes the proof of
  Theorem @th:quasi-frobenius-double-centralizer.
]

The next theorem was proved independently by Curtis [@bib:Curtis1959] and Morita
[@bib:Morita1958a].

#theorem[
  Let $M$ be a faithful, finitely generated projective left module for a
  quasi-Frobenius ring $A$. Then $Hom_A lr((M,M))$ is quasi-Frobenius, and $M$
  is a projective finitely generated $Hom_A lr((M,M))$-module.
]<th:faithful-projective-endomorphism-quasi-frobenius>

#proof[
  We shall write the elements of $C=Hom_A lr((M,M))$ as right operators, so that
  we have
  $ (a x)c=a(x c) $
  for $a in A$, $x in M$, and $c in C$. Because $M$ is finitely generated and
  projective, $M$ is a direct summand of a finitely generated free left
  $A$-module $F$. Then $C=Hom_A lr((M,M))$ is isomorphic to $e B e$ where
  $B=Hom_A lr((F,F))$ and $e$ is the projection of $F$ upon $M$. Because $F$ is
  finitely generated, $B$ is isomorphic to a full matrix ring over $A$, and
  consequently $B$ satisfies the minimum condition for left and right ideals. By
  Theorem @th:corner-ring-minimum-condition-radical, $e B e$ and hence $C$ also
  satisfy the left and right minimum conditions (see also Exercise
  @exc:projective-module-dual-endomorphisms).

  The rest of the proof proceeds in two steps. First, we show that $M$ is a
  projective right $C$-module and then that $lmodule(C, C)$ is an injective left
  $C$-module. Because $C$ satisfies both the left and right minimum conditions,
  the fact that $C$ is quasi-Frobenius will then be a consequence of Theorem
  @th:quasi-frobenius-equivalences.

  Before proceeding with this program, we record a useful identity. Let $R$ and
  $S$ be rings, $P$ and $N$ left $R$-modules, and let $P$ be an
  $(R,S)$-bimodule. Then
  $ r(x s)=(r x)s $
  for all $r in R$, $x in P$, and $s in S$. Briefly, we may say we have the
  situation $(lmodule(R, P)_S,lmodule(R, N))$. Then $Hom_R lr((P,N))$ becomes a
  left $S$-module if we define $(s f)(x)=f(x s)$, $s in S$,
  $f in Hom_R lr((P,N))$, $x in P$. In particular, if $P=N$ and $S$ is the ring
  $Hom_R lr((P,P))$ the composition we have just defined is identical with left
  multiplication in the ring $S$. Let $e$ be an idempotent in $S$; then $P e$ is
  an $R$-direct summand of $P$, and $Hom_R lr((P e,N))$ may be viewed as a
  subgroup of $Hom_R lr((P,N))$. If $N$ happens to be an $(R,T)$-bimodule for a
  ring $T$, then $Hom_R lr((P,N))$ is #source(419)a right $T$-module, and
  $Hom_R lr((P e,N))$ is a $T$-submodule of the right $T$-module
  $Hom_R lr((P,N))$. With either interpretation, as subgroup or submodule, we
  have
  $ Hom_R lr((P e,N))=e Hom_R lr((P,N)). $
  <eq:hom-idempotent-direct-summand>

  Now we are ready to prove that $M$ is a projective right $C$-module. We begin
  by expressing the identity element $1$ in $A$ as a sum of primitive
  idempotents, $1=sum_(i=1)^r e_i$. We can also express $M$ as $sum ⊕ M_j$,
  where the $M_j$ are indecomposable $A$-direct summands of $M$. By Theorem
  @th:projective-principal-indecomposable-equivalences and the Krull-Schmidt
  theorem, each module $M_j$ is isomorphic to a principal indecomposable module
  $A e_(i(j))$ where $e_(i(j))$ is one of the idempotents selected in the
  expression $1=sum e_i$. Now we apply @eq:hom-idempotent-direct-summand (with
  $P=lmodule(R, R)$, $N=lmodule(R, M)_C$) and the easily verified facts that
  $Hom_A lr((sum ⊕ M_j,M)) ≅ sum ⊕ Hom_A lr((M_j,M))$ and $Hom_A lr((A,M)) ≅ M$
  to obtain
  $
    C=Hom_A lr((M,M)) & ≅sum_j ⊕ Hom_A lr((M_j,M)) \
                      & ≅sum_j ⊕ Hom_A lr((A e_(i(j)),M)) \
                      & =sum_j ⊕ e_(i(j)) Hom_A lr((A,M)) ≅ sum_j ⊕ e_(i(j)) M
  $
  as right $C$-modules. Since $C$ is a free right $C$-module, Theorem
  @th:projective-principal-indecomposable-equivalences implies that the
  $C$-modules $e_(i(j)) M$ are all projective. Now we use the fact that $M$ is
  faithful. By Theorem @th:faithful-module-reduced-regular-summand, every
  $A e_i$, $1<=i<=r$, is isomorphic to one of the $M_j$. Therefore every
  idempotent $e_i$, $1<=i<=r$, can be taken as an idempotent $e_(i(j))$ for
  which $A e_(i(j)) ≅ M_j$. Therefore $e_i M$ is a projective right $C$-module
  for all $i$, $1<=i<=r$, and since $M=sum_1^r ⊕ e_i M$, we conclude by Theorem
  @th:projective-direct-sum-summands that $M$ is a projective right $C$-module.
  We have shown also that $e_i M$ is isomorphic to a right ideal in $C$ for each
  $i$, and it follows that $M$ is a finitely generated $C$-module.

  As we have pointed out, in order to complete the proof of the theorem, it is
  sufficient to prove that whenever we have the situation
  $(lmodule(R, P)_S,lmodule(R, N))$ where $P$ is a projective right $S$-module
  and $N$ an injective left $R$-module, then $Hom_R lr((P,N))$ is an injective
  left $S$-module. (In our case $P=M$, $R=A$, $S=C=Hom_R lr((M,M))$, $N=M$.) The
  required result is Proposition VI.1.4 in Cartan-Eilenberg [@bib:Cartan1956].
  We shall sketch the proof. According to Definition @def:injective-module, we
  have to prove that if
  $ 0 arrow A arrow^phi B $<eq:hom-tensor-source-exact-sequence>
  is an exact sequence of left $S$-modules, then there exists an exact sequence
  of groups
  #source(420)
  $
    Hom_S lr((B,Hom_R lr((P,N)))) arrow^Phi
    Hom_S lr((A,Hom_R lr((P,N)))) arrow 0
  $
  <eq:hom-adjunction-restriction-exact-sequence>
  such that $(Phi f)(a)=f(phi a)$ for $a in A$ and
  $f in Hom_S lr((B,Hom_R lr((P,N))))$. Starting from
  @eq:hom-tensor-source-exact-sequence, we verify that, because $P$ is
  projective, we have the exact sequence
  $ 0 arrow P ⊗_S A arrow^(1 ⊗ phi) P ⊗_S B $
  <eq:projective-tensor-injection>
  where $(1 ⊗ phi)(p ⊗ a)=p ⊗ phi(a)$, $p in P$, $a in A$. Since $N$ is an
  injective left $R$-module, we obtain from @eq:projective-tensor-injection and
  Definition @def:injective-module an exact sequence
  $ Hom_R lr((P ⊗_S B,N)) arrow^Psi Hom_R lr((P ⊗_S A,N)) arrow 0 $
  <eq:injective-hom-tensor-restriction>
  where for all $T in Hom_R lr((P ⊗_S B,N))$, $p in P$, $a in A$, we have
  $(Psi T)(p ⊗ a)=T(p ⊗ phi a)$. We observe next that there exists a group
  isomorphism $lambda$ of $Hom_R lr((P ⊗_S A,N))$ onto
  $Hom_S lr((A,Hom_R lr((P,N))))$ such that, for all
  $T in Hom_R lr((P ⊗_S A,N))$, $a in A$, $p in P$, $[(lambda T)a](p)=T(p ⊗ a)$.
  Similarly there is an isomorphism $mu$ of $Hom_R lr((P ⊗_S B,N))$ onto
  $Hom_S lr((B,Hom_R lr((P,N))))$. Then it is immediate that the mapping
  $Phi=lambda Psi mu^(-1)$ gives rise to an exact sequence
  @eq:hom-adjunction-restriction-exact-sequence and has the required extension
  property. This completes the proof of Theorem
  @th:faithful-projective-endomorphism-quasi-frobenius.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Show that the algebra $A$ of matrices
  $ {mat(a, c; 0, b):a,b,c in K} $
  considered in Exercise @exc:triangular-algebra-regular-not-injective does not
  have the double centralizer property. Show also that $A$ is not a
  quasi-Frobenius ring.
]<exc:triangular-algebra-not-double-centralizer>

#exercise[
  Let $T$ be a linear transformation on a finite-dimensional vector space over a
  field, let $m(X)$ be the minimal polynomial of $T$, and let
  $p_1 lr((X))^(e_1),dots,p_r lr((X))^(e_r)$ be the elementary divisors of $T$,
  where the $p_i lr((X))$ are irreducible polynomials in $K[X]$. Prove that $V$
  is a projective $K[T]$-module if and only if for every elementary divisor
  $p_i lr((X))^(e_i)$, the polynomial
  $ frac(m(X), p_i lr((X))^(e_i)) $
  is not divisible by $p_i lr((X))$.
]<exc:polynomial-module-projectivity-elementary-divisors>

#exercise[
  Let $T$ be a linear transformation with elementary divisors $X$, $X^2$ on a
  three-dimensional vector space $V$. Show that $V$ is not a projective
  $K[T]$-module and that $Hom_(K[T]) lr((V,V))$ is not a quasi-Frobenius ring.
  [Thus the hypothesis of @th:faithful-projective-endomorphism-quasi-frobenius
  that $M$ be projective cannot be omitted. The hypothesis that $M$ be faithful
  cannot be omitted from @th:faithful-projective-endomorphism-quasi-frobenius
  either, according to an example of Rosenberg and Zelinsky
  [@bib:Rosenberg1961b].]
]<exc:nonprojective-module-endomorphism-not-quasi-frobenius>
