#import "main-defs.typ": *
#import "statements.typ": *

== Modules over Orders <sec:modules-over-orders>
#idx("Orders", "modules over", target: [@sec:modules-over-orders])
#idx("Modules", "over orders", target: [@sec:modules-over-orders])

The following definitions and notations in this section will underlie the
subsequent work of this chapter. Let $R$ be a Dedekind domain with quotient
field $K$ (see §@sec:ideals). Among the cases of particular interest to us are
the following:#footnote(numbering: _ => [†])[
  Of course, @case:order-integers and @case:order-valuation-ring are both
  special cases of @case:order-principal-ideal-domain. Also,
  @case:order-integers is a special case of @case:order-algebraic-integers.
]
#case-list(
  numbering: "(i)",
  [#case[$R=Z$, $K=Q$.]<case:order-integers>],
  [#case[$R="principal ideal domain"$, $K="quotient field of" R$.]
    <case:order-principal-ideal-domain>],
  [#case[$K="field with a discrete valuation"$, $R="ring of elements"$ of $K$
    which are integral with respect to the valuation (i.e.,
    $R="valuation ring"$).]<case:order-valuation-ring>],
  [#case[$K="algebraic number field"$, $R="ring of all algebraic integers"$ in
    $K$.]<case:order-algebraic-integers>],
)

We shall be interested in representations of a finite group $H$ by matrices with
entries in $R$. Two such representations are said to be _$R$-equivalent_ if they
can be intertwined by a matrix unimodular#footnote(
  numbering: _ => [‡],
)[
  A square matrix $bold(S)$ is _unimodular over R_ if $bold(S)$ has entries in
  $R$, and $det bold(S)="unit in" R$.
] over $R$, and _$K$-equivalent_ if they can be intertwined by a non-singular
matrix with entries in $K$. Obviously, $R$-equivalence implies $K$-equivalence
but not conversely. Among other matters, we shall consider in some detail the
relation between these two types of equivalence.
#idx("$R$-equivalent representations")
#idx("$K$-equivalent representations")
#idx("Equivalent representations")
#idx("Equivalence", "integral")
#idx("Unimodular matrix", "over $R$")

Instead of working with $R$-representations of $H$, it is often more convenient
to deal with left $R H$-modules having finite $R$-bases. Each such module
affords a set of mutually $R$-equivalent $R$-representations of $H$. As a matter
of fact, it will be useful to consider the more general case of $R H$-modules
which, as $R$-modules, are finitely generated and torsion free, but which need
not have $R$-bases. [In case @case:order-principal-ideal-domain, each such
module will necessarily have an $R$-basis.]

#source(528)Furthermore, in most of our discussion the group $H$ will play a
somewhat secondary role, with primary emphasis placed upon the group ring $R H$.
This group ring $R H$ is a subring of the group algebra $K H$; $R H$ contains
the unity element of $K H$ as well as a $K$-basis of $K H$, and further, $R H$
is a finitely generated $R$-module. This suggests the following definition:

#definition[
  Let $A$ be a finite-dimensional algebra over $K$, with a unity element $e$. An
  _$R$-order in A_ is a subset $G$ of $A$ which satisfies
  #enum(
    numbering: "(1)",
    [$G$ is a subring of $A$,],
    [$e in G$,],
    [$G$ contains a $K$-basis of $A$,],
    [$G$ is a finitely generated $R$-module.],
  )
]<def:order-in-finite-dimensional-algebra>
#idx("Order", target: [@def:order-in-finite-dimensional-algebra])
#idx(
  "$R$-order",
  "definition of",
  target: [@def:order-in-finite-dimensional-algebra],
)
Thus, $R H$ is an $R$-order in $K H$. As another example, the ring of all
algebraic integers in an algebraic number field $L$ is a $Z$-order in $L$.

(For a detailed discussion of orders in algebras, we refer the reader to Deuring
[@bib:Deuring1935] and Jacobson [@bib:Jacobson1943].

Questions concerning modules over $Z$-orders can be reformulated in terms of
matrices with integral entries. Of the vast theory of integral matrices we have
been able to include only those topics which are closely related to group
representations. An excellent survey of the theory has recently been given by
Taussky [@bib:Taussky1960], where an extensive bibliography may be found.)

(The reader who is interested mainly in integral representations of groups may
restrict himself to the special case $G=R H$ in the following. He may then omit
the part of this section from Theorem
@th:order-cohomology-annihilator-separability to formula
@eq:group-order-gaschutz-ikeda-sum, inclusive, in which we give Higman's theory
of orders in separable algebras, the main purpose of which is to obtain an
analogue of the group order $[H:1]$ in the general case. The reader should then
continue with the remaining material in this section, taking $i(G)=[H:1]$ in the
discussion and proof of Theorem @th:order-cohomology-primary-localization and
its corollaries.)

We embed $K$ in $A$ by the mapping $alpha->alpha e$, $alpha in K$; this also
embeds $R$ in $G$. Given an $A$-module $M^*$, we shall always make $M^*$ into a
$K$-module by setting $alpha m=(alpha e)m$, $alpha in K$, $m in M^*$. Since
$e m=m$, $m in M^*$, this makes $M^*$ into a vector space over $K$. Similarly, a
$G$-module $M$ becomes a torsion-free $R$-module under the above definition.
Throughout the rest of this chapter, we shall reserve the term $G$-module for
left $G$-modules which are finitely #source(529)generated and torsion free as
$R$-modules. Analogously, all $A$-modules will be assumed to be finite
dimensional over $K$.

We have shown (see §§@sec:modules-over-dedekind-domains and
@sec:introduction-integral-representations) that a $G$-module $M$ can be
embedded in the $A$-module $M^*$ where $M^*=K⊗_R M$. Then $M^*$ is a
finite-dimensional $K$-space; we have defined the $R$-rank of $M$ [denoted by
$(M:R)$] to be $(M^*:K)$. Then $(M:R)$ is just the maximal number of $R$-free
elements of $M$. The action of $A$ on $M^*$ is given by
$
  (alpha x)(beta⊗m)=alpha beta⊗x m,
  quad alpha,beta in K,x in G,m in M.
$
The embedding of $M$ in $M^*$ is given by $m->1⊗m$; we shall write $M^*=K M$ to
indicate that $M^*$ consists of all $K$-linear combinations of the elements of
$M$.

Analogously to Theorem @th:rational-representation-integral-lattice, we have

#theorem[
  Let $M^*$ be an $A$-module such that $(M^*:K)=n$. Then $M^*$ contains a
  $G$-module $M$ of $R$-rank $n$ such that $M^*=K M$.
]<th:order-stable-lattice>
#proof[
  Let $M^*=K m_1^*⊕dots⊕K m_n^*$, and define
  $ M=sum_(j=1)^n G m_j^*=lr({sum_j x_j m_j^*:x_j in G}). $
  Then
  $ G M subset sum G^2 m_j^* subset sum G m_j^*=M $
  since $G$ is a ring. Next, $M$ is a finitely generated $R$-module because $G$
  is. Further, $e in G$ implies that each $m_j^* in M$, so that $M^*=K M$, and
  @th:order-stable-lattice is proved.
]

#corollary[
  [Compare Theorem @th:principal-ideal-domain-integral-lattice]. If $R$ is a
  principal ideal ring, every $K$-representation of $G$ is $K$-equivalent to an
  $R$-representation of $G$.
]<cor:principal-order-integral-representation>
#proof[
  Any $K$-representation $bold(T)$ of $G$ can be extended to a
  $K$-representation $bold(T)^*$ of $A$, and $bold(T)^*$ is afforded by some
  $A$-module $M^*$. Then $bold(T)$ is merely the restriction of $bold(T)^*$ to
  $G$. Choose $M$ as in Theorem @th:order-stable-lattice. Since $M$ is a
  finitely generated torsion-free $R$-module and $R$ is a principal ideal ring,
  it follows that $M$ has an $R$-basis. Relative to this basis, $M$ affords an
  $R$-representation which is clearly $K$-equivalent to $bold(T)$. This proves
  the corollary.
]

If $R$ is not a principal ideal ring, $M$ need not have an $R$-basis, and the
result no longer holds. It is nevertheless possible to salvage something from
the above. Suppose $R$ is the ring of the algebraic integers in the algebraic
number field $K$, and let $h$ be its class #source(530)number. In Theorem
@th:principalizing-finite-extension we showed the existence of an extension
field $K'$, where $(K':K)≤h$, having ring of integers $R'$, with the property
that to each $R$-ideal $A$ in $K$ there corresponds an element $alpha in K'$
such that $R'A=R'alpha$. In other words, all $R'$-ideals of $K'$ which are
induced by $R$-ideals of $K$ are principal. We use this to prove a result which
has already been used in Chapter @ch:group-characters (see Exercise
@exc:irreducible-degree-modulo-center).

#corollary[
  Every $K$-representation $bold(T)$ of $G$ is $K'$-equivalent to an
  $R'$-representation of $G$.
]<cor:integral-representation-finite-extension>
#proof[
  Define $M^*$ and $M$ as in the proofs of @th:order-stable-lattice and
  @cor:principal-order-integral-representation. By
  §@sec:modules-over-dedekind-domains, there exist elements $m_1,dots,m_n in M$
  and $R$-ideals $A_1,dots,A_n$ in $K$ such that
  $ M=A_1 m_1⊕dots⊕A_n m_n. $
  Then we have
  $ M^*=K m_1⊕dots⊕K m_n. $
  Now let $M'=K'⊗_K M^*$, $A'=K'⊗_K A$, and regard $M^*$ as embedded in $M'$,
  and $A$ in $A'$. Then
  $ M'=K'm_1⊕dots⊕K'm_n. $
  If $bold(T)'$ is any $K'$-representation afforded by $M'$, then $bold(T)'|G$
  is $K'$-equivalent to $bold(T)$.

  However, from the choice of $K'$ we deduce the existence of elements
  $alpha_1,dots,alpha_n in K'$ such that $R'A_i=R'alpha_i$. Therefore
  $ R'M=R'alpha_1 m_1⊕dots⊕R'alpha_n m_n. $
  Now $R'M$ is a $G$-module having an $R'$-basis
  $lr({alpha_1 m_1,dots,alpha_n m_n})$ and so affords an $R'$-representation
  $bold(U)$ of $G$. These elements are also a $K'$-basis of $M'$, relative to
  which $M'$ affords the $K'$-representation $bold(T)'$ (say) with
  $bold(T)'|G=bold(U)$. Thus $bold(T)∼_(K') bold(U)$, and the corollary is
  proved.
]

Along these lines, there is an interesting result due to Schur. As above, we
suppose that $R=op("alg. int."){K}$, where $K$ is an algebraic number field, and
let $h="class number of" R$. Then we have

#theorem[
  If $n$ is relatively prime to $h$, every $n$th degree $K$-representation of
  $G$ is $K$-equivalent to an $R$-representation of $G$.
]<th:schur-coprime-class-number-integral-representation>
#proof[
  Any $n$th degree $K$-representation of $G$ is afforded by some $A$-module
  $M^*$ with $(M^*:K)=n$, by restriction of the operator domain from $A$ to $G$.
  The theorem will be proved if we can show that $M^*$ contains a $G$-submodule
  having a finite $R$-basis. We #source(531)already know that $M^*$ contains a
  $G$-submodule $M$ which is torsion-free and has $R$-rank $n$. By
  §@sec:modules-over-dedekind-domains, we may find elements $x_1,dots,x_n in M$
  such that
  $ M=B_1 x_1⊕dots⊕B_n x_n $
  where the $lr({B_i})$ are $R$-ideals in $K$.

  Now let $A$ be any $R$-ideal in $K$, and form $A M$; it is given by
  $ A M=A B_1 x_1⊕dots⊕A B_n x_n. $
  Then $A M$ is also a $G$-submodule of $M^*$, and we know from
  §@sec:modules-over-dedekind-domains that $A M$ will have an $R$-basis if and
  only if the ideal
  $ A B_1 dot A B_2 dots A B_n $
  is principal. The above ideal is just $A^n B_1 dots B_n$. But, since $n$ is
  relatively prime to $h$, as $A$ ranges over the representatives of all of the
  ideal classes, so does $A^n$. Hence we may choose $A$ so that
  $A^n B_1 dots B_n$ is principal, and this completes the proof of Schur's
  theorem.
]

We turn now to questions of reducibility and decomposability. A $G$-module is
_decomposable_ if it is expressible as a direct sum of two non-zero submodules;
otherwise, it is _indecomposable_. A $G$-module $M$ is _$R$-reducible_ if $M$
contains a non-zero $G$-submodule of smaller $R$-rank. An _irreducible
$G$-module_ is a non-zero $G$-module which is not $R$-reducible.
#idx("Decomposable $G$-module")
#idx("Indecomposable $G$-module")
#idx("$R$-reducible")
#idx("Reducible")
#idx("Irreducible $G$-module")

As in §@sec:introduction-integral-representations, we have

#theorem[
  Let $M$ be a $G$-module embedded in the $A$-module $M^*=K M$. Then $M$ is
  $R$-reducible if and only if $M^*$ is reducible as an $A$-module.
]<th:order-lattice-reducibility>
#proof[
  $R$-reducibility of $M$ obviously implies reducibility of $M^*$. Conversely,
  let $N^*$ be a non-zero proper $A$-submodule of $M^*$. Then $N=N^* inter M$ is
  a non-zero $G$-submodule of $M$ of smaller $R$-rank, so the theorem is
  established.
]
Note that in fact $N$ is a pure $R$-submodule of $M$. Hence if $M$ is reducible,
it contains a $G$-submodule $N$ such that $0<(N:R)<(M:R)$, and such that $N$ is
a pure $R$-submodule of $M$. We may refer to $N$ as an $R$-pure $G$-submodule of
$M$, for brevity.

The analogues of $Z$-composition series and factors present no difficulties, and
we shall assume that we know what are meant by $R$-composition series and
$R$-composition factors of a $G$-module $M$. As before, the $R$-composition
factors are not uniquely determined #source(532)by $M$, although the analogue of
Theorem @th:multiplicity-free-integral-composition-uniqueness is still valid.

We turn next to the concept of binding functions and shall merely outline the
results, the proofs of which are entirely analogous to those given in
§@sec:introduction-integral-representations. A _binding function_ for the pair
$M_1,M_2$ of $G$-modules is an $R$-homomorphism $F:G->op("Hom")_R lr((M_2,M_1))$
satisfying
$
  F_(g h) lr((m))=g F_h lr((m))+F_g lr((h m)),
  quad g,h in G,m in M_2.
$
<eq:order-binding-function-cocycle>
#idx("Binding function", target: [@eq:order-binding-function-cocycle])
The set of all binding functions for the pair $M_1,M_2$ forms an additive group
$B(M_1,M_2)$ which may be made into an $R$-module in a natural way. Since
$M_1,M_2$ and $G$ are all finitely generated as $R$-modules, so also is
$B(M_1,M_2)$. Clearly, $B(M_1,M_2)$ is $R$-torsion-free.

An _inner binding function_ for $M_1,M_2$ is one of the form
$ F_g lr((m))=g D m-D g m, quad m in M_2,g in G. $
<eq:order-inner-binding-function>
#idx("Inner binding function", target: [@eq:order-inner-binding-function])
for some $D in op("Hom")_R lr((M_2,M_1))$. The set of all inner binding
functions forms an $R$-submodule $B'(M_1,M_2)$ of $B(M_1,M_2)$, and we define
$ C(M_1,M_2)=B(M_1,M_2)\/B'(M_1,M_2). $
Each $F in B$ maps onto a coset $[F]=F+B' in C$.

Given any $F in B(M_1,M_2)$, we can define a $G$-module $M$ denoted by
$(M_1,M_2;F)$, as follows:
$ M=lr({(m_1,m_2):m_1 in M_1,m_2 in M_2}) $
where addition is performed componentwise and where
$
  g(m_1,m_2)=(g m_1+F_g lr((m_2)),g m_2),
  quad g in G,m_1 in M_1,m_2 in M_2.
$
<eq:order-binding-function-extension>
If $F$ and $F'$ are elements of $B(M_1,M_2)$ which differ by an inner binding
function (or in other words, $[F]=[F']$), then we have
$(M_1,M_2;F)≅(M_1,M_2;F')$.

On the other hand, if $M$ is any $G$-module having a $G$-submodule $N$ which is
an $R$-direct summand of $M$, then there exists a binding function
$F in B(N,M\/N)$ such that
$ M≅(N,M\/N;F). $
The binding function $F$ need not be uniquely determined by the pair $M,N$, but
its image $[F]$ in $C(N,M\/N)$ is uniquely determined.

In the special case where $G=R H$ is the group ring of a finite group $H$, we
have as in Theorem @th:binding-function-group-order-annihilation, the basic
result

#theorem[
  If $M_1,M_2$ are any pair of $R H$-modules, then
  $ [H:1] dot B(M_1,M_2) subset B'(M_1,M_2). $
]<th:group-order-annihilates-order-binding-classes>
We omit the proof, which is an obvious generalization of that #source(533)of
Theorem @th:binding-function-group-order-annihilation.

We cannot proceed much further with the general case where $G$ is an $R$-order
in an algebra $A$, without having a generalization of the preceding theorem. It
will be necessary to impose a further restriction on $A$ in order to achieve
this. We devote much of the remainder of this section to this topic. Let $T$ be
a $(G,G)$-bimodule, and define (compare with
§@sec:the-wedderburn-malcev-theorem)
$
  B(T)=lr(
    {F in op("Hom")_R lr((G,T)):F_(g h)=g F_h+F_g h,
      g,h in G}
  ).
$
Then $B(T)$ is an $R$-module whose elements are called _1-cocycles_. Let $B'(T)$
consist of all maps $F in op("Hom")_R lr((G,T))$ for each of which there exists
an element $t in T$ such that
$ F_g=g t-t g, quad g in G. $
Then $B'(T)$ is an $R$-submodule of $B(T)$ whose elements are called
_1-coboundaries_. The _1-cohomology group_ $C(T)$ is then defined by
$ C(T)=B(T)\/B'(T) $
and is again an $R$-module. Since we assume that $T$ is finitely generated as
$R$-module, so also are $B(T)$, $B'(T)$, and $C(T)$.
#idx("Cocycles", "definition of")
#idx("Coboundaries", "definition of")
#idx("Cohomology group", "definition of")

\[When we considered binding functions of a pair $M_1,M_2$ of $G$-modules, we
had in fact introduced the above ideas in a special case. For let
$ T=op("Hom")_R lr((M_2,M_1)), $
and turn $T$ into a $(G,G)$-bimodule by defining, for $g in G$ and $t in T$,
$ (g t)m_2=g(t m_2), quad (t g)m_2=t(g m_2), quad m_2 in M_2. $
We then have $B(M_1,M_2)=B(T)$, $B'(M_1,M_2)=B'(T)$, and $C(M_1,M_2)=C(T)$.\]

Now define the annihilator ideal $op("ann") C(T)$ as
$ op("ann") C(T)=lr({alpha in R:alpha dot C(T)=0}). $
Then $op("ann") C(T)$ is an ideal in $R$. The extreme cases where
$op("ann") C(T)=(0)$ or $R$ are both possible.

We now define
$ i(G)=inter.big_T op("ann") C(T), $
where $T$ ranges over all $(G,G)$-bimodules. Then $i(G)$ is also an ideal in
$R$. In the special case where $G=R H$, we have by Theorem
@th:group-order-annihilates-order-binding-classes the result that #source(534)$
  i(G) supset [H:1]R,
$
and so $i(G)≠(0)$. In the general case, the ideal $i(G)$ will play the role of
the group order (more precisely, of the ideal $[H:1]R$ generated by the group
order). We shall prove the following basic result of D. G. Higman
[@bib:Higman1955b]:

#theorem[
  $i(G)≠0$ if and only if $A$ is a separable algebra over $K$.
]<th:order-cohomology-annihilator-separability>
#proof[
  #case-list(
    numbering: "Step 1.",
    [#case[
      We begin by introducing a specific 1-cocycle $F$ of a specific
      $(G,G)$-bimodule $P$, with the property that
      $ i(G)=lr({alpha in R:alpha F in B'(P)}). $
      Form the tensor product $G⊗_R G$, which is easily seen to be finitely
      generated and torsion free as $R$-module, using the results of
      §§@sec:tensor-products and @sec:modules-over-dedekind-domains. We may view
      $G⊗_R G$ as a $(G,G)$-bimodule in an obvious way.

      Now let $P$ be the $R$-submodule of $G⊗_R G$ generated by the elements
      $ lr({x⊗y-x y⊗e:x,y in G}) $
      where $e$ is the unity element of $A$ (and of $G$). Then $P$ is also a
      finitely generated torsion-free $R$-module which is a $(G,G)$-bimodule.
      Define $F in op("Hom")_R lr((G,P))$ by
      $ F(g)=e⊗g-g⊗e, quad g in G. $
      It is easily verified that $F in B(P)$.

      Define
      $ lambda(F)=lr({alpha in R:alpha F in B'(P)}), $
      so that an element $alpha$ in $R$ lies in $lambda(F)$ if and only if there
      exists an element $p in P$ such that
      $ alpha F(g)=g p-p g, quad g in G, $
      or equivalently,
      $ alpha(e⊗g-g⊗e)=g p-p g, quad g in G. $
      <eq:universal-order-cocycle-coboundary>
    ]<case:order-annihilator-step-1>],
    [#case[
      We shall now show that $lambda(F)=i(G)$. Since
      $i(G) dot B(P) subset B'(P)$, the inclusion $i(G) subset lambda(F)$ is
      obvious.

      Suppose now that $alpha in lambda(F)$, and let $T$ be any $(G,G)$-bimodule
      and $f$ any element of $B(T)$. If we can prove that $alpha f in B'(T)$,
      this will show that $lambda(F) subset i(G)$, and
      @case:order-annihilator-step-2 will be proved. Since $alpha in lambda(F)$,
      equation @eq:universal-order-cocycle-coboundary holds for some $p in P$.

      #source(535)Since $f$ is an element of $B(T)$, we know that
      $f in op("Hom")_R lr((G,T))$ and that
      $ f(g h)=g f(h)+f(g)h, quad g,h in G. $
      <eq:order-one-cocycle-identity>
      Now define $mu:G times G->T$ by means of
      $ mu(x, y)=x f(y), quad x,y in G. $
      Then $mu$ is a balanced map (of $R$-modules), and so by
      §@sec:tensor-products there exists a unique $R$-homomorphism
      $eta:G⊗_R G->T$ such that
      $ eta(x⊗y)=x f(y), quad x,y in G. $
      Set $theta=eta|P$, so that $theta in op("Hom")_R lr((P,T))$. We have then
      $ (theta F)(g)=theta(F(g))=theta(e⊗g-g⊗e)=f(g)-g f(e), quad g in G. $
      But from @eq:order-one-cocycle-identity we conclude that $f(e)=0$, and
      thus $f=theta F$. Therefore for $g in G$,
      $ (alpha f)(g)=theta(alpha F)(g)=theta(g p-p g)=theta(g p)-theta(p g). $
      However, one easily checks that $theta(g p)=g theta(p)$, and
      $theta(p g)=theta(p)g$, since $p$ is an $R$-linear combination of elements
      of the form $x⊗y-x y⊗e$. Thus
      $ (alpha f)(g)=g theta(p)-theta(p)g, quad g in G, $
      which proves that $alpha f in B'(T)$. This completes the proof of
      @case:order-annihilator-step-2.
    ]<case:order-annihilator-step-2>],
    [#case[
      Passing from $G$ to $A$, we let $i(A)$ be the intersection of the
      annihilators of the 1-cohomology groups of all $(A,A)$-bimodules. Let
      $P^*$ be the $K$-submodule of $A⊗_K A$ generated by the elements
      $lr({x⊗y-x y⊗e:x,y in A})$, and make $P^*$ into an $(A,A)$-bimodule.
      Define $F^* in B(P^*)$ by
      $ F^*(x)=e⊗x-x⊗e, quad x in A, $
      Then the previous step, with $R$ replaced by $K$, $G$ by $A$, $P$ by
      $P^*$, and $F$ by $F^*$, shows that
      $ i(A)=lr({alpha in K:alpha F^* in B'(P^*)}). $
      We shall now show that
      $ i(A)=K dot i(G). $<eq:order-cohomology-annihilator-field-extension>
      Since each side is an ideal of $K$, each side is either $(0)$ or $K$. If
      $i(G)≠0$, let $alpha$ be a non-zero element in $i(G)$. Then
      $alpha F in B'(P)$, whence obviously $alpha F^* in B'(P^*)$, and so
      $alpha in i(A)$. Thus if $i(G)≠0$ then also $i(A)≠0$. Conversely, suppose
      that $alpha in i(A)$, $alpha≠0$. Then #source(536)there exists an element
      $p^* in P^*$ such that
      $ alpha F^*(g)=g p^*-p^* g, quad g in G. $
      Choose $delta in R$, $delta≠0$, such that $delta p^* in P$ and also
      $delta alpha in R$. Then
      $ delta alpha F^*(g)=g(delta p^*)-(delta p^*)g, quad g in G, $
      proving that $delta alpha in i(G)$, and so $i(G)≠0$.

      _Remark._ Let $S$ be a finite set of distinct prime ideals of $R$, and let
      $R_S$ be the set of all elements of $K$ which are integral at each prime
      ideal $P in S$ [see the discussion following Theorem
      @th:prime-valuation-ring-ideals]. Then the above reasoning also
      establishes that
      $ i(R_S G)=R_S dot i(G). $<eq:order-cohomology-annihilator-localization>
    ]<case:order-annihilator-step-3>],
    [#case[
      Suppose, for the moment, that $G$ has an $R$-basis $lr({g_1,dots,g_n})$.
      We show that $alpha in i(G)$ if and only if there exist elements
      $lr({g_1^*,dots,g_n^*})$ of $G$ such that $alpha=sum_(i=1)^n g_i^* g_i$,
      and such that for $g in G$,
      $
        g_i g=sum alpha_(i j)g_j, quad alpha_(i j) in R, quad
        "implies" quad g g_i^*=sum alpha_(j i)g_j^*.
      $
      For we know that $alpha in i(G)$ if and only if
      @eq:universal-order-cocycle-coboundary holds for some $p in P$. We rewrite
      @eq:universal-order-cocycle-coboundary as
      $ g(p+e⊗alpha e)=(p+e⊗alpha e)g, quad g in G. $
      <eq:order-centralizing-separability-tensor>
      Since $lr({g_1,dots,g_n})$ is an $R$-basis of $G$, we may write
      $ p+e⊗alpha e=sum_(i=1)^n g_i^*⊗g_i. $
      <eq:order-separability-tensor-coordinates>
      Condition @eq:order-centralizing-separability-tensor then becomes
      $ sum g g_i^*⊗g_i=sum g_i^*⊗g_i g, quad g in G. $
      <eq:order-separability-tensor-invariance>
      Set $g_i g=sum alpha_(i j)g_j$, $alpha_(i j) in R$. Then
      @eq:order-separability-tensor-invariance yields
      $ sum g g_i^*⊗g_i=sum_j lr((sum_i g_i^* alpha_(i j)))⊗g_j. $
      However, $G⊗G=G⊗g_1⊕dots⊕G⊗g_n$, so we must have
      $ g g_j^*=sum_i alpha_(i j)g_i^*. $
      Next, the map $tau:G times G->G$ given by $tau(x, y)=x y$ is balanced
      (relative to $R$). Hence there exists a unique $R$-homomorphism
      $mu:G⊗G->G$ given by
      $ mu lr((sum x_i⊗y_i))=sum x_i y_i. $

      #source(537)Since every element of $P$ is an $R$-linear combination of
      expressions of the form $x⊗y-x y⊗e$, certainly $mu(P)=0$. Conversely,
      $mu lr((sum x_i⊗y_i))=0$ implies
      $ sum x_i⊗y_i=sum (x_i⊗y_i-x_i y_i⊗e) in P. $
      Hence $P$ is the kernel of $mu$.

      Now apply $mu$ to both sides of @eq:order-separability-tensor-coordinates.
      Then
      $ alpha=alpha e=sum_(i=1)^n g_i^* g_i. $
      All steps are reversible, and the assertion made at the beginning of the
      step is proved.
    ]<case:order-annihilator-step-4>],
    [#case[
      Since $A$ has a $K$-basis $lr({a_1,dots,a_n})$ (say), we have (by
      @case:order-annihilator-step-4) $alpha in i(A)$ if and only if there exist
      elements $lr({a_1^*,dots,a_n^*})$ in $A$ such that $alpha=sum a_i^* a_i$,
      and such that for $a in A$,
      $
        a_i a=sum alpha_(i j)a_j, quad alpha_(i j) in K, quad
        "implies" quad a a_i^*=sum alpha_(j i)a_j^*.
      $
      By Theorem @th:higman-separable-algebra-criterion we then conclude that
      $i(A)≠(0)$ if and only if $A$ is separable over $K$. From
      @eq:order-cohomology-annihilator-field-extension, we now deduce that
      $i(G)≠(0)$ if and only if $A$ is separable over $K$. This completes the
      proof of Higman's theorem.
    ]<case:order-annihilator-step-5>],
  )
]

Let us make a closer study of the ideal $i(G)$, assuming to start with that $A$
is a Frobenius algebra over $K$, having an invariant non-degenerate bilinear
form $f$. We seek to characterize $i(G)$ in terms of $f$. We define the _inverse
different_
$ I(G)=lr({a in A:f(G,a) subset R}), $
#idx("Inverse different", "definition of")
which is clearly an $R$-module. Let us write
$ G=R g_1+dots+R g_n, quad g_i in G, $
which is possible since $G$ is a finitely generated $R$-module. Then the map
$I(G)->R ∔ dots ∔ R$ ($n$ summands) given by
$ a in I(G)->(f(g_1,a),dots,f(g_n,a)). $
is an $R$-isomorphism (since $f$ is non-degenerate), and hence $I(G)$ is also a
finitely generated $R$-module. The above argument also shows that for each
$b in A$, there exists a non-zero $alpha in R$ such that $alpha b in I(G)$.
Hence we have
$ K dot I(G)=A. $
Define $I(K G)$ as above, replacing $G$ by $K G$ and $R$ by $K$. Also, let $S$
denote a finite set of prime ideals in $R$, and define $I(R_S G)$ by #source(
  538,
)replacing $G$ by $R_S G$, $R$ by $R_S$ in the above. We have shown that
$I(K G)=K dot I(G)$. We now prove that
$ I(R_S G)=R_S dot I(G). $
The inclusion $R_S dot I(G) subset I(R_S G)$ is obvious. Conversely, let
$a in I(R_S G)$. Then $f(R_S G,a) subset R_S$ implies $f(G,a) subset R_S$,
whence $f(g_i,a) in R_S$ for $1≤i≤n$. We may therefore choose a unit
$alpha in R_S$ such that $f(g_i,alpha a) in R$, $1≤i≤n$. But then
$alpha a in I(G)$, whence $a in alpha^(-1)I(G) subset R_S I(G)$.

Next define the _different_
$ D(G)=lr({x in A:I(G) dot x subset G}). $
As above, one easily verifies that $D(G)$ is a finitely generated $R$-module and
that
$ D(K G)=K dot D(G)=A, quad D(R_S G)=R_S D(G). $
Let $c:A->C$ be the Gaschütz-Ikeda operator#footnote(
  numbering: _ => [#sym.ast.op],
)[
  See @eq:gaschutz-ikeda-center-ideal and the formula preceding it.
] associated with the form $f$, where $C$ is the center of $A$. In Theorem
@th:higman-separable-algebra-criterion we saw that $A$ was separable over $K$ if
and only if $c(A)=C$. We now prove:

#theorem[
  $i(G)=c(D(G)) inter R$.
]<th:order-annihilator-different-formula>
#proof[
  #case-list(
    numbering: "Step 1.",
    [#case[
      We show that $c(D(G)) inter R≠(0)$ if and only if $A$ is separable. We
      have
      $ K(c(D(G)) inter R)=c(D(K G)) inter K=c(A) inter K. $
      If $A$ is separable, then $c(A) inter K=C inter K=K≠(0)$. Conversely, if
      $c(A) inter K≠(0)$, then $e in c(A)$; since $c(A)$ is an ideal in $C$,
      this shows $c(A)=C$, and so $A$ is separable.
    ]<case:order-different-step-1>],
    [#case[
      For the remainder of the proof we may assume $A$ separable over $K$.
      Suppose, in this step, that $G$ has an $R$-basis $lr({g_1,dots,g_n})$.
      These elements also form a $K$-basis for $A$, so there exist elements
      $lr({overline(g)_1,dots,overline(g)_n})$ of $A$ such that
      $f(g_i,overline(g)_j)=delta_(i j)$, $1≤i,j≤n$. Then obviously
      $
        I(G)=R overline(g)_1⊕dots⊕R overline(g)_n, \
        D(G)=lr({x in A:overline(g)_j x in G "for" 1≤j≤n}), \
        c(D(G))=lr({sum overline(g)_i x g_i:x in D(G)}).
      $
      Hence if $alpha in c(D(G))$, we may write $alpha=sum g_i^* g_i$, where
      $g_i^*=overline(g)_i x$ #source(539)for some $x$, and we note that
      $
        g_i g=sum alpha_(i j)g_j, quad alpha_(i j) in K quad
        "implies" quad g g_i^*=sum alpha_(j i)g_j^*.
      $
      <eq:order-different-dual-intertwining>
      If also $alpha in R$, @case:order-annihilator-step-4 of the proof of
      Theorem @th:order-cohomology-annihilator-separability implies that
      $alpha in i(G)$. Hence
      $ c(D(G)) inter R subset i(G). $
    ]<case:order-different-step-2>],
    [#case[
      Keeping the hypotheses of @case:order-different-step-2, suppose that
      $alpha in i(G)$, and write $alpha=sum g_i^* g_i$ for some elements
      $lr({g_1^*,dots,g_n^*})$ of $G$ satisfying
      @eq:order-different-dual-intertwining. Define
      $tau in op("Hom")_K lr((A,A))$ by $tau(overline(g)_i)=g_i^*$. For
      $x in G$, we have
      $
        g_j x=sum xi_(j k)g_k quad "implies" quad
        x overline(g)_j=sum xi_(k j)overline(g)_k,
        quad xi_(j k) in K,
      $
      so that
      $
        tau(x overline(g)_j)=sum xi_(k j)g_k^*=x g_j^*
        =x tau(overline(g)_j).
      $
      Hence $tau(x a)=x tau(a)$ for all $x,a in A$, and in particular
      $ tau(x)=x tau(e)=x b, quad "where" b=tau(e). $
      Therefore, $g_j^*=overline(g)_j b$, $1≤j≤n$. Since each $g_j^* in G$, we
      see that $b in D(G)$. Then
      $ alpha=sum g_j^* g_j=sum overline(g)_j b g_j in c(D(G)). $
      Hence $i(G) subset c(D(G)) inter R$. Combining the results of
      @case:order-different-step-2 and @case:order-different-step-3, we have
      thus established the validity of the theorem for the case where $G$ has an
      $R$-basis.
    ]<case:order-different-step-3>],
    [#case[
      Assume still that $A$ is separable over $K$, but drop the hypothesis that
      $G$ has an $R$-basis. Since $A$ is separable, both $i(G)$ and
      $c(D(G)) inter R$ are non-zero ideals in $R$. Let $S$ be the set of all
      prime ideals occurring to a positive power in either of these ideals.
      Since $R_S$ is a principal ideal ring, $R_S G$ has an $R_S$-basis. Hence,
      by the results of the previous steps,
      $ i(R_S G)=c(D(R_S G)) inter R_S. $
      Therefore
      $
        R_S dot i(G) & =i(R_S G)=c(D(R_S G)) inter R_S \
                     & =R_S lr({c(D(G)) inter R}).
      $
      By the discussion in §@sec:valuations-p-adic-numbers, this implies
      $ i(G)=c(D(G)) inter R, $
      and the theorem is proved.
    ]<case:order-different-step-4>],
  )
]

Let us apply this theorem to the case where $G=R H$, $A=K H$, #source(540)and
$char K ∤ [H:1]$. Then $A$ is certainly separable over $K$, and $A$ is a
Frobenius algebra with bilinear form $f:A times A->K$ defined by
$ f(g,h)=cases(0 quad g h≠1, 1 quad g h=1.). $
Let $H=lr({h_1,dots,h_n})$ where $n=[H:1]$. Then $lr({h_1,dots,h_n})$ is an
$R$-basis for $G$, and we have
$ f(h_i,h_j^(-1))=delta_(i j), quad 1≤i,j≤n. $
Hence $I(G)=R h_1^(-1)⊕dots⊕R h_n^(-1)=G$, and thence also $D(G)=G$. Therefore
$ i(G)=c(G) inter R. $
However, the elements of $c(G)$ are of the form
$ sum_i h_i^(-1)x h_i $<eq:group-order-gaschutz-ikeda-sum>
where $x in G$. The constant term in @eq:group-order-gaschutz-ikeda-sum is just
$sum h_i^(-1)alpha h_i$, where $alpha$ is the constant term in $x$. Therefore
$ i(G)=c(G) inter R=[H:1]R, $
as we promised at the beginning of the discussion.

To conclude this section, we shall obtain the decomposition of the 1-cohomology
group $C(T)$ of a $(G,G)$-bimodule $T$ into its $P$-primary components, where
$P$ ranges over the prime ideal divisors of $i(G)$. We assume for this
discussion that $i(G)≠0$, which is equivalent to the hypothesis that $K G$ is a
separable algebra over $K$. Since $i(G) dot C(T)=0$, we see that $C(T)$ is a
torsion module (as $R$-module). We also know that $C(T)$ is a finitely generated
$R$-module.

Define the _$P$-primary part_ of $C(T)$ as
$ C_P lr((T))=lr({[F] in C(T):P^a [F]=0}) $
where $P^a$ is the power of $P$ occurring in $i(G)$. Then clearly
$ C(T)=sum_(P divides i(G))⊕C_P lr((T)). $
<eq:order-cohomology-primary-decomposition>
Let $R_P$ be the ring of $P$-integral elements of $K$. We shall prove that
$ C_P lr((T))≅C(R_P T) $<eq:order-cohomology-primary-localization>
for each $P$ dividing $i(G)$. Each $F in B(T)$ is an $R$-homomorphism of $G$
into $T$, and hence can be extended to an $R_P$-homomorphism of #source(
  541,
)$R_P G$ into $R_P T$. We say briefly that we have extended $F$ to an element of
$B(R_P T)$, and this gives an embedding of $B(T)$ in $B(R_P T)$. This embedding
takes $B'(T)$ into $B'(R_P T)$, and so induces a map of $C(T)$ into $C(R_P T)$.
This map surely gives an $R$-homomorphism of $C_P lr((T))$ into $C(R_P T)$, and
we assert that this is the desired isomorphism
@eq:order-cohomology-primary-localization.

To begin with, we shall show that the map is "onto." Let $f in B(R_P T)$ be
arbitrary. Choose $pi in P$ such that $pi ∉ P^2$. Then $i(R_P G)=P^a$, and so
$pi^a f in B'(R_P T)$. Consequently, there exists an element $u in R_P T$ such
that
$ pi^a f(g)=g u-u g, quad g in G. $
<eq:order-local-cocycle-coboundary>
Choose $beta in R$ such that $beta≡1$ $(mod P^a)$ and also $beta u in T$. Then
$[(beta-1)f]=0$ by @eq:order-local-cocycle-coboundary, so $[beta f]=[f]$.
Replacing $f$ by $beta f$ does not change the class $[f]$, and so we may assume
hereafter that the element $u$ occurring in @eq:order-local-cocycle-coboundary
lies in $T$.

Now choose $xi in R$ such that $xi≡1$ $(mod P^(2a))$ and such that $xi\/pi^a$ is
integral at all primes except $P$. Set
$ F(g)=xi pi^(-a)(g u-u g), quad g in G. $
At $P$, we have $F(g)≡f(g)$ $(mod R_P T)$, whence $F(g) in R_P T$ for each
$g in G$. At all other primes $P'≠P$, surely $F(g) in R_(P')T$. Thus $F(g) in T$
for all $g in G$, which implies that $F in B(T)$. Furthermore,
$ pi^a lr((f(g)-F(g)))=(1-xi)(g u-u g), quad g in G, $
so that $pi^a lr((f-F)) in pi^(2a)B(R_P T)$. This shows that
$(f-F) in pi^a B(R_P T) subset B'(R_P T)$, and so $[F]=[f]$ in $C(R_P T)$, which
proves that $C_P lr((T))$ maps onto $C(R_P T)$.

To show that the above defined map of $C_P lr((T))$ onto $C(R_P T)$ is an
isomorphism, let $f in B(T)$ be such that $P^a [f]=0$, and suppose $[f]=0$ in
$C(R_P T)$. Then choose $u in R_P T$ so that
$ f(g)=g u-u g, quad g in G. $
Let $beta in R$ be chosen such that $beta≡1$ $(mod P^a)$, $beta u in T$. Then
$beta f in B'(T)$, $pi^a f in B'(T)$, whence also $f in B'(T)$. Thus $[f]=0$ in
$C(R_P T)$ if and only if $[f]=0$ in $C_P lr((T))$.

We have therefore proved

#theorem[
  (de Leeuw [@bib:DeLeeuwUndated], Reiner [@bib:Reiner1959]; see also Nunke
  [@bib:Nunke1959]). For each $(G,G)$-bimodule $T$ we have
  $ C(T)≅sum_(P divides i(G))⊕C(R_P T). $
]<th:order-cohomology-primary-localization>
#idx(
  "de Leeuw-Reiner theorem",
  target: [@th:order-cohomology-primary-localization],
)

#source(542)_Remark._ In the above summation, it suffices to let $P$ range over
all divisors of the annihilator ideal $op("ann") C(T)$.

An obvious deduction from the preceding proof is

#corollary[
  Let $F$ and $F' in B(T)$ be such that
  $ F_g≡F'_g quad (mod i(G)T) quad "for all" g in G. $
  Then $[F]=[F']$ in $C(T)$.
]<cor:order-congruent-cocycles-cohomologous>
Suppose now that $M$ and $N$ are a pair of $G$-modules, and set
$T=op("Hom")_R lr((M,N))$. As before we may make $T$ into a $(G,G)$-bimodule,
and the elements of $B(T)$ are then called binding functions for the pair $N,M$.
For this special case, we write $B(N,M)$ instead of $B(T)$, with corresponding
notation for $B'$ and $C$.

For $P$ a prime ideal in $R$, it is easily verified that
$
  R_P dot op("Hom")_R lr((M,N))
  =op("Hom")_(R_P) lr((R_P M,R_P N)),
$
from which we conclude that
$ C(R_P T)=C(R_P N,R_P M). $
Therefore we have [as a consequence of Theorem
@th:order-cohomology-primary-localization]
$ C(N,M)≅sum_(P divides i(G))⊕C(R_P N,R_P M). $
<eq:order-binding-cohomology-localization>
We shall use this result repeatedly. In particular, let $F in B(N,M)$, and form
the module $(N,M;F)$. Then we have $(N,M;F)≅N ∔ M$ if for each $P$ dividing
$i(G)$, $[F]=0$ in $C(R_P N,R_P M)$.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Carry out the proof of the analogue of Theorem
  @th:multiplicity-free-integral-composition-uniqueness for the case in which
  $M^*$ has exactly two composition factors.
]<exc:order-two-distinct-composition-factors>
#exercise[
  Show by example that if $M_1,M_2$ are $G$-modules, and $E,F in B(M_1,M_2)$,
  then $(M_1,M_2;E)≅(M_1,M_2;F)$ need not imply that $E-F in B'(M_1,M_2)$.
]<exc:isomorphic-extensions-distinct-binding-classes>
#exercise[
  Give the details of the proof of Theorem
  @th:group-order-annihilates-order-binding-classes.
]<exc:group-order-annihilates-binding-classes-proof>
#exercise[
  Let $P$ be a prime ideal in $R$, and define $R_P$ to be the ring of
  $P$-integral elements of $K$. If $P$ occurs with exponent $m$ in $i(G)$, and
  if $M_1,M_2$ are $G$-modules, prove that
  $ P^m dot B(R_P M_1,R_P M_2) subset B'(R_P M_1,R_P M_2). $
]<exc:local-binding-annihilator-prime-power>
#exercise[
  Let $G=Z H$, $A=Q H$, where $H$ is a cyclic group of prime order $p$. Let
  $M_2$ be an ideal in the ring of integers of $Q(root(p, 1))$, and turn $M_2$
  into a $G$-module as in §@sec:the-cyclic-group-of-prime-order. Let $M_1=Z$ be
  a $G$-module on which $H$ acts trivially. Discuss $B(M_1,M_2)$, $B'(M_1,M_2)$,
  and prove that $C(M_1,M_2)$ is a group with $p$ elements.
]<exc:cyclic-prime-binding-cohomology>
#source(543)#exercise[
  Give the details of the proof that $i(R_S G)=R_S dot i(G)$.
]<exc:order-annihilator-localization-proof>
#exercise[
  Verify that $D(G)$ is a finitely generated $R$-module and that
  $D(R_S G)=R_S D(G)$.
]<exc:order-different-finiteness-localization>
