#import "main-defs.typ": *
#import "statements.typ": *
#import "diagrams/08-56-projective-modules.typ": projective-lifting

== Projective Modules <sec:projective-modules>

Not every indecomposable left module for a ring with minimum condition is a
principal indecomposable module. In this section we shall give a useful
characterization of modules which are direct sums of principal indecomposable
modules. We require first a few preliminary remarks.

Let ${M_i}$ be a family, not necessarily finite, of submodules of a left
$A$-module $M$. We recall from Chapter @ch:representations-and-modules, §
@sec:modules, that $M$ is said to be the _direct sum_ of the submodules ${M_i}$
if
#enum(
  numbering: "(a)",
  [$sum M_i=M$ and],
  [#source(393)every element of $M$ can be expressed uniquely as a finite sum of
    elements belonging to distinct submodules $M_i$.],
)
A module $M$ is called a _free_ left $A$-module if $M$ is a direct sum of a
family of submodules ${M_i}$ each of which is $A$-isomorphic to $lmodule(A, A)$.

A subset $X$ of a module $M$ is called a _set of generators_#idx(
  "Generators, set of",
)#idx("Set of generators") of $M$ if every element of $M$ can be expressed in
the form $sum a_i x_i$ with coefficients $a_i$ in $A$ and $x_i$ in $X$. The
module $M$ is said to be _finitely generated_#idx("Finitely generated module")
if $M$ has a finite set of generators. A set of generators $X$ of $M$ is called
a _basis_#idx("Basis") of $M$ if the expressions $sum a_i x_i$ are unique, i.e.,
$sum a_i x_i=sum b_i x_i$ implies $a_i=b_i$ for all $i$. It is easily checked
that a left $A$-module is free if and only if it has a basis.

A _sequence_ of $A$-modules
$ M_1 arrow^(theta_1) M_2 arrow^(theta_2) M_3 arrow dots $
<eq:module-homomorphism-sequence>
#idx("Sequence", "exact", target: [@eq:module-homomorphism-sequence])
consists of an ordered family of $A$-modules $M_1,M_2,dots$, with
$A$-homomorphisms $theta_1:M_1 arrow M_2$, $theta_2:M_2 arrow M_3$, etc. For
$i>1$, we say that the sequence is _exact at_ $M_i$ if the image
$theta_(i-1) lr((M_(i-1)))$ coincides with the kernel of $theta_i$. Thus the
sequence
$ 0 arrow L arrow^lambda M $
is exact at $L$ if and only if $lambda$ is an isomorphism of $L$ into $M$.
Likewise the sequence
$ M arrow^mu N arrow 0 $
is exact at $N$ if and only if $mu$ maps $M$ onto $N$.

The sequence @eq:module-homomorphism-sequence is said to be _exact_ if it is
exact at each $M_i$, $i=2,3,dots$. In particular, suppose we have an exact
sequence
$ 0 arrow L arrow^lambda M arrow^mu N arrow 0, $
<eq:short-exact-module-sequence>
#idx("Exact sequence", target: [@eq:short-exact-module-sequence])
#idx("Extension", target: [@eq:short-exact-module-sequence])
and set $L'=lambda(L)$. Then $L' ≅ L$, and $L'$ is the kernel of $mu$, so that
$ M slash L' ≅ N. $
In accordance with the terminology of § @sec:semidirect-products, whenever we
have an exact sequence @eq:short-exact-module-sequence we shall call $M$ an
_extension_ of $N$ by $L$. We shall say that $M$ is a _split extension_ and
#idx("Split extension")
that the sequence @eq:short-exact-module-sequence _splits_, provided that $L'$
is a direct summand of $M$.

#claim[
  The exact sequence @eq:short-exact-module-sequence splits if and only if there
  exists a homomorphism $nu:N arrow M$ such that $mu nu=1$ on $N$.
]<prop:split-exact-sequence-section>

For the proof see the discussion following Definition @def:group-extension.

#source(394)
#definition[
  A left $A$-module $M$ is called a _projective_ $A$-module if every exact
  sequence
  $ 0 arrow P arrow N arrow M arrow 0 $
  splits.
]<def:projective-module>
#idx("Projective module", target: [@def:projective-module])
#idx("Modules", "projective", target: [@sec:projective-modules])

Because of what has been said, an $A$-module $M$ is projective if and only if
$ M ≅ N slash P $
implies that $P$ is a direct summand of $N$, for all $A$-modules $N$ and $P$.

#theorem[
  Let $M=M_1 ⊕ M_2$, where $M_1$ and $M_2$ are submodules of $M$. Then $M$ is
  projective if and only if $M_1$ and $M_2$ are projective.
]<th:projective-direct-sum-summands>

#proof[
  Let $M$ be projective, and let $eta$ be a homomorphism of a module $N$ onto
  $M_1$ with kernel $P$. Then, using the identity mapping of $M_2$ onto itself,
  we obtain a homomorphism of $N ∔ M_2$ onto $M_1 ⊕ M_2=M$, still with kernel
  $P$. Since $M$ is projective, there exists a submodule $S$ of $N ∔ M_2$ such
  that $N ∔ M_2=P ⊕ S$. Let $P'=S inter N$. Then $P inter P'=0$, and, upon
  writing $n$ in $N$ in the form $n=p+s$, $p in P$, $s in S$, we have $s in P'$,
  and so $N=P ⊕ P'$. Therefore $M_1$ is projective. Similarly $M_2$ is
  projective.

  Conversely, let $M_1$ and $M_2$ be projective, and let $eta$ be a homomorphism
  of a module $N$ onto $M=M_1 ⊕ M_2$ with kernel $P$. Let $theta$ be the
  projection of $M$ onto $M_1$, and let $R=eta^(-1)(M_2)$. Then $theta eta$ is a
  homomorphism of $N$ onto $M_1$ with kernel $R$. Since $M_1$ is projective,
  $N=R ⊕ R'$ for some submodule $R'$. Then $eta$ restricted to $R$ is a
  homomorphism of $R$ onto $M_2$ with kernel $P$, and, since $M_2$ is
  projective, $R=P ⊕ R''$. Then $N=P ⊕ R' ⊕ R''$, and we have proved that $M$ is
  projective.
]

#theorem[
  Let $M$ be a finitely generated left $A$-module, where $A$ is a ring with
  minimum condition. Then the following conditions are equivalent:
  #case-list(
    numbering: "(i)",
    [#case[$M$ is projective.]<case:projective-module-projectivity>],
    [#case[$M$ is a direct summand of a free left $A$-module.]
      <case:projective-module-free-summand>],
    [#case[$M$ is a direct sum of principal indecomposable modules of $A$.]
      <case:projective-module-principal-indecomposable-sum>],
  )
]<th:projective-principal-indecomposable-equivalences>

#proof[
  Condition @case:projective-module-projectivity implies
  @case:projective-module-free-summand. Let ${x_i}$ be a set of generators of
  $M$, and let $F$ be a free left $A$-module with a basis ${y_i}$ which is in
  one-to-one correspondence with the elements ${x_i}$. Then the #source(
    395,
  )mapping $sum a_i y_i arrow sum a_i x_i$, $a_i in A$, is a homomorphism $eta$
  of $F$ onto $M$. Let $P$ be the kernel of $eta$. Since $M$ is projective,
  $F=P ⊕ P'$ for some module $P'$, and we have $P' ≅ M$, proving that $M$ is
  isomorphic to a direct summand of a free module.

  Condition @case:projective-module-free-summand implies
  @case:projective-module-principal-indecomposable-sum. (See Exercise
  @exc:free-module-summand-principal-indecomposables.) Because each generator of
  $M$ is a linear combination of at most a finite number of basis elements of
  the free module, and because $M$ is finitely generated, it follows that $M$ is
  actually a direct summand of a free module $F$ with a finite basis. The module
  $F$ itself is a direct sum of a finite number of principal indecomposable
  modules of $A$. Because $M$ is a direct summand of $F$, the Krull-Schmidt
  theorem#idx("Krull-Schmidt theorem") may be applied, and we obtain the result
  that $M$ is a direct sum of a finite number of principal indecomposable
  modules of $A$.

  Obviously @case:projective-module-principal-indecomposable-sum implies
  @case:projective-module-free-summand. We prove finally that
  @case:projective-module-free-summand implies
  @case:projective-module-projectivity. By Theorem
  @th:projective-direct-sum-summands, it is sufficient to prove that a free
  module $F$ is projective. Let ${x_i}$ be a basis for $F$, and let $theta$ be a
  homomorphism of a module $N$ onto $F$ with kernel $P$. Choose elements ${y_i}$
  in $N$ such that $theta y_i=x_i$. Then $zeta:sum a_i x_i arrow sum a_i y_i$ is
  a homomorphism of $F$ into $N$ such that $theta zeta=1$. Let $zeta(F)=P'$.
  Then $P inter P'=0$, since $p in P inter P'$, $p=zeta f$, $f in F$, imply
  $f=theta zeta f=0$, and hence $p=0$. For every $n in N$, we have
  $n-zeta theta n in P$. Therefore $N=P ⊕ P'$, and we have proved that $F$ is
  projective.
]

We remark that the equivalence of conditions
@case:projective-module-projectivity, @case:projective-module-free-summand, and
@case:projective-module-principal-indecomposable-sum of Theorem
@th:projective-principal-indecomposable-equivalences holds even when the
hypothesis that $M$ is finitely generated is dropped altogether (Cartan and
Eilenberg [@bib:Cartan1956], p. 6; Nagao and Nakayama [@bib:Nagao1953]).

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Are submodules or quotient modules of projective modules necessarily
  projective?
]<exc:projective-submodules-quotients>

#exercise[
  Prove that a projective module over a completely primary ring is free.
]<exc:completely-primary-projective-free>

#exercise[
  The statements below show that in some respects the standard theorems on
  vector spaces over skewfields admit generalizations to projective modules over
  arbitrary rings with minimum condition. Throughout the discussion let $A$ be a
  ring with minimum condition, and let $M$ be a projective finitely generated
  left $A$-module. As in the vector space case, we define the _dual_ $M'$ of $M$
  to be $Hom_A lr((M,lmodule(A, A)))$. Then $M'$ becomes a right $A$-module if
  we define
  $ (f a)(x)=f(x)a, quad x in M,f in M',a in A. $
  Then:
  #enum(
    numbering: "(a)",
    [$M'$ is a projective finitely generated right $A$-module.],
    [$M$ is naturally isomorphic with $M''$.],
    [For $f in M'$, $x in M$, let $f ⊗ x$ be the (right) operator on $M$ defined
      by
      #source(396)
      $ u(f ⊗ x)=f(u)x, quad u in M. $
      Prove that the “product” $f ⊗ x$ is biadditive and that
      $ f a ⊗ x=f ⊗ a x, quad a in A. $],
    [Show that $f ⊗ x in Hom_A lr((M,M))$ for all $f in M'$, $x in M$, and that
      every element of $Hom_A lr((M,M))$ can be expressed in the form
      $sum f_i ⊗ x_i$, $f_i in M'$, $x_i in M$.],
    [For an $A$-submodule $N'$ of $M'$, show that
      $N' ⊗ M={sum f_i ⊗ u_i:f_i in N',u_i in M}$ is a right ideal in
      $Hom_A lr((M,M))$ and that, if $lmodule(A, A)$ is a direct summand of a
      finite direct sum of copies of $M$, the mapping $N' arrow N' ⊗ M$ is a
      one-to-one correspondence between the set of all $A$-submodules of $M'$
      and the right ideals in $Hom_A lr((M,M))$.],
    [Prove that $Hom_A lr((M,M))$ is a ring with minimum condition.],
  )
]<exc:projective-module-dual-endomorphisms>

#exercise[
  Let $A$ be a ring with minimum condition, and let $F$ be a free left
  $A$-module with a finite basis. Prove that $Hom_A lr((F,F))$ satisfies the
  minimum condition for left ideals, either using Exercise
  @exc:projective-module-dual-endomorphisms or by a more direct argument.
]<exc:finite-free-endomorphism-ring-minimum-condition>

#exercise[
  Let $A$ be a ring with minimum condition, and let $M$ be a finitely generated
  projective left $A$-module. Then $M$ is a direct summand of a free module $F$
  with a finite basis. Prove that $Hom_A lr((M,M))$ is isomorphic to $e C e$
  where $C=Hom_A lr((F,F))$ and $e$ is an idempotent in $C$.
]<exc:projective-endomorphism-corner-ring>

#exercise[
  (Cartan and Eilenberg [@bib:Cartan1956]) Let $R$ be a commutative integral
  domain with quotient field $K$. Prove that a non-zero ideal $I$ in $R$ is a
  projective $R$-module if and only if $I$ is an invertible ideal in the sense
  that there exist $mu_1,dots,mu_n in K$, $alpha_1,dots,alpha_n in I$ such that
  $mu_i I subset R$, $1<=i<=n$, and $sum mu_i alpha_i=1$. (See §
  @sec:modules-over-dedekind-domains.) In particular, show that every ideal in a
  Dedekind ring is projective and more generally, that every finitely generated
  torsion free module over a Dedekind ring is projective.
]<exc:projective-invertible-ideal>

#exercise[
  (Cartan-Eilenberg.) Let $A$ be an arbitrary ring with $1$. Prove that a left
  $A$-module $M$ is projective if and only if every diagram
  $ #projective-lifting() $
  in which the row is exact can be completed to a commutative diagram
  $ #projective-lifting(completed: true) $
  #hint[@exc:projective-lifting-property][
    First prove the equivalence of @case:projective-module-projectivity and
    @case:projective-module-free-summand of Theorem
    @th:projective-principal-indecomposable-equivalences in the general case.
  ]<hint:projective-lifting-property>
]<exc:projective-lifting-property>
