#import "main-defs.typ": *
#import "statements.typ": *

== Schur's Theory of Projective Representations
<sec:schurs-theory-of-projective-representations>
#idx(
  "Projective representations",
  "Schur's theory of",
  target: [@sec:schurs-theory-of-projective-representations],
)
#idx(
  "Representations, projective",
  "Schur's theory of",
  target: [@sec:schurs-theory-of-projective-representations],
)
#idx(
  "Schur's theory of projective representations",
  target: [@sec:schurs-theory-of-projective-representations],
)

The observation that the study of relations between representations of a group
and representations of a factor group inevitably leads to projective
representations is due to Schur. In a series of definitive papers (Schur
[@bib:Schur1904; @bib:Schur1907; @bib:Schur1911a]) he laid the foundations of a
general theory of projective representations. Further results have been obtained
from time to time (Frucht [@bib:Frucht1931], Mackey [@bib:Mackey1958b]), and the
subject remains an attractive one for study. Our purpose is to prove one of
Schur's main results, which will serve as an introduction to the theory. Our
presentation follows rather closely a somewhat simplified approach to Schur's
results given by Asano and Shoda [@bib:Asano1935].

In this section $G$ denotes a finite group of order $n$ and $K$ an #source(
  371,
)algebraically closed field of arbitrary characteristic. We recall that a
projective representation of $G$ is a map $T:G -> GL(V)$, where $V$ is a vector
space over $K$, such that
$ T(s)T(t)=T(s t)alpha(s, t), quad s,t∈G, $
where $alpha$ is a function on $G×G -> K^*=lr({xi∈K:xi≠0})$. We call $alpha$ the
_factor set_ of the representation. The representation is called _irreducible_
if $V$ has no non-trivial $G$-subspaces.

From the associative law we obtain the fundamental property of the factor set
$ alpha(s, t u)alpha(t, u)=alpha(s, t)alpha(s t, u), $<eq:factor-set-cocycle>
for all $s,t,u∈G$.

#definition[
  Any function $alpha:G×G -> K^*$ which satisfies @eq:factor-set-cocycle is
  called a _factor set_ of $G$ (or a _$K$-factor set_). Two factor sets $alpha$
  and $alpha'$ are called _equivalent_ if there exists a function $rho:G -> K^*$
  such that
  $ alpha'(s,t)=alpha(s, t)rho(s t)rho(s)^(-1) rho(t)^(-1) $
  for all $s,t∈G$. This is an equivalence relation, and the equivalence class
  containing the factor set $alpha$ will be denoted by $lr({alpha})$. For any
  two factor sets $alpha,alpha'$, let $alpha alpha'$ denote the function defined
  by
  $ (alpha alpha')(s,t)=alpha(s, t)alpha'(s,t), quad s,t∈G. $
  Then $alpha alpha'$ is a factor set. If $alpha^(-1)$ denotes the function for
  which
  $ alpha^(-1) lr((s,t))=alpha(s, t)^(-1), quad s,t∈G, $
  then $alpha^(-1)$ is also a factor set. The set of equivalence classes of
  factor sets forms an abelian group $M$ if we define
  $
    lr({alpha})lr({alpha'})=lr({alpha alpha'}),
    quad lr({alpha}),lr({alpha'})∈M.
  $
  The identity element in $M$ is given by $lr({1})$ where 1 is the factor set
  $1(s,t)=1$, $s,t∈G$; and for any $lr({alpha})∈M$, we have
  $lr({alpha})^(-1)=lr({alpha^(-1)})$. The group $M$ of classes of factor sets
  is called the _multiplier_ $M$ of $G$.
  #idx("Multiplier", target: [@def:multiplier-factor-sets])
]<def:multiplier-factor-sets>
In the course of Definition~@def:multiplier-factor-sets a number of statements
were made which require verification, and we shall leave these details as
exercises for the reader. The definition of equivalence of factor sets is
motivated by Exercise~@exc:projective-equivalence-factor-sets.

Our first task is to examine more closely the structure of the multiplier $M$
under the hypothesis that $K$ is algebraically closed.

#theorem[
  The multiplier $M$ of $G$ has finite order not #source(372)divisible by the
  characteristic of $K$. The order of every element in $M$ is a factor of the
  order of $G$.
]<th:multiplier-finite-exponent>
#proof[
  First let $lr({alpha})∈M$ and $n=[G:1]$. For any $s∈G$, define
  $ rho(s)=product_(r∈G) alpha(s, r). $
  Then from @eq:factor-set-cocycle, we have
  $ alpha(s, t)^n=(rho(s)rho(t))/(rho(s t)), $
  and it follows that $lr({alpha})^n=1$. This proves the second statement of the
  theorem.

  Now let $e$ be the order of $lr({alpha})$ in $M$, and if $"char" K=p>0$, write
  $e=p^a q$ where $a≥0$ and $p divides.not q$. Then there is a function
  $beta:G -> K^*$ such that for all $s,t∈G$, we have
  $
    alpha(s, t)^e=(beta(s)beta(t))/(beta(s t)).
  $<eq:factor-set-order-coboundary>
  Since $K$ is algebraically closed, $K$ is a perfect field, and we may extract
  $p$th roots in $K$. We obtain from
  @eq:factor-set-order-coboundary
  $
    (alpha(s, t)^q)^(p^a)
    =((beta(s)^(1 slash p^a) beta(t)^(1 slash p^a))
      /(beta(s t)^(1 slash p^a)))^(p^a),
  $
  and, because $p^a$th roots are unique in $K$, we have
  $
    alpha(s, t)^q=(beta(s)^(1 slash p^a) beta(t)^(1 slash p^a))
    /(beta(s t)^(1 slash p^a)),
  $
  which contradicts our assumption that $e$ is the order of $lr({alpha})$ unless
  $p^a=1$. Therefore $p divides.not e$. Returning to
  @eq:factor-set-order-coboundary, for each $s∈G$ we can find $rho(s)∈K^*$ such
  that $rho(s)^e=beta(s)^(-1)$. Upon setting
  $ alpha'(s,t)=(rho(s)rho(t))/(rho(s t)) alpha(s, t), $
  we see that
  $
    (alpha'(s,t))^e=(beta(s)^(-1) beta(t)^(-1))
    /(beta(s t)^(-1)) alpha(s, t)^e=1.
  $
  We have proved that every class $lr({alpha})∈M$ of order $e$ contains a
  representative $alpha'$ whose values $alpha'(s,t)$ are $e$th roots of 1 in
  $K$. Since $e divides n$, it follows that there are at most a finite number of
  classes of factor sets, and the order of $M$ is finite. Furthermore, since the
  order of every element of $M$ is not divisible by the characteristic of
  #source(373)$K$, it follows that $"char" K divides.not [M:1]$, and
  Theorem~@th:multiplier-finite-exponent is proved.
]
Let $lr({alpha})$ be an element of $M$ of order $e$. A representative
$alpha'∈lr({alpha})$ whose values are $e$th roots of 1 is called a _normalized
factor set_, and will turn out to be useful in what follows.
#idx("Normalized factor set")

We consider now a natural way in which projective representations might arise.
Let $G^*$ be an extension of $G$ with kernel $N$, and suppose that $N$ is
contained in the center of $G^*$ [see Definition~@def:group-extension]. Then
$G^* slash N≅G$, and we may find a set of coset representatives $lr({u_s,s∈G})$
in one-to-one correspondence with the elements of $G$ such that for all $s,t∈G$
we have
$ u_s u_t=u_(s t) a(s,t) $
where $a(s,t)∈N$. Now let $T:G^* -> GL(V)$ be an (ordinary) representation of
$G^*$ such that for all $s,t∈G$,
$ T(a(s,t))=alpha(s, t)1_V $<eq:central-extension-scalar-factor>
for some element $alpha(s, t)∈K^*$. (This will be the case, for example, if $T$
is an irreducible representation of $G^*$. For then, since $N$ is contained in
the center of $G^*$, Schur's lemma implies that the elements of $N$ are mapped
onto multiples of $1_V$.) Then because of @eq:central-extension-scalar-factor
the mapping $T:G -> GL(V)$, given by
$ s -> T(u_s), $
defines a projective representation of $G$ with factor set $alpha(s, t)$. We say
that a projective representation of $G$ which is constructed in this way from an
ordinary representation of $G^*$ can be _lifted_ to $G^*$.

#definition[
  A _representation-group_ $G^*$ of $G$ is a finite group $G^*$ which is an
  extension of $G$ with kernel contained in the center of $G^*$ such that every
  projective representation of $G$ is equivalent to one which can be lifted to
  $G^*$.
  #idx(
    "Representation-group",
    "definition of",
    target: [@def:representation-group],
  )
]<def:representation-group>
Now we come to the main theorem of this section.

#theorem(title: [Schur [@bib:Schur1904]])[
  Let $G$ be a finite group of order $n$ and $K$ an algebraically closed field
  of arbitrary characteristic. Then $G$ has at least one representation-group
  $G^*$ of order $n m$ where $m=[M:1]$, and the kernel of the extension is
  isomorphic to the multiplier $M$ of $G$.
]<th:schur-representation-group>
#idx("Schur theorem", target: [@th:schur-representation-group])
#proof[
  By Theorem~@th:invariant-factor $M$ is a direct product of cyclic groups. Let
  $lr({alpha^((1))}),dots.c,lr({alpha^((d))})$ be generators of these groups,
  and let their orders be $e_1,dots.c,e_d$ where, by
  Theorem~@th:multiplier-finite-exponent, $"char" K divides.not e_i$ for
  $1≤i≤d$. #source(374)We may assume that for each $i$, $1≤i≤d$,
  $alpha^((i)) lr((r,s))$ is an $e_i$th root of 1 for all $r,s∈G$. Because
  $"char" K divides.not e_i$, there exists for each $i$ a primitive $e_i$th root
  of 1, say $zeta_i$, whose order is exactly $e_i$. Then for each $i$ we have
  $ alpha^((i)) lr((r,s))=zeta_i^(a_(r,s)^((i))) $
  where $a_(r,s)^((i))$ is an integer between 0 and $e_i-1$. By
  @eq:factor-set-cocycle we have for each $i$, $1≤i≤d$,
  $
    a_(s,t u)^((i))+a_(t,u)^((i))
    equiv a_(s,t)^((i))+a_(s t,u)^((i)) quad (mod e_i).
  $<eq:factor-exponent-cocycle>
  An arbitrary factor set $alpha$ is equivalent to one of the form
  $
    beta(r, s) & =(alpha^((1)) lr((r,s)))^(x_1)
                 dots.c (alpha^((d)) lr((r,s)))^(x_d) \
               & =(zeta_1^(x_1))^(a_(r,s)^((1)))
                 dots.c (zeta_d^(x_d))^(a_(r,s)^((d))), quad r,s∈G,
  $<eq:multiplier-basis-representatives>
  where $0≤x_i<e_i$. Now let $N$ be an abstract abelian group isomorphic to $M$,
  and let $n_1,dots.c,n_d$ be generators of $N$ corresponding to
  $lr({alpha^((1))}),dots.c,lr({alpha^((d))})$. For each pair $r,s∈G$, let
  $a(r,s)∈N$ be defined by
  $
    a(r,s)=n_1^(a_(r,s)^((1))) dots.c n_d^(a_(r,s)^((d)));
  $<eq:universal-central-factor>
  because of @eq:factor-exponent-cocycle we have
  $ a(s,t u)a(t,u)=a(s,t)a(s t,u) $<eq:universal-central-cocycle>
  for all $s,t,u∈G$.

  By a _linear character_#idx("Linear character") of $N$, we mean a homomorphism
  of $N$ into the multiplicative group $K^*$ of $K$. Let $psi$ be any
  $K$-character; applying $psi$ to @eq:universal-central-factor, we have
  $
    psi(a(r,s))=psi(n_1)^(a_(r,s)^((1))) dots.c
    psi(n_d)^(a_(r,s)^((d))),
  $
  and because of @eq:universal-central-cocycle, $(r,s) -> psi(a(r,s))$ is a
  factor set. Moreover, the $psi(n_i)$ are $e_i$th roots of 1, and for each set
  of integers $lr({x_1,dots.c,x_d})$, $0≤x_i<e_i$, there exists a linear
  character $psi$ of $N$ with
  $ psi(n_i)=zeta_i^(x_i), quad 1≤i≤d. $
  Then @eq:multiplier-basis-representatives implies that as $psi$ runs over all
  linear characters of $N$, the factor sets $(r,s) -> psi(a(r,s))$ run through a
  complete set of representatives of the classes of factor sets belonging to
  $M$.

  Now define $G^*$ as follows: $G^*$ consists of all ordered pairs $(s,n)$ with
  $s∈G$ and $n∈N$, and we define multiplication by
  $ (r,n)(s,n')=(r s,a(r,s)n n') $
  #source(375)where $r,s∈G$ and $n,n'∈N$. The associative law follows from
  @eq:universal-central-cocycle, and the other group axioms are easily verified.
  The mapping
  $ n -> (1,a(1,1)^(-1) n) $
  is an isomorphism of $N$ into the center of $G^*$, and we shall identify $N$
  with its image in $G^*$. Let $u_s=(s,1)$ for each $s∈G$. Then the elements
  $lr({u_s})$ are representatives of the distinct cosets of $N$ in $G^*$, and we
  have
  $ u_r u_s=u_(r s) a(r,s), quad r,s∈G. $<eq:schur-extension-section-product>
  It follows that $G^* slash N≅G$.

  Now let $T:G -> GL(V)$ be a projective representation of $G$ with factor set
  $alpha$. By choosing an equivalent representation if necessary, we may assume
  that there exists a linear character $psi$ of $N$ such that
  $ psi(a(r,s))=alpha(r, s). quad r,s∈G. $<eq:schur-factor-character>
  Define a mapping $T^*:G^* -> GL(V)$ by
  $ T^* lr((u_s n))=T(s)psi(n), quad s∈G,n∈N. $<eq:schur-projective-lift>
  Then, by @eq:schur-extension-section-product, we have
  $ T^* lr((g h))=T^* lr((g))T^* lr((h)), quad g,h∈G^*. $
  and
  $ T^* lr((1))=1. $
  Therefore, $T^*$ is a representation of $G^*$, and @eq:schur-projective-lift
  asserts that $T$ can be lifted to $G^*$. Since $G^*$ has order $n m$, the
  proof of Theorem~@th:schur-representation-group is complete.
]
We remark that it can be shown that no representation-group of order less than
$n m$ exists and that some information concerning the uniqueness of $G^*$ is
available. For these details, we refer to Schur's papers or to Asano and Shoda
[@bib:Asano1935].

#corollary[
  A finite group $G$ has at most a finite number of inequivalent irreducible
  projective representations in an algebraically closed field $K$.
]<cor:finite-projective-irreducibles>
#proof[
  First let $G^*$ be a representation group, and let $T:G -> GL(V)$ be an
  irreducible projective representation of $G$. By replacing $T$ by an
  equivalent representation if necessary, we can find a representation
  $T^*:G^* -> GL(V)$ such that
  $ #source(376)T^* lr((u_s))=T(s), quad s∈G. $
  Then $T^*$ is an irreducible representation of $G^*$. Moreover, let
  $S:G -> GL(W)$ be a second projective representation of $G$; it also can be
  lifted to $G^*$, so that for some representation $S^*:G^* -> GL(W)$, we have
  $ S^* lr((u_s))=S(s), quad s∈G. $
  Then, if $S^*$ and $T^*$ are equivalent representations of $G^*$, $S$ and $T$
  are equivalent projective representations of $G$. Therefore the number of
  inequivalent irreducible projective representations of $G$ cannot exceed the
  number of inequivalent irreducible representations of $G^*$, and this number
  is known to be finite from the results in
  Chapter~@ch:semi-simple-rings-and-group-algebras. This completes the proof of
  the corollary.
]
We conclude this section with some remarks on the degrees of the irreducible
representations of a finite group $G$ in the *complex* field $K$.

#theorem[
  The degrees of the irreducible projective representations of $G$ divide the
  order of $G$.
]<th:projective-degree-divides-order>
#idx(
  "Degrees of the irreducible projective representations of $G$",
  target: [@th:projective-degree-divides-order],
)
#proof[
  Let $T$ be an irreducible projective representation of $G$. By
  Theorem~@th:schur-representation-group there exists a representation group
  $G^*$ of order $m[G:1]$, where $m$ is the order of a subgroup of the center of
  $G^*$, and $T$ can be lifted to an ordinary irreducible representation $T^*$
  of $G^*$ such that $deg T^*=deg T$. By
  Exercise~@exc:irreducible-degree-modulo-center, $deg T^* divides [G^*:C(G^*)]$
  where $C(G^*)$ is the center of $G^*$, and hence $deg T divides [G:1]$ as we
  wished to prove.
]
Now we can prove a much sharper result than the one given in
Exercise~@exc:irreducible-degree-modulo-center, which was pointed out to us by
Reynolds.

#theorem[
  Let $G$ be a finite group and $H$ a normal subgroup of $G$. Then the dimension
  of any irreducible $K G$-module $M$ divides $[G:H]d_1$, where $d_1$ is the
  dimension of an irreducible $K H$-module.
]<th:normal-subgroup-degree-divisibility>
#proof[
  As in §@sec:the-restriction-of-irreducible-modules-to-normal-subgroups, we
  write
  $ M_H=M_1⊕dots.c⊕M_r $
  where the $M_i$ are the homogeneous components of $M_H$. We may assume the
  result for groups of lower order than $G$. We have to consider two cases.

  #case-list(
    numbering: n => [Case #n.],
    [#case[
      $r>1$. Then the subgroup $H^*=lr({h∈G:h M_1=M_1})$ is properly contained
      in $G$, and we have, by Corollary~@cor:homogeneous-component-induction,
      $ #source(377)M=M_1^G $
      where $M_1$ is an irreducible $K H^*$-module. Applying the induction
      hypothesis, we have
      $ (M:K)=[G:H^*](M_1:K) divides [G:H^*][H^*:H]d_1 $
      where $d_1$ is the dimension of an irreducible $K H$-module. Thus the
      result is true in this case.
    ]<case:degree-divisibility-inhomogeneous>],
    [#case[
      $r=1$. Then, by Theorem~@th:homogeneous-projective-factorization, we have
      $ (M:K)=e f $
      where $e$ is the degree of an irreducible projective representation of
      $G slash H$, and $f$ is the degree of some irreducible $K H$-module. By
      Theorem~@th:projective-degree-divides-order, $e divides [G:H]$, and hence
      $(M:K) divides [G:H]f$, and the theorem is completely proved.
    ]<case:degree-divisibility-homogeneous>],
  )
]

#corollary(title: [Ito [@bib:Ito1951b]])[
  Let $H$ be any abelian normal subgroup of $G$. Then the degrees of the
  irreducible $K$-representations of $G$ all divide $[G:H]$.
]<cor:ito-abelian-normal-degree-divisibility>
#idx("Ito's theorem", target: [@cor:ito-abelian-normal-degree-divisibility])
Additional references for the chapter are Conlon [@bib:Conlon1964], Tucker
[@bib:Tucker1962; @bib:Tucker1963; @bib:Tucker1965], and Reynolds
[@bib:Reynolds1965a].
