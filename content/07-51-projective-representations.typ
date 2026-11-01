#import "main-defs.typ": *
#import "statements.typ": *

== Projective Representations <sec:projective-representations>
#idx("Representations, projective", target: [@sec:projective-representations])

We continue the investigations of the last two sections. This time, however, we
assume that $K$ is algebraically closed and of characteristic which is zero or
is prime to the order of $G$. We consider a normal subgroup $H$ of $G$ and an
irreducible $K G$-module $M$ such that $M_H$ is a homogeneous $K H$-module. In
other words, letting $L$ be an irreducible $K H$-submodule of $M_H$, we have
$ M=sum_(g∈G) g L quad ("not necessarily a direct sum"), $
#idx("Projective representations", target: [@sec:projective-representations])
#source(361)where all the conjugates $lr({g L})$ are $K H$-isomorphic to $L$. In
the terminology of Corollary~@cor:homogeneous-component-induction, $M$
corresponds to $M_1$, $G$ to $H^*$, and $H$ to $H$.

For example, let $G$ be a direct product $G=G_1×G_2$, and let $M$ be an
irreducible $K G$-module. Let $L$ be an irreducible $K G_1$-submodule of $M$.
Then, from Clifford's theorem we obtain
$ M=sum_((g_1,g_2)∈G) (g_1,g_2)L. $
We have $(g_1,g_2)L=(1,g_2)(g_1,1)L=(1,g_2)L$, and it is easily checked that all
the $K G_1$-submodules $(1,g_2)L$ are $K G_1$-isomorphic. Thus in what might be
viewed as the simplest case, the results of the previous section provide no
definitive information at all concerning the structure of $M$. The main result
of this section is a far-reaching generalization of the ideas necessary to treat
this example.

Returning to the general situation, let $R$ be the representation of $H$
afforded by $L$ and $S$ the representation of $G$ afforded by $M$. We shall
prove that
$ S=W⊗X $
where $W$ can be viewed as a representation of $G slash H$, and $X$ is a
representation of $G$ which is obtained rather simply from the representation
$R$ of $H$. For our result, we must adopt a more general concept of
representation than that used until now.

We begin with the following definition:

#definition[
  Let $G$ be a finite group. A _projective representation_ of $G$ is a map
  $T:G -> GL(M)$, where $M$ is a vector space over $K$, such that
  $ T(1)=1_M $
  and
  $ T(s)T(t)=T(s t)alpha(s, t) $
  for all $s,t∈G$, where $alpha(s, t)$ is a non-zero element of $K$ depending on
  the pair $(s,t)$. The function $(s,t) -> alpha(s, t)$ is called the _factor
  set_ of the representation. The projective representation $T$ is called
  _irreducible_ if there are no non-trivial subspaces of $M$ which are sent into
  themselves by all the transformations $T(g)$, $g∈G$.
  #idx("Factor set", target: [@def:projective-representation])
]<def:projective-representation>
#idx(
  "Projective representations",
  "definition of",
  target: [@def:projective-representation],
)
#idx(
  "Projective representations",
  "irreducible",
  target: [@def:projective-representation],
)
#idx(
  "Representations, projective",
  "definition of",
  target: [@def:projective-representation],
)
#idx(
  "Representations, projective",
  "irreducible",
  target: [@def:projective-representation],
)
#idx(
  "Irreducible representation",
  "projective representation",
  target: [@def:projective-representation],
)
Some elementary properties of projective representations are given in the
exercises at the end of this section; later (in
§@sec:schurs-theory-of-projective-representations) we prove one of the main
theorems concerning them due to Schur [#source(362)@bib:Schur1904]. Our
immediate purpose is to show that they occur in an unavoidable way in the study
of ordinary representations.

We require, first, two preliminary results.

#lemma[
  Let $R$ be an irreducible representation of $H$ afforded by a $K H$-module $L$
  and let $M=U⊗_K L$ where $U$ is some finite-dimensional vector space over $K$.
  Let $A$ be a linear transformation of $M$ such that
  $ A(1⊗R(h))=(1⊗R(h))A $
  for all $h∈H$. Then $A=B⊗1$ for some linear transformation $B$ on $U$.
]<lem:isotypic-tensor-centralizer>
#proof[
  Let $lr({u_1,dots.c,u_m})$ be a basis for $U$ over $K$. Then for all $l∈L$, we
  have
  $
    A(u_i⊗l)=sum_(j=1)^m u_j⊗A_(j i) l, quad 1≤i≤m,
  $<eq:isotypic-centralizer-components>
  where the mappings $A_(j i)∈Hom_K lr((L,L))$. For all $h∈H$ we have
  $
    A(1⊗R(h))(u_i⊗l)=A(u_i⊗R(h)l)=sum_(j=1)^m u_j⊗A_(j i) R(h)l \
    =(1⊗R(h))A(u_i⊗l)=sum_(j=1)^m u_j⊗R(h)A_(j i) l.
  $
  Because the $lr({u_j})$ are linearly independent, we have
  $ R(h)A_(j i)=A_(j i) R(h), quad h∈H,1≤i,j≤m. $
  By Schur's lemma, since $K$ is algebraically closed, we have
  $A_(j i)=alpha_(j i) 1_L$ for some $alpha_(j i)∈K$. Define a linear
  transformation $B$ on $U$ by
  $ B u_i=sum_(j=1)^m alpha_(j i) u_j, quad 1≤i≤m. $
  Then @eq:isotypic-centralizer-components implies that $A=B⊗1$ as required.
]

#lemma[
  Let $M=U⊗L$ as in Lemma~@lem:isotypic-tensor-centralizer, and let $R$ and $R'$
  be equivalent irreducible representations of $H$ on $L$. Let $X$ be an
  invertible linear transformation on $L$ such that
  $ X^(-1) R(h)X=R'(h), quad h∈H, $<eq:isotypic-factor-intertwiner>
  and let $S$ be an invertible linear transformation on $M$ such that
  $ S^(-1)(1⊗R(h))S=1⊗R'(h), quad h∈H. $<eq:isotypic-tensor-intertwiner>
  Then there exists an invertible linear transformation $Y$ on $U$ such #source(
    363,
  )that
  $ S=Y⊗X. $
]<lem:isotypic-tensor-intertwiner>
#proof[
  Let $X'=1⊗X$, then by @eq:isotypic-factor-intertwiner we have
  $ (X')^(-1)(1⊗R(h))(X')=1⊗R'(h), quad h∈H, $
  and upon comparing this equation with @eq:isotypic-tensor-intertwiner, we
  obtain
  $ S(X')^(-1)(1⊗R(h))X' S^(-1)=1⊗R(h). $
  Lemma~@lem:isotypic-tensor-centralizer thus implies that
  $ S(X')^(-1)=Y⊗1 $
  for some linear transformation $Y$ on $U$. Hence
  $ S=(Y⊗1)X'=Y⊗X, $
  and Lemma~@lem:isotypic-tensor-intertwiner is proved.
]
Now we come to the main theorem of this section.

#theorem[
  Let $H$ be a normal subgroup of $G$, and let $S$ be an irreducible
  representation of $G$. Let $R$ be an irreducible component of the restriction
  of $S$ to $H$, and assume that $R$ is equivalent to all its conjugates
  $R^((g))$, $g∈G$. Then, for all $g∈G$,
  $ S(g)=Y(g)⊗X(g) $<eq:homogeneous-projective-factorization>
  where $Y$ and $X$ are irreducible projective representations of $G$ such that
  the degree of $X$ is equal to the degree of $R$ and $Y(h)=1$ for $h∈H$, so
  that $Y$ can be viewed as a projective representation of the factor group
  $G slash H$. The representations $Y$ and $X$ can be taken to be ordinary
  representations of $G$ if there exists an ordinary representation $X$ of $G$
  such that $X(h)=R(h)$ for all $h∈H$.
]<th:homogeneous-projective-factorization>
#proof[
  By Theorem~@th:clifford-restriction, $S$ is the direct sum of a certain
  number, say $t$, of conjugates of $R$, and these are all equivalent to $R$.
  Let $U$ be a $t$-dimensional vector space over $K$, and form the vector space
  $U⊗_K L$, where $L$ is the representation space of $R$. Then $1⊗R$ defines a
  representation of $H$ on $U⊗_K L$ which is the direct sum of $t$ copies of
  $R$. Let $l_1,dots.c,l_d$ be a basis for $L$. Then there exists a basis
  $lr({m_(i j)})$, $1≤i≤t$, $1≤j≤d$, for the representation space $M$ of $S$
  such that for a fixed $i$, $1≤i≤t$, $sum xi_j l_j -> sum xi_j m_(i j)$,
  $xi_j∈K$, defines a $K H$-isomorphism of $L$ onto a submodule of $M_H$. Let
  $lr({u_1,dots.c,u_t})$ be a basis of $U$. Then we can make $U⊗_K L$ into a
  $K G$-module by requiring that the mapping
  $sum xi_(i j)(u_i⊗l_j) -> sum xi_(i j) m_(i j)$ be a $K G$-isomorphism of
  $U⊗_K L$ onto $M$. If we again denote by $S$ the representation afforded by
  $U⊗_K L$, then
  $ #source(364)S(h)=1⊗R(h), quad h∈H. $<eq:homogeneous-restricted-action>
  Now let $g$ be a fixed element of $G$. Then the conjugates $R^((g))$ and $R$
  are equivalent, and there exists an invertible linear transformation $X(g)$ on
  $L$ such that
  $
    R(g^(-1) h g)=R^((g)) lr((h))=X(g)^(-1) R(h)X(g), quad h∈H.
  $<eq:conjugate-simple-intertwiner>
  If $g$ is in $H$, we may take $X(g)=R(g)$. In general, the mapping $g -> X(g)$
  is not a representation of $G$ on $L$, but it is always a projective
  representation. In fact, let $g_1,g_2∈G$; we have
  $
    X(g_1 g_2)^(-1) R(h)X(g_1 g_2)=R^((g_1 g_2)) lr((h))
    =X(g_2)^(-1) X(g_1)^(-1) R(h)X(g_1)X(g_2).
  $
  From this equation we obtain for $h∈H$,
  $
    X(g_1)X(g_2)X(g_1 g_2)^(-1) R(h)
    =R(h)X(g_1)X(g_2)X(g_1 g_2)^(-1).
  $
  By Schur's lemma, since $R$ is irreducible and $K$ is algebraically closed,
  there exists an element $alpha(g_1, g_2)≠0$ in $K$ such that
  $ X(g_1)X(g_2)X(g_1 g_2)^(-1)=alpha(g_1, g_2)1_L, $
  and we have
  $ X(g_1)X(g_2)=X(g_1 g_2)alpha(g_1, g_2). $
  Since $1∈H$, we may take $X(1)=1$, and we have proved that $X$ is a projective
  representation of $G$ on the space $L$.

  Now we investigate the decomposition of the representation $S$ on $M$. For all
  $g∈G$ we have because of @eq:homogeneous-restricted-action the result that
  $
    S(g^(-1) h g)=S(g)^(-1)(1⊗R(h))S(g)=1⊗R^((g)) lr((h)).
  $<eq:homogeneous-conjugate-action>
  We can then apply Lemma~@lem:isotypic-tensor-intertwiner to conclude that
  there exists an invertible linear transformation $Y(g)$ on $U$ such that
  $ S(g)=Y(g)⊗X(g) $<eq:homogeneous-tensor-action>
  on $M$.

  Because $X$ is a projective representation of $G$ with factor set
  $lr({alpha(g_1, g_2)})$ and $S$ is an ordinary representation,
  @eq:homogeneous-tensor-action implies that $Y$ is a projective representation
  of $G$ with factor set $lr({alpha(g_1, g_2)^(-1)})$. Moreover, for $h∈H$ we
  have by @eq:homogeneous-tensor-action and @eq:homogeneous-restricted-action,
  $ S(h)=1⊗R(h)=Y(h)⊗R(h); $
  hence $Y(h)=1$ for all $h∈H$. The projective representations $Y$ and $X$ are
  irreducible, because a reduction of either one would imply a reduction of $S$,
  contrary to the hypothesis that $S$ is irreducible.

  #source(365)Finally, let us suppose that there exists a representation $X$ of
  $G$ on $L$ such that $X(h)=R(h)$ for $h∈H$. Then
  @eq:conjugate-simple-intertwiner holds for this choice of $X(g)$, and we have
  @eq:homogeneous-tensor-action as before. This time, however, the fact that
  $X(g)$ is an ordinary representation implies that $Y(g)$ is also an ordinary
  representation. This completes the proof of
  Theorem~@th:homogeneous-projective-factorization.
]

#corollary[
  Let $G=G_1×G_2$ be the direct product of $G_1$ and $G_2$. Then every
  irreducible representation $S$ of $G$ can be expressed as an outer tensor
  product
  $ S=T_1 hash T_2, $<eq:direct-product-outer-tensor>
  where $T_i$ is an irreducible representation of $G_i$, $i=1,2$.
]<cor:direct-product-outer-tensor>
#proof[
  (See Exercise~@exc:direct-product-irreducibles-tensor.) We have already
  observed earlier in this section that if we let $T_2$ be an irreducible
  $K G_2$-component of $S$, then $T_2$ is equivalent to all its conjugates.
  Define
  $ T_2 lr((g))=T_2 lr((g_2)) $
  where $g=(g_1,g_2)∈G$. Then $T_2$ is a representation of $G$, and, as in the
  proof of Theorem~@th:homogeneous-projective-factorization, we have, for all
  $g=(g_1,g_2)∈G$,
  $ S(g)=T_1 lr((g))⊗T_2 lr((g))=T_1 lr((g_1))⊗T_2 lr((g_2)) $
  where $T_1 lr((g))=1$ if $g∈G_2$ so that we may identify $T_1 lr((g))$ with
  $T_1 lr((g_1))$. Since $T_2$ is an ordinary representation of $G$, both $T_1$
  and $T_2$ are irreducible ordinary representations, and the corollary is
  proved.
]
We conclude this section with a sufficient condition for the extension described
in the last statement of Theorem~@th:homogeneous-projective-factorization to
exist; this result is suggested by the preceding corollary where we investigated
the representations of a direct product.

#theorem(title: [Mackey])[
  Let $H$ be an abelian normal subgroup of $G$ such that $G$ is a semi-direct
  product of $H$ and $G slash H$. Let $R:H -> GL(V)$ be an irreducible
  representation of $H$ such that $R$ is equivalent to all its conjugates
  $R^((g))$, $g∈G$. Then there exists a representation $X:G -> GL(V)$ such that
  $X(h)=R(h)$ for all $h∈H$.
]<th:invariant-linear-character-split-extension>
#idx("Mackey theorem", target: [@th:invariant-linear-character-split-extension])
#proof[
  The hypothesis implies that there exists a subgroup $B$ of $G$ whose elements
  form a complete set of coset representatives for the left cosets of $H$ in
  $G$. We can express any $g∈G$ uniquely in the form $g=b h$, $b∈B$, $h∈H$. We
  then define
  $ X(g)=R(h). $
  #source(366)Because $H$ is abelian, $R$ has degree 1, and the fact that
  $R≅R^((g))$ for all $g∈G$ implies $R(h)=R(g h g^(-1))$ for all $g∈G$. Then if
  $g_i=b_i h_i$, $i=1,2$,
  $
    X(g_1 g_2) & =X(b_1 h_1 b_2 h_2)=X(b_1 b_2 b_2^(-1) h_1 b_2 h_2) \
               & =R(b_2^(-1) h_1 b_2 h_2)=R(b_2^(-1) h_1 b_2)R(h_2) \
               & =R(h_1)R(h_2)=X(g_1)X(g_2),
  $
  and $X$ is indeed a representation of $G$ with the required property.
]
For groups satisfying the hypotheses of
Theorem~@th:invariant-linear-character-split-extension, the results of the last
three sections provide a complete reduction of the problem of constructing
representations of $G$ to the corresponding problem for subgroups and their
homomorphic images. We shall leave it to the reader to check this assertion;
probably the most important observation to be made is that the subgroup $H^*$
which appears in Corollary~@cor:homogeneous-component-induction, is itself a
split extension of $H$ so that
Theorem~@th:invariant-linear-character-split-extension can be applied to $H^*$.
On the other hand, the discussion in
§@sec:applications-representations-of-metacyclic-groups shows that it is by no
means necessary for $G$ to be a split extension of $H$ in order to compute the
representations of $G$ in terms of the representations of subgroups and
homomorphic images.

In the general case, it should be mentioned that the theorems of the last three
sections all hold, with suitable interpretations, for projective
representations, so that, if we enlarge the scope of our whole discussion to
include projective representations from the beginning, we obtain a reduction of
the representations of any group extension to the representations of subgroups
and their homomorphic images (see Mackey [@bib:Mackey1958b]).

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  The center $Z^*$ of the group $GL(M)$ is the set of scalar multiples of the
  identity transformation. The group $GL(M) slash Z^*$ is called the _projective
  general linear group_ $"PGL"(M)$ on $M$. Let $pi:GL(M) -> "PGL"(M)$ be the
  natural mapping. Prove that if $T:G -> GL(M)$ is a projective representation
  of a group $G$, then $pi T$ is a homomorphism of $G$ into $"PGL"(M)$.
  Conversely, prove that if $rho$ is a homomorphism of $G$ into $"PGL"(M)$ and
  if for each $g∈G$ we select a unique element $T(g)$ in the coset
  $pi^(-1) lr((rho(g)))$, choosing $T(1)=1$, then $g -> T(g)$ is a projective
  representation of $G$ on the space $M$.
]<exc:projective-general-linear-lift>

#exercise[
  Two projective representations $T_i:G -> GL(M_i)$, $i=1,2$, are said to be
  _equivalent_ if there exists a vector space isomorphism $U:M_1 -> M_2$, and a
  function $g -> beta(g)$ of $G$ into the set of non-zero elements of $K$, such
  that
  $ #source(367)T_2 lr((g))U=U T_1 lr((g))beta(g), quad g∈G. $
  The factor sets of equivalent projective representations are said to be
  equivalent. Work out this condition explicitly. What is the condition that a
  projective representation be equivalent to an ordinary representation? What
  condition must a function $(g_1,g_2) -> alpha(g_1, g_2)$ of $G×G -> K$ satisfy
  in order that a mapping $g -> T(g)$ of $G -> GL(V)$ such that
  $ T(g_1 g_2)=T(g_1)T(g_2)alpha(g_1, g_2) $
  define a projective representation of $G$?
]<exc:projective-equivalence-factor-sets>

#exercise[
  Prove that a projective representation of a finite group $G$ in a field whose
  characteristic is zero or prime to the order of $G$ is completely reducible.
  #hint[@exc:projective-maschke][Imitate the proof of Maschke's theorem.]
  <hint:projective-maschke>
]<exc:projective-maschke>

#exercise[
  Let $hat(Q)$ be the algebra of real quaternions with the basis $1,i,j,k$ such
  that $i^2=j^2=k^2=-1$, $i j=k=-j i$, $j k=i=-k j$, $k i=j=-i k$. Let
  $q -> q_L$ be the regular representation of $hat(Q)$. Let $G$ be the “four
  group” consisting of elements $1,a,b,c$ such that $a^2=b^2=c^2=1$. Prove that
  $ 1 -> 1_L, quad a -> i_L, quad b -> j_L, quad c -> k_L, $
  defines an irreducible projective representation of $G$ on $hat(Q)$ of
  degree 4.
]<exc:quaternion-four-group-projective>

#exercise[
  (Mackey.) Let $G$ be the group of order 8 consisting of the quaternions
  $lr({±1,±i,±j,±k})$ as in Exercise~@exc:quaternion-four-group-projective. Show
  that $H=lr({±1})$ is the center of $G$ and that $-1∈[G,G]$. Let $R$ be a
  one-dimensional representation of $H$ such that $R(-1)≠1$. Show that there is
  no one-dimensional representation $X$ of $G$ such that $X(h)=R(h)$, $h∈H$.
  [See Theorem~@th:invariant-linear-character-split-extension.] Of course what
  happens in this case is that $G$ is not a semi-direct product of $H$ and
  $G slash H$.
]<exc:quaternion-character-extension-obstruction>

#exercise[
  Prove that the tensor product of two projective representations is a
  projective representation.
]<exc:projective-tensor-product>
