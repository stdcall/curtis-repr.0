#import "main-defs.typ": *
#import "statements.typ": *

#heading(level: 2)[
  The Tensor Product Theorem and the Intertwining Number Theorem
]<sec:the-tensor-product-theorem-and-the-intertwining-number-theorem>
#idx(
  "Mackey theorem",
  target: [@sec:the-tensor-product-theorem-and-the-intertwining-number-theorem],
)

#source(335)The object of this section is to study the direct sum decomposition
of the tensor product of two induced modules $L^G ⊗ M^G$, where $L$ and $M$ are
modules for subgroups of $G$, and to find a formula for the intertwining number
of the induced modules $L^G$ and $M^G$. These results in their full generality
are due to Mackey [@bib:Mackey1951] although various special cases and
consequences of them were known earlier.
#idx("Tensor product", "of two induced modules")
#idx(
  "Tensor product theorem",
  target: [@sec:the-tensor-product-theorem-and-the-intertwining-number-theorem],
)
#idx(
  "Intertwining number theorem",
  target: [@sec:the-tensor-product-theorem-and-the-intertwining-number-theorem],
)

Our discussion begins with an identity concerning induced representations, which
has been called the subgroup theorem by Mackey [@bib:Mackey1951]; our
presentation is close to that of Green [@bib:Green1959a]. Let $R$ and $S$ be
subgroups of a finite group $G$, and let $L$ be a left $K R$-module, where $K$
is an arbitrary field. Our objective is, roughly speaking, to show that the
structure of the module $(L^G)_S$ is determined by the $(S,R)$ double cosets in
$G$ (see §@sec:subgroups-factor-groups).

We require first a useful characterization of induced modules. In this result,
$H$ denotes a subgroup of a finite group $G$.

#lemma[
  Let $M$ be a left $K G$-module such that for some $K H$-submodule $L$ of
  $M_H$, $M$ is the direct sum
  $ M=sum_(i=1)^m ⊕ g_i L, $
  where the ${g_i}$ form a set of representatives of the left cosets of $H$ in
  $G$. Then $M ≅ L^G$ as $K G$-modules.
]<lem:induced-module-coset-summands>
#proof[
  Using @eq:induced-module-direct-sum we verify at once that
  $ sum g_i ⊗ l_i mapsto sum g_i l_i $
  is a $K G$-isomorphism of $L^G$ onto $M$, and
  @lem:induced-module-coset-summands is proved.
]
Now let $G$ be the disjoint union of the left $R$-cosets $x_1 R,dots,x_q R$.
Then by @eq:induced-module-direct-sum, we can express $L^G$ as a direct sum of
$K$-subspaces
$ L^G=sum_(i=1)^q x_i ⊗ L. $
Focusing our attention on a fixed $(S,R)$-double coset $S a R$, we consider all
cosets $x_i R$ such that $x_i R subset S a R$. We may assume they are the cosets
$x_1 R,dots,x_h R$. Then
$ W=sum_(i=1)^h x_i ⊗ L $
#source(336)is an $S$-component of $L^G$ which depends only on the double coset
$S a R$ and not upon the coset representatives ${x_i}$ of $R$ in $G$; in fact,
if $x_i R=x'_i R$, then $W=sum_1^h x_i ⊗ L=sum_1^h x_i R ⊗ L=sum_1^h x'_i R ⊗ L
=sum_1^h x'_i ⊗ L$.

Next we observe that, for each coset $x_i R subset S a R$, there exists an
element $t_i in S$ such that
$ x_i R=t_i a R. $
Moreover, two cosets $t_i a R$ and $t_j a R$ are identical if and only if
$a^(-1) t_j^(-1) t_i a in R$, or alternately,
$ t_j^(-1) t_i in a R a^(-1) ∩ S. $
Therefore the ${t_i}$ belong to distinct left cosets of the subgroup
$ tilde(R)=a R a^(-1) ∩ S $
in $S$. For every $s in S$ we have $s a=t_i a r$ for some $r in R$; hence
$s in t_i tilde(R)$, and the ${t_i}$ form a full set of left coset
representatives of $tilde(R)$ in $S$. Returning to the $S$-module $W$, we have
$
  W=sum_(i=1)^h x_i R ⊗ L=sum_(i=1)^h t_i a R ⊗ L
  =sum_(i=1)^h t_i lr((a ⊗ L))
$
where $a ⊗ L$ is a left $a R a^(-1)$-module. Since $tilde(R) subset a R a^(-1)$,
$a ⊗ L$ is an $tilde(R)$-submodule of $W$, and by
Lemma~@lem:induced-module-coset-summands we have
$ W ≅ (a ⊗ L)_(tilde(R))^S. $
Summarizing our discussion, we have proved:

#statement("Subgroup Theorem", "th", italic: true)[
  Let $R$ and $S$ be subgroups of $G$, and let $L$ be a left $K R$-module, where
  $K$ is an arbitrary field. For each $(S,R)$-double coset $D=S a R$, $a ⊗ L$ is
  a left $K tilde(R)$-module for the subgroup
  $ tilde(R)=a R a^(-1) ∩ S $
  of $S$, and
  $ L(D)=(a ⊗ L)_(tilde(R))^S. $
  is a left $K S$-module which depends only on the double coset $D$. Moreover,
  $ (L^G)_S=sum_D L(D) quad ("direct sum") $
  #source(337)as left $K S$-modules, where the sum is taken over all
  $(S,R)$-double cosets $D$ in $G$.
  #idx("Subgroup theorem", target: [@th:mackey-subgroup])
]<th:mackey-subgroup>

The next two results are essentially corollaries of the subgroup theorem. Both
give information about the reduction of the tensor product $L_1^G ⊗ L_2^G$ of
two induced modules.

#statement("Tensor Product Theorem", "th", italic: true)[
  Let $H_1$ and $H_2$ be subgroups of $G$, and let $L_i$ be a left
  $K H_i$-module for $i=1,2$. Fix elements $x in G$ and $y in G$, and set
  $ H^((x,y))=x H_1 x^(-1) ∩ y H_2 y^(-1). $
  Let
  $
    L_1^((x))=x ⊗ L_1 subset L_1^G, quad
    L_2^((y))=y ⊗ L_2 subset L_2^G.
  $
  Then both $L_1^((x))$ and $L_2^((y))$ are $K H^((x,y))$-modules. Moreover, the
  induced module
  $ (L_1^((x)) ⊗ L_2^((y)))^G $
  depends only on the $(H_1,H_2)$-double coset $D$ of $G$ to which $x^(-1) y$
  belongs, and we have
  $
    L_1^G ⊗ L_2^G=sum_D (L_1^((x)) ⊗ L_2^((y)))^G
    quad ("direct sum")
  $
  where the sum is taken over all $(H_1,H_2)$-double cosets $D$ of $G$.
]<th:mackey-tensor-product>
#proof[
  We begin by providing a dictionary to translate objects in the present theorem
  to their counterparts in the subgroup theorem.
  #table(
    columns: 2,
    align: left,
    stroke: none,
    table.header([Tensor product theorem], [Subgroup theorem]),
    table.hline(),
    $G times G$, $G$,
    $H_1 times H_2$, $R$,
    [$G_0$ (diagonal subgroup of $G times G$)], $S$,
    $L_1 hash L_2$, $L$,
    table.hline(),
  )
  #idx("Tensor product theorem", "proof of")
  #idx("Tensor product", "of two induced modules")
  To the element $a$ in the subgroup theorem corresponds $(x,y) in G times G$,
  and to $tilde(R)$ corresponds the subgroup of $G times G$
  $ H^* lr((x,y))=(x,y)(H_1 times H_2)(x,y)^(-1) ∩ G_0 $
  which may be identified with
  $ H^((x,y))=x H_1 x^(-1) ∩ y H_2 y^(-1) subset G. $
  Now we have the task of identifying the $K H^* lr((x,y))$-module
  $ (x,y) ⊗ (L_1 hash L_2) subset (L_1 hash L_2)^(G times G) $
  #source(338)with the $K H^((x,y))$-module
  $ (x ⊗ L_1) ⊗ (y ⊗ L_2)=L_1^((x)) ⊗ L_2^((y)). $
  Clearly, there is a vector space isomorphism $phi$ which takes
  $(x,y) ⊗ (l_1 ⊗ l_2) in (x,y) ⊗ (L_1 hash L_2)$ onto $(x ⊗ l_1) ⊗ (y ⊗ l_2)$
  in $L_1^((x)) ⊗ L_2^((y))$. Then for $(x^*,y^*) in H^* lr((x,y))$, we have
  $ x^*=x h_1 x^(-1)=y^*=y h_2 y^(-1) $
  for some $h_1 in H_1$, $h_2 in H_2$, and
  $
    phi((x^*,y^*)[(x,y) ⊗ (l_1 ⊗ l_2)]) & =phi((x,y) ⊗ (h_1 l_1 ⊗ h_2 l_2)) \
                                        & =(x ⊗ h_1 l_1) ⊗ (y ⊗ h_2 l_2)
                                          =x^*((x ⊗ l_1) ⊗ (y ⊗ l_2)),
  $
  where $x^*$ is the element in $H^((x,y))$ corresponding to $(x^*,y^*)$ in
  $H^* lr((x,y))$. We have shown that to $(a ⊗ L)_(tilde(R))$ in the subgroup
  theorem corresponds the $H^((x,y))$-module $L_1^((x)) ⊗ L_2^((y))$. Finally,
  it is clear that $(x,y)$ and $(x_1,y_1)$ belong to the same
  $(G_0,H_1 times H_2)$-double coset in $G times G$ if and only if $x^(-1) y$
  and $x_1^(-1) y_1$ belong to the same $(H_1,H_2)$-double coset $D$ in $G$.
  With these preparations, the subgroup theorem now implies that
  $(L_1^((x)) ⊗ L_2^((y)))^G$ depends only on the $(H_1,H_2)$-double coset $D$
  to which $x^(-1) y$ belongs and that
  $
    ((L_1 hash L_2)^(G times G))_(G_0)
    ≅sum_D (L_1^((x)) ⊗ L_2^((y)))^G
  $
  as left $K G$-modules, where we have of course identified $G_0$ with $G$.
  Moreover, by @eq:outer-tensor-induction, we have
  $
    ((L_1 hash L_2)^(G times G))_(G_0)
    ≅(L_1^G hash L_2^G)_(G_0) ≅L_1^G ⊗ L_2^G
  $
  as left $K G$-modules, and the tensor product theorem is proved.
]
As a corollary, it is worthwhile stating the tensor product theorem as it
applies to representations.

#corollary[
  Let $H_1$ and $H_2$ be subgroups of $G$, and let $T_1$ and $T_2$ be
  representations of $H_1$ and $H_2$, respectively. Consider a fixed pair of
  elements $x in G$ and $y in G$. Then
  $ T_1^((x)):h mapsto T_1 lr((x^(-1) h x)), $
  and
  $ T_2^((y)):h mapsto T_2 lr((y^(-1) h y)) $
  both are representations of the subgroup
  $H^((x,y))=x H_1 x^(-1) ∩ y H_2 y^(-1)$ of $G$. Moreover, the induced
  representation $(T_1^((x)) ⊗ T_2^((y)))^G$ depends only on the
  $(H_1,H_2)$-double coset $D$ in $G$ to which $x^(-1) y$ belongs, and we have
  #source(339)
  $
    T_1^G ⊗ T_2^G ≅sum_D (T_1^((x)) ⊗ T_2^((y)))^G
    quad ("direct sum")
  $
  where the sum is taken over all $(H_1,H_2)$-double cosets $D$ in $G$.
]<cor:mackey-tensor-representations>

#statement("Intertwining Number Theorem", "th", italic: true)[
  Let $G,H_1,H_2,L_1,L_2$ satisfy the hypotheses of the tensor product theorem.
  For $(x,y) in G times G$, the intertwining number $i(L_1^((x)),L_2^((y)))$ of
  $K H^((x,y))$-modules defined in the preceding theorem depends only on the
  $(H_1,H_2)$-double coset $D$ in $G$ to which $x^(-1) y$ belongs, and will be
  denoted by $i(L_1,L_2,D)$. Then we have
  $ i(L_1^G,L_2^G)=sum_D i(L_1,L_2,D) $
  where the sum is taken over all $(H_1,H_2)$-double cosets $D$ in $G$.
]<th:mackey-intertwining-number>
#proof[
  By Theorems~@th:intertwining-number-invariants and
  @th:contragredient-induction, $i(L_1^G,L_2^G)$ is equal to the dimension of
  the space of invariants of the $K G$-module $(L_1^*)^G ⊗ L_2^G$. This
  dimension is, by Theorem~@th:mackey-tensor-product, the sum of the dimensions
  of the spaces of invariants of the modules $((L_1^*)^((x)) ⊗ L_2^((y)))^G$
  associated with the $(H_1,H_2)$-double cosets in $G$. It is immediate that
  $ (L_1^*)^((x)) ≅(L_1^((x)))^* $
  as $K H^((x,y))$-modules. Moreover, the dimension of the space of
  $G$-invariants of $((L_1^*)^((x)) ⊗ L_2^((y)))^G$ is equal to the dimension of
  the space of $H^((x,y))$-invariants of
  $(L_1^*)^((x)) ⊗ L_2^((y)) ≅ (L_1^((x)))^* ⊗ L_2^((y))$, by
  Exercise~@exc:induction-invariants-dimension. By
  Theorem~@th:intertwining-number-invariants, this dimension is precisely
  $i(L_1^((x)),L_2^((y)))$. Since $(L_1^((x)))^* ⊗ L_2^((y))$ depends only on
  the $(H_1,H_2)$-double coset $D$ to which $x^(-1) y$ belongs,
  $i(L_1^((x)),L_2^((y)))$ also depends only upon this coset. Putting our
  remarks together, we have proved Theorem~@th:mackey-intertwining-number.
  #idx("Intertwining number theorem", "proof of")
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  (Mackey.) Let $H$ be a subgroup of $G$; let $L$ be a left $K H$-module and $M$
  a left $K G$-module, where $K$ is an algebraically closed field such that
  $"char" K divides.not [G:1]$. Prove from @th:mackey-intertwining-number that
  $ i(L,M_H)=i(L^G,M). $
  From this result and @th:intertwining-number-multiplicity, prove the Frobenius
  reciprocity theorem~@th:frobenius-character-reciprocity.
]<exc:frobenius-reciprocity-homomorphisms>

#exercise[
  Prove that the restriction of an (induced) monomial representation to a
  subgroup is a direct sum of induced monomial representations, and prove a
  similar result for transitive permutation representations.
  #hint[@exc:restriction-induced-monomial][
    Use the subgroup theorem.
  ]<hint:restriction-induced-monomial>
]<exc:restriction-induced-monomial>
