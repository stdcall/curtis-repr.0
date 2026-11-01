#import "main-defs.typ": *
#import "statements.typ": *

== A Second Application: Multiplicity-free Representations
<sec:a-second-application-multiplicity-free-representations>
#idx(
  "Representations",
  "multiplicity free",
  target: [@sec:a-second-application-multiplicity-free-representations],
)

In this section, we apply the intertwining number theorem to prove a theorem due
to Mackey [@bib:Mackey1958a] which gives a sufficient condition for the tensor
product of two irreducible $K G$-modules to be multiplicity-free in the sense of
the following definition. As in
§@sec:applications-representations-of-metacyclic-groups, we assume that $K$ is
algebraically closed, and $"char" K divides.not [G:1]$.

#definition[
  A left $K G$-module $M$ is said to be _multiplicity-free_ if every irreducible
  component of $M$ appears exactly once in a direct decomposition of $M$ into
  irreducible submodules.
  #idx(
    "Multiplicity-free representations",
    target: [@def:multiplicity-free-module],
  )
]<def:multiplicity-free-module>

#theorem(title: [Mackey])[
  #source(353)Let $G$ be a group containing an abelian normal subgroup $A$ of
  index two. Then the tensor product of any two irreducible $G$ modules is
  multiplicity-free.
]<th:abelian-index-two-multiplicity-free-tensor>
#idx("Mackey theorem", target: [@th:abelian-index-two-multiplicity-free-tensor])
#proof[
  From what has been said at the end of the previous section, every irreducible
  $K G$-module is either one dimensional or a component of a module $L^G$ where
  $L$ is a one-dimensional $A$-module. Because the modules $L^G$ are two
  dimensional, the irreducible $K G$-modules are therefore either one
  dimensional or of the form $L^G$, for a one-dimensional $K A$-module $L$. For
  the rest of the proof we use the language of representations.

  We have three cases to consider: the tensor product of two one-dimensional
  representations, the tensor product of a one-dimensional representation with
  an irreducible two-dimensional one, and the tensor product of two irreducible
  two-dimensional representations.

  In the first case, the tensor product is again one dimensional and hence
  irreducible.

  For the second case, we shall prove that the tensor product of an irreducible
  two-dimensional representation $U$ by a one-dimensional representation $S$ of
  a group $G$ is always irreducible and hence multiplicity-free. To show this
  let $M$ be the space of $U$ and $L=K l$ the space of $S$. Then every element
  of $M⊗L$ can be expressed uniquely in the form $m⊗l$ with $m∈M$. If $U⊗S$ is
  reducible, for some non-zero $m⊗l∈M⊗L$ we have
  $ (U⊗S)(g)(m⊗l)=xi(g)(m⊗l)=U(g)m⊗S(g)l=U(g)S(g)(m⊗l) $
  where $xi(g),S(g)∈K$. Comparing these expressions, we obtain
  $U(g)m=S(g)^(-1) xi(g)m$, $g∈G$, contrary to the assumption that $U$ is
  irreducible.

  As preparation for the final case, we recall that an irreducible
  two-dimensional representation $U$ of $G$ has the form $T^G$ where $T$ is a
  one-dimensional representation of $A$. Let $g_0∈G$, $g_0∉A$. Then every
  element of $G$ not in $A$ belongs to the coset $g_0 A$. Since $A$ is abelian,
  for every $g∉A$ and all $a∈A$, we have
  $ g^(-1) a g=g_0^(-1) a g_0. $<eq:abelian-index-two-conjugation>
  By Corollary~@cor:normal-subgroup-induction-irreducibility $T^G$ is
  irreducible if and only if $T≠T^((g))$ for all $g∈G$, $g∉A$, where
  $T^((g)) lr((a))=T(g^(-1) a g)$, $a∈A$. By @eq:abelian-index-two-conjugation
  the irreducibility of $T^G$ is equivalent to the single statement
  $ T≠T^((g_0)). $<eq:abelian-index-two-induced-criterion>

  #source(354)We now consider the tensor product $T_1^G⊗T_2^G$ of two
  irreducible induced representations where $T_1$ and $T_2$ are one-dimensional
  representations of $A$. By @eq:abelian-index-two-induced-criterion we have
  $
    T_1≠T_1^((g_0)), quad T_2≠T_2^((g_0)).
  $<eq:abelian-index-two-distinct-conjugates>
  By the tensor product theorem, we obtain
  $ T_1^G⊗T_2^G=(T_1⊗T_2)^G⊕(T_1⊗T_2^((g_0)))^G, $
  whereas the intertwining number theorem asserts that
  $
    i((T_1⊗T_2)^G,(T_1⊗T_2^((g_0)))^G)
    &=i(T_1⊗T_2,T_1⊗T_2^((g_0))) \
    &quad +i(T_1⊗T_2,(T_1⊗T_2^((g_0)))^((g_0))).
  $<eq:abelian-index-two-tensor-disjointness>
  Since the representations $T_1$ and $T_2$ are one dimensional, the tensor
  products $T_1⊗T_2$, etc., can be regarded as ordinary products of the
  functions. By @eq:abelian-index-two-distinct-conjugates, we have
  $ T_1 T_2≠T_1 T_2^((g_0)) $
  and
  $ T_1 T_2≠(T_1 T_2^((g_0)))^((g_0)) $
  since $g_0^2∈A$ implies $(T_2^((g_0)))^((g_0))=T_2$ and
  $ (T_1 T_2^((g_0)))^((g_0))=T_1^((g_0)) T_2. $
  Therefore, both intertwining numbers on the right side of
  @eq:abelian-index-two-tensor-disjointness are zero, and we conclude, by
  @eq:abelian-index-two-tensor-disjointness, that $T_1^G⊗T_2^G$ is
  multiplicity-free, provided that the summands $(T_1⊗T_2)^G$ and
  $(T_1⊗T_2^((g_0)))^G$ are themselves multiplicity-free. We shall prove more
  generally that for any one-dimensional representation $T$ of $A$, $T^G$ is
  always multiplicity-free. In fact, by the intertwining number theorem,
  $ i(T^G,T^G)=i(T,T)+i(T,T^((g_0))) $
  which is either 1 if $T^G$ is irreducible, or 2 if $T=T^((g_0))$. But when
  $T^G$ is reducible, the components are equivalent if and only if
  $i(T^G,T^G)=4$. Therefore $T^G$ is multiplicity-free in all cases, and
  Theorem~@th:abelian-index-two-multiplicity-free-tensor is proved.
]
We remark that the dihedral groups and the generalized quaternion groups all
satisfy the hypotheses of
Theorem~@th:abelian-index-two-multiplicity-free-tensor.
#idx("Dihedral group")
#idx("Generalized quaternion groups")
