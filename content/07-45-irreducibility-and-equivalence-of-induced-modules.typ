#import "main-defs.typ": *
#import "statements.typ": *

== Irreducibility and Equivalence of Induced Modules
<sec:irreducibility-and-equivalence-of-induced-modules>
#idx(
  "Mackey theorem",
  target: [@sec:irreducibility-and-equivalence-of-induced-modules],
)

#source(340)In this section we apply the intertwining number theorem to
investigate when the irreducibility of $L$ implies the irreducibility of $L^G$,
and also when two induced modules $L_1^G$ and $L_2^G$ are isomorphic. These
problems were studied by Shoda [@bib:Shoda1933] and Mann [@bib:Mann1937].
#idx(
  "Irreducibility of induced modules",
  target: [@sec:irreducibility-and-equivalence-of-induced-modules],
)
#idx(
  "Induced modules",
  "irreducibility of",
  target: [@sec:irreducibility-and-equivalence-of-induced-modules],
)
#idx(
  "Equivalence",
  "of induced modules",
  target: [@sec:irreducibility-and-equivalence-of-induced-modules],
)
#idx(
  "Induced modules",
  "equivalence of",
  target: [@sec:irreducibility-and-equivalence-of-induced-modules],
)
We shall assume that the base field $K$ is algebraically closed and that
$"char" K divides.not [G:1]$. Because of these assumptions, all modules involved
are completely reducible, and the basic result concerning intertwining numbers
[Theorem~@th:intertwining-number-multiplicity] is available.

#definition[
  Two completely reducible left $K G$-modules (or representations) $L_1$ and
  $L_2$ are said to be _disjoint_ if they have no composition factors in common.
  #idx("Disjoint modules", target: [@def:disjoint-modules])
]<def:disjoint-modules>
From @cor:intertwining-number-additivity and
@th:intertwining-number-multiplicity, we see that $L_1$ and $L_2$ are disjoint
if and only if $i(L_1,L_2)=0$. (See also
Exercise~@exc:nonzero-hom-common-composition-factor.) We also recall that $L$ is
irreducible if and only if $i(L,L)=1$. From
§@sec:the-tensor-product-theorem-and-the-intertwining-number-theorem, we recall
that for a $K H$-module $L$, $L^((x))$ denotes the $K(x H x^(-1))$-module
$x ⊗ L subset L^G$; and that if $H^((x))$ is the subgroup $H ∩ x H x^(-1)$ of
$H$, then $L_(H^((x)))$ is the restriction of $L$ to $K H^((x))$.

#theorem[
  Let $L$ be an irreducible left $K H$-module where $H$ is a subgroup of $G$.
  Then $L^G$ is irreducible if and only if for all $x ∉ H$, the
  $K H^((x))$-modules $L_(H^((x)))$ and $(x ⊗ L)_(H^((x)))$ are disjoint, where
  $H^((x))=x H x^(-1) ∩ H$.
]<th:mackey-irreducible-induced-module>
#proof[
  By Theorem~@th:mackey-intertwining-number we have
  $ i(L^G,L^G)=sum_D i(L,L,D)=sum_D i(L^((x)),L^((y))) $
  <eq:induced-module-self-intertwining>
  where the sum is taken over all $(H,H)$-double cosets $D$ in $G$. Taking $y=1$
  in the tensor product theorem, the subgroup $H^((x,y))$ in that theorem
  becomes $H^((x))=x H x^(-1) ∩ H$, whereas $L^((y))$ becomes $L_(H^((x)))$. For
  the double coset $D=H$, we have $i(L,L,H)=i(L,L)=1$ because $L$ is
  irreducible. By @eq:induced-module-self-intertwining, $i(L^G,L^G)=1$ if and
  only if $i(x ⊗ L,L)=0$ for every $x ∉ H$, and this proves
  Theorem~@th:mackey-irreducible-induced-module.
]

Because of the practical importance of
Theorem~@th:mackey-irreducible-induced-module for purposes of computation, we
shall restate the theorem and work out several corollaries in terms of
representations.

#theorem-variant[@th:mackey-irreducible-induced-module][
  Let $T$ be an irreducible representation of a subgroup $H$ of $G$. Then $T^G$
  is irreducible if and only if for all $x ∉ H$, the representations
  $T^((x)):h mapsto T(x^(-1) h x)$ and $T_(H^((x)))$ are disjoint
  representations of the subgroup $H^((x))=x H x^(-1) ∩ H$ of $G$.
]<th:mackey-irreducible-induced-representation>

#source(341)Applying this to the case of a one-dimensional representation of
$H$, we obtain the following criterion for irreducibility of monomial
representations:

#corollary(title: emph[Shoda [@bib:Shoda1933]])[
  Let $T$ be a one-dimensional representation of $H$. Then the induced monomial
  representation $T^G$ of $G$ is irreducible if and only if, for each $x ∉ H$,
  there exists $y in x H x^(-1) ∩ H$ such that $T(y) != T(x^(-1) y x)$.
  #idx(
    "Induced monomial representation",
    target: [@cor:monomial-irreducibility],
  )
]<cor:monomial-irreducibility>
The test becomes even simpler if $H$ happens to be a normal subgroup. In fact,
we have

#corollary[
  Let $H △ G$, and let $T$ be an irreducible representation of $H$. Then the
  induced representation $T^G$ is irreducible if and only if, for all $x ∉ H$,
  the representations $T$ and $T^((x)):h mapsto T(x^(-1) h x)$ of $H$ are
  disjoint.
]<cor:normal-subgroup-induction-irreducibility>

Of equal importance with Theorem~@th:mackey-irreducible-induced-module is the
following test for isomorphism of induced modules, whose proof is almost
identical with the proof of Theorem~@th:mackey-irreducible-induced-module and is
left to the reader:

#theorem[
  Let $H_1$ and $H_2$ be subgroups of $G$, and let $L_i$ be an irreducible
  $K H_i$-module, $i=1,2$, such that each induced module $L_i^G$ is irreducible.
  Then $L_1^G$ and $L_2^G$ are not $K G$-isomorphic if and only if, for all
  $x in G$, the $K H^((x))$-modules $x ⊗ L_1$ and $L_2$ are disjoint, where
  $H^((x))=x H_1 x^(-1) ∩ H_2$.
]<th:mackey-induced-module-inequivalence>
