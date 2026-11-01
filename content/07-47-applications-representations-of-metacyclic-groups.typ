#import "main-defs.typ": *
#import "statements.typ": *

== Applications: Representations of Metacyclic Groups
<sec:applications-representations-of-metacyclic-groups>
#idx(
  "Representations",
  "of metacyclic groups",
  target: [@sec:applications-representations-of-metacyclic-groups],
)

In this section we shall investigate the irreducible $K G$-modules for a
_metacyclic group_ $G$, that is, a group $G$ which contains a cyclic
#idx("Metacyclic group $G$", "definition of")
#idx(
  "Metacyclic groups, representations of",
  target: [@sec:applications-representations-of-metacyclic-groups],
)
#source(346)normal subgroup $A$ such that $G slash A$ is also cyclic. The
dihedral groups and the generalized quaternion groups defined in
§@sec:semidirect-products are examples of metacyclic groups. It is known that
#idx("Dihedral group")
#idx("Generalized quaternion groups")
any group of square-free order#idx("Square-free order group"), or more
generally, any group all of whose Sylow groups are cyclic#idx(
  "Group whose Sylow subgroups are cyclic",
), is a metacyclic group (see M. Hall [@bib:Hall1959, §9.4]).

The main tools will be the results of
§@sec:irreducibility-and-equivalence-of-induced-modules. Throughout this
section, $K$ always denotes an algebraically closed field whose characteristic
is either zero or prime to the order of $G$.

Now let us consider a group $G$ containing a cyclic normal subgroup $A=[a]$ of
order $m$ and with a cyclic factor group $G slash A=[b A]$ of order $s$. Then we
must have for some integer $r$,
$ b^(-1) a b=a^r $<eq:metacyclic-conjugation>
where $sigma:a^i -> b^(-1) a^i b$ is an automorphism of $A$. The powers of
$sigma$ are determined by
$ sigma^k (a)=a^(r^k)=b^(-k) a b^k. $<eq:metacyclic-automorphism-powers>
If $sigma$ has order $u$, then
$
  cases(
    r^k-1 equiv.not 0 quad (mod m) "," quad 1≤k≤u-1,
    r^u-1 equiv 0 quad (mod m).
  )
$
Finally we must have for some non-negative integers $s$ and $t$,
$ b^s=a^t. $<eq:metacyclic-power-relation>
The integers $m,s,r,u,t$ must satisfy the following additional conditions, as we
check easily from the definition:
$ (m,r)=1, $<eq:metacyclic-coprime-parameters>
$ m divides t(r-1), $<eq:metacyclic-compatible-power>
$
  u divides s, quad "and in particular," quad r^s-1 equiv 0 quad (mod m).
$<eq:metacyclic-automorphism-order>
Finally, we observe that the elements of $G$ can be expressed uniquely in the
form
$ g=a^i b^j, quad 0≤i≤m-1, 0≤j≤s-1. $<eq:metacyclic-normal-form>
The subgroup $[a]$ has exactly $m$ non-isomorphic one-dimensional modules
$L_i=K l_i$, $1≤i≤m$, where the action of $a$ on $L_i$ is given by
$ a l_i=zeta^i l_i, quad 1≤i≤m; $
here $zeta$ is a primitive $m$th root of 1.

In order to calculate the modules $L_i^G$, we note first that the left cosets
$1 A,b A,dots.c,b^(s-1) A$ are distinct. Then $L_i^G$ has a basis over $K$
consisting of the elements
$ #source(347)1⊗l_i,b⊗l_i,dots.c,b^(s-1)⊗l_i, $
and the actions of $a$ and $b$ on these basis elements are given as follows:
$
  b(b^k⊗l_i)=b^(k+1)⊗l_i, quad 0≤k≤s-1 \
  b(b^(s-1)⊗l_i)=1⊗a^t l_i=zeta^(i t)(1⊗l_i),
$
whereas by @eq:metacyclic-automorphism-powers, we have
$ a(b^k⊗l_i)=b^k⊗a^(r^k) l_i=zeta^(i r^k)(b^k⊗l_i). $
Let $bold(T)_i$ be the matrix representation of $A$ given by
$bold(T)_i lr((a))=zeta^i$. Then the induced matrix representation $bold(T)_i^G$
of $G$ computed with respect to the basis $lr({b^k⊗l_i})$ of $L_i^G$ maps $a$
and $b$ onto the following matrices:
$
  a -> bold(T)_i^G lr((a))=
  mat(
    zeta^i, , , , 0; , zeta^(i r), , , ; , , zeta^(i r^2), , ;
    , , , dots.down, ; 0, , , , zeta^(i r^(s-1))
  ),
$
$
  b -> bold(T)_i^G lr((b))=
  mat(
    0, ⋅, ⋅, ⋅, 0, zeta^(i t);
    1, , , , , 0; , 1, , , , dots.v; , , dots.down, , , dots.v;
    , , , dots.down, , ; 0, , , , 1, 0
  ).
$
Our first result concerns the irreducibility of $bold(T)_i^G$.

#claim[
  $bold(T)_i^G$ is irreducible if and only if
  $ r^j i equiv.not i quad (mod m), quad 1≤j≤s-1. $
]<prop:metacyclic-induced-irreducibility>
#proof[
  By Corollary~@cor:normal-subgroup-induction-irreducibility and
  Exercise~@exc:one-dimensional-equivalence, $bold(T)_i^G$ is irreducible if and
  only if for all $g=a^i b^j$ not in $[a]$, we have
  $ bold(T)_i lr((a))≠bold(T)_i lr((g^(-1) a g)). $
  The preceding equation becomes
  $
    zeta^i≠bold(T)_i lr((b^(-j) a b^j))
    =bold(T)_i lr((a^(r^j)))=zeta^(i r^j), quad 1≤j≤s-1,
  $
  which is identical with the condition stated in
  @prop:metacyclic-induced-irreducibility.
]
Next we apply Theorem~@th:mackey-induced-module-inequivalence to obtain a test
for the inequivalence of $bold(T)_i^G$ and $bold(T)_(i')^G$ for $i≠i'$,
$1≤i,i'≤m$.

#claim[
  Let $bold(T)_i^G$ and $bold(T)_(i')^G$ be irreducible. Then $bold(T)_i^G$ and
  $bold(T)_(i')^G$ are inequivalent if and only if we have
  $ #source(348)r^j i equiv.not i' quad (mod m), quad 0≤j≤s-1. $
]<prop:metacyclic-induced-inequivalence>
#proof[
  By Theorem~@th:mackey-induced-module-inequivalence, $bold(T)_i^G$ and
  $bold(T)_(i')^G$ are inequivalent if and only if for all $g∈G$,
  $ bold(T)_i lr((a))≠bold(T)_(i') lr((g^(-1) a g)), $
  and this is immediately seen to be equivalent to the condition stated in
  @prop:metacyclic-induced-inequivalence.
]
We are also interested in one-dimensional representations of $G$. By the results
of §@sec:definitions-and-examples-of-representations, these will be irreducible
representations of $G slash [G,G]$ where $[G,G]$ is the commutator group of $G$.
Our next result determines $[G,G]$.

#claim[
  The commutator group $[G,G]$ of $G$ is the subgroup $[a^(r-1)]$ of order
  $m slash (r-1,m)$ where $(r-1,m)$ is the G.C.D. of $r-1$ and $m$.
]<prop:metacyclic-commutator-subgroup>
#proof[
  Because every subgroup of a cyclic group is the set of all $h$th powers of the
  elements of the group for some $h$, it follows that every subgroup of $[a]$ is
  a characteristic subgroup; that is, it is sent into itself by all
  automorphisms of $[a]$. Therefore all subgroups of $[a]$ are normal in $G$
  since $[a] △ G$. Let $nu$ be the natural homomorphism of
  $G -> G slash [a^(r-1)]$. Applying $nu$ to @eq:metacyclic-conjugation we have
  $ nu(b)^(-1) nu(a) nu(b)=nu(a^r)=nu(a), $
  and it follows that $G slash [a^(r-1)]$ is abelian. Therefore
  $[G,G] subset [a^(r-1)]$. On the other hand, from @eq:metacyclic-conjugation
  we have
  $ [b^(-1),a]=b^(-1) a b a^(-1)=a^(r-1), $
  and hence $[a^(r-1)]=[G,G]$. Finally, it follows at once from the fact that
  $a$ has order $m$ that the order of $[a^(r-1)]$ is $m slash (r-1,m)$. This
  completes the proof of @prop:metacyclic-commutator-subgroup.
]
Now we are ready to state our main result.

#theorem[
  Every irreducible matrix representation of $G$ is either one dimensional or
  equivalent to one of the monomial representations $bold(T)_i^G$, $1≤i≤m$, if
  and only if, for each $i$ and $j$, $1≤i≤m$, $1≤j≤s-1$,
  $
    r^j i equiv i quad (mod m) "implies" r i equiv i quad (mod m).
  $<eq:metacyclic-orbit-condition>
]<th:metacyclic-irreducible-representations>
#proof[
  Assume first that @eq:metacyclic-orbit-condition holds, let
  $X=lr({1,dots.c,m})$, and let $phi:X -> X$ be defined by
  $ x -> r x (mod m), quad x∈X. $
  #source(349)Condition @eq:metacyclic-orbit-condition asserts that for each
  $j$, $1≤j≤s-1$, the maps $phi$ and $phi^j$ leave the same symbols fixed. If
  $R$ is the cyclic group generated by $phi$, then by
  @eq:metacyclic-automorphism-order $R$ is a finite group whose order divides
  $s$. From @eq:metacyclic-orbit-condition we conclude that the order of $phi$
  is either 1 or $s$.

  If $phi$ has order 1, then $r equiv 1 quad (mod m)$, and by
  @eq:metacyclic-conjugation $G$ is abelian. Then all the irreducible
  representations are one dimensional, and the theorem is proved.

  Now let $phi$ have order $s$. We partition the set $X$ into orbits relative to
  the transformation group $R$. The condition @eq:metacyclic-orbit-condition
  implies that every orbit contains either 1 or $s$ elements. The results
  @prop:metacyclic-induced-irreducibility and
  @prop:metacyclic-induced-inequivalence find a neat interpretation in terms of
  these orbits: @prop:metacyclic-induced-irreducibility states that
  $bold(T)_i^G$ is irreducible if and only if the orbit containing $i$ contains
  $s$ distinct elements, whereas @prop:metacyclic-induced-inequivalence asserts
  that if $i$ and $i'$ belong to orbits containing $s$ elements each, then
  $bold(T)_i^G$ and $bold(T)_(i')^G$ are inequivalent if and only if these
  orbits are disjoint.#idx("Disjoint orbits")

  Therefore the number of inequivalent irreducible representations among the
  $bold(T)_i^G$ is equal to the number of orbits containing $s$ elements. This
  number will be $(m-d) slash s$ where $d$ is the number of orbits containing
  exactly one element. It is easily seen that $d=(r-1,m)$. Therefore the number
  of distinct irreducible representations among the $bold(T)_i^G$, $1≤i≤m$, is
  exactly $(m-d) slash s$, and the sum of the squares of the degrees of these
  representations is
  $ ((m-d)s^2)/s. $
  On the other hand, the number of distinct one-dimensional representations is,
  by Example~@exm:one-dimensional-representations of
  §@sec:definitions-and-examples-of-representations, the order of
  $G slash [G,G]$ which is by @prop:metacyclic-commutator-subgroup, equal to
  $s d$. The sum of squares of the degrees of these representations is $s d$.
  Therefore the sum of the squares of the degrees of the inequivalent
  irreducible representations we have found so far is equal to
  $ ((m-d)s^2)/s+s d=m s=[G:1], $<eq:metacyclic-degree-squares>
  and it follows that these are all the irreducible representations of $G$.

  Suppose conversely that all the irreducible representations of $G$ either have
  degree one or are equivalent to one of the representations #source(
    350,
  )$bold(T)_i^G$, $1≤i≤m$. Then by @prop:metacyclic-commutator-subgroup there
  are $s d$ distinct one-dimensional representations. As before, there are
  exactly $d=(r-1,m)$ orbits in $X$ consisting of single elements. In order for
  formula @eq:metacyclic-degree-squares to hold, the remaining elements must
  split up into $(m-d) slash s$ distinct orbits, each containing $s$ distinct
  elements, and this implies the relation @eq:metacyclic-orbit-condition. This
  completes the proof of the theorem.
]

#corollary[
  Let $G$ be a metacyclic group with generators $a$ and $b$ satisfying the
  relations
  $ b^(-1) a b=a^r, quad b^s=a^t, quad a^m=1, quad m="order of" a, $
  where $(m,r)=1$, $m divides t(r-1)$, and $s$ is a prime. Then all the
  irreducible matrix representations of $G$ are either one dimensional or
  monomial representations $bold(T)^G$, where $bold(T)$ is a one-dimensional
  representation of the subgroup $[a]$ of $G$.
]<cor:prime-cyclic-quotient-monomial-representations>
#proof[
  Since the order of the automorphism $a -> b^(-1) a b$ of $[a]$ is a factor of
  $s$, either this automorphism is the identity and $G$ is abelian, or the order
  of the cyclic transformation group $R$ is equal to $s$. Since the number of
  elements in the orbit containing $x$ is equal to $[R:F_x]$ where
  $F_x=lr({psi∈R:psi(x)=x})$, it follows that @eq:metacyclic-orbit-condition
  holds, and the corollary is proved.
]

#corollary[
  Let $G$ be a metacyclic group satisfying the hypotheses of
  Corollary~@cor:prime-cyclic-quotient-monomial-representations. The number of
  distinct irreducible representations of $G$ is equal to
  $ s d+(m-d)/s $
  where $d=(r-1,m)$.
]<cor:metacyclic-irreducible-count>
This result is immediate from the proof of
Theorem~@th:metacyclic-irreducible-representations.

The question arises of what can be said about the irreducible $K G$-modules for
a group $G$ satisfying the hypotheses of this section, if the condition of
Theorem~@th:metacyclic-irreducible-representations is not satisfied. We shall
indicate a proof of the fact that _in all cases the irreducible modules of_ $G$
_are either one dimensional or components of modules_ $L^G$, _where_ $L$ _is a
one-dimensional module for the subgroup_ $A$. We consider the subgroup $G_1$ of
$G$ consisting of the identity element, and let $L_1$ be the unique
one-dimensional $G_1$-module. Then on the one hand, $L_1^G$ is isomorphic to the
left regular module #lmodule($K G$, $K G$), so that all the irreducible
$G$-modules #source(351)are components of $L_1^G$. On the other hand, by
Theorem~@th:transitivity-of-character-induction, we have
$ L_1^G ≅ (L_1^A)^G. $
Then $L_1^A=sum⊕M_i$ where the $M_i$ constitute all irreducible (and hence
one-dimensional) $A$-modules. Then, by @th:tensor-direct-sum, we have
$ L_1^G=sum⊕M_i^G, $
and our result follows from the theory of completely reducible modules
(§@sec:completely-reducible-modules).

We shall see later (§@sec:applications-induced-representations) that all the
irreducible representations of $G$ are monomial representations, but it is not
as easy to give them explicitly. Their determination has been given by P. Tucker
[@bib:Tucker1961].

We conclude this section with some examples to illustrate these theorems.

#illustration(title: [The Dihedral Group $D_m$])[
  In this case, the defining relations are (see §@sec:semidirect-products)
  #idx("Dihedral group", target: [@exm:dihedral-induced-representations])
  $ a^m=1, quad b^(-1) a b=a^(-1), quad b^2=1. $
  Since $s=2$, Corollary~@cor:prime-cyclic-quotient-monomial-representations
  applies. We have
  $ d=(r-1,m)=cases(1 & "if" m "is odd", 2 & "if" m "is even".) $
  Thus the number of one-dimensional representations is 2 if $m$ is odd and 4 if
  $m$ is even, whereas the number of distinct induced representations
  $bold(T)_i^G$ is $(m-1) slash 2$ if $m$ is odd and $(m-2) slash 2$ if $m$ is
  even. The matrices $bold(T)_i^G$ are given by
  $ a -> mat(zeta^i, 0; 0, zeta^(-i)), quad 1≤i≤m, $
  and
  $ b -> mat(0, 1; 1, 0). $
]<exm:dihedral-induced-representations>

#illustration(title: [The Generalized Quaternion Group $Q_m$])[
  #idx(
    "Generalized quaternion groups",
    target: [@exm:quaternion-induced-representations],
  )
  In this case, we have (see §@sec:semidirect-products) for the generators
  $a,b$,
  $ a^(2m)=1, quad b a b^(-1)=a^(-1), quad b^2=a^(-m). $
  Again $s=2$, and Corollary~@cor:prime-cyclic-quotient-monomial-representations
  applies. This time
  $ #source(352)d=(r-1,2m)=2, $
  so there are four one-dimensional representations and $m-1$ distinct induced
  representations $bold(T)_i^G$. The matrices $bold(T)_i^G$ are given by
  $ a -> mat(zeta^i, 0; 0, zeta^(-i)), $
  $ b -> mat(0, zeta^(-i m); 1, 0) $
  where $zeta$ is a primitive $2m$th root of 1.
]<exm:quaternion-induced-representations>

#illustration[
  Finally, we give an example of a metacyclic group which does not satisfy the
  hypothesis @eq:metacyclic-orbit-condition of
  Theorem~@th:metacyclic-irreducible-representations. The reader can verify that
  the group with two generators $a,b$ satisfying
  $ a^52=1, quad b^(-1) a b=a^3, quad b^6=1 $
  is such an example.
]<exm:metacyclic-short-nontrivial-orbits>

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $F_p$ be the finite field of $p$ elements where $p$ is a prime. Let $G$ be
  the group of all $2×2$ triangular matrices
  $ mat(a, b; 0, a^(-1)), quad a∈F_p, a≠0, b∈F_p. $
  Determine all the irreducible representations of $G$ in the field of complex
  numbers. (It goes without saying that the results of this section have
  something to do with the problem.)
]<exc:triangular-special-linear-representations>

#exercise[
  Apply the tensor product theorem to obtain the irreducible components of the
  tensor product of two irreducible representations of the dihedral group.
]<exc:dihedral-tensor-product-components>
