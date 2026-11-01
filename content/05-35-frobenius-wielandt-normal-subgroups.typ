#import "main-defs.typ": *
#import "statements.typ": *

#heading(level: 2)[
  The Frobenius-Wielandt Theorem on the Existence of Normal Subgroups in a Group
]<sec:frobenius-wielandt-normal-subgroups>

#idx(
  "Frobenius-Wielandt theorem, existence of normal subgroups in a group",
  target: [@sec:frobenius-wielandt-normal-subgroups],
)
#idx(
  "Existence of normal subgroups in a group",
  target: [@sec:frobenius-wielandt-normal-subgroups],
)
The construction of normal subgroups of a finite group $G$ is one of the central
problems in group theory. A famous theorem due to Frobenius enables us, under
certain conditions, to show the existence of a normal subgroup with preassigned
factor group. In this section we shall give Wielandt's generalization of
Frobenius' theorem, the proof of which will use the theory of group characters.

Let us begin with some notation. Let $G$ be a finite group whose irreducible
characters in the complex field $K$ are $zeta^((1)),dots,zeta^((s))$, where
$zeta^((1))$ is the 1-character. By a _class function_ on $G$ is meant a map
$phi:G -> K$ such that $phi(g)$ depends only upon the conjugate class of $g$.
#idx("Class function")
Since there are $s$ classes, the set of all class functions on $G$ forms an
$s$-dimensional vector space over $K$. By @prop:group-character-class-function
and @th:irreducible-characters-independent, $zeta^((1)),dots,zeta^((s))$ are
class functions which are linearly independent over $K$, and thus constitute a
$K$-basis for this vector space.

For any subset $S$ of $G$, let $G-S$ denote the set of elements in $G$ which are
not in $S$. Further define
$ t^s=s^(-1) t s, quad s,t in G, $
#source(254)and
$ (G-S)^x={y^x:y in G-S}. $
We may now state Frobenius' theorem.

#theorem(title: [Frobenius [@bib:Frobenius1901b]])[
  Let $H$ be a subgroup of $G$ such that
  $ H ∩ H^t=1 quad "for all" t in G-H. $<eq:frobenius-complement-intersections>
  Set
  $ G^*=G-union.big_(s in G) (H-1)^s. $<eq:frobenius-normal-kernel-set>
  Then $G^* △ G$, and we have
  $ H ∩ G^*=1, quad H G^*=G, quad G slash G^* ≅ H. $
  <eq:frobenius-normal-kernel-complement>
  [The first two relations in @eq:frobenius-normal-kernel-complement obviously
  imply the third. The formulas @eq:frobenius-normal-kernel-complement assert
  that $G$ is the semi-direct product of $G^*$ and $H$.]
  #idx("Frobenius theorem", target: [@th:frobenius-normal-kernel])
]<th:frobenius-normal-kernel>

We shall prove here the following generalization.

#theorem(title: [Wielandt [@bib:Wielandt1958]])[
  Let $H^* △ H subset G$ be groups such that
  $ H ∩ H^t subset H^* quad "for all" t in G-H. $
  <eq:wielandt-complement-intersections>
  Then there is a unique solution $G^*$ of the equations
  $ G^* △ G, quad H ∩ G^*=H^*, quad H G^*=G. $
  <eq:wielandt-normal-kernel-equations>
  Indeed $G^*$ coincides with the subset of $G$ given by
  $ S=G-union.big_(g in G) (H-H^*)^g. $<eq:wielandt-normal-kernel-set>
  #idx("Wielandt theorem", target: [@th:wielandt-normal-kernel])
]<th:wielandt-normal-kernel>

(The existence of $G^*$ was shown by Grün [@bib:Grun1948] under the assumption
that $H slash H^*$ is solvable. Additional results are contained in a paper of
D. G. Higman [@bib:Higman1953].)

We begin the proof with a pair of lemmas. Throughout this section, “character”
will mean “character of a representation by matrices over $K$.”

#lemma[
  Let $H^* △ H subset G$ be groups such that
  @eq:wielandt-normal-kernel-equations holds for some $G^*$. Then we have
  #case-list(
    numbering: "(i)",
    [#case[$G slash G^* ≅ H slash H^*$.]<case:normal-complement-quotient>],
    [#case[Every character of $H$ which is constant on $H^*$ can be extended to
      a character of $G$ constant on
      $G^*$.]<case:normal-complement-character-extension>],
    [#case[If $F$ is a group such that $H subset F subset G$, then there exists
      a subgroup $F^* △ F$ such that
      #source(255)
      $
        H ∩ F^*=H^*, quad H F^*=F.
      $]<case:normal-complement-intermediate-group>],
  )
]<lem:normal-complement-character-extension>
#proof[
  The homomorphism theorems easily imply @case:normal-complement-quotient. Now
  let $bold(T)$ be a representation of $H$ (by matrices over $K$) with character
  $tau$, and let $tau(h)=tau(1)$ for $h in H^*$. Then $bold(T)(h)=bold(T)(1)$
  for all $h in H^*$, by Exercise~@exc:character-degree-identity-matrix. Extend
  $bold(T)$ to a representation of $G$ by setting
  $ bold(T)(g)=bold(T)(h), quad g in G,h in H, $
  where $g G^*$ and $h H^*$ correspond to each other in the isomorphism
  @case:normal-complement-quotient. Then the character of $bold(T)$ on $G$ is
  the desired extension of $tau$. Finally we set $F^*=G^* ∩ F$ and easily verify
  @case:normal-complement-intermediate-group.
]

A partial converse of the first lemma, essentially due to Frobenius, is the
following:

#lemma[
  Let $H^* △ H subset G$ be groups, and $S$ any subset of $G$ containing $1$.
  Suppose that every irreducible character $psi$ of $H$ which is constant on
  $H^*$ can be extended to a character of $G$ constant on $S$. Then there exists
  a subgroup $G^* △ G$ such that
  $ G^* supset S, quad H ∩ G^*=H^*. $
  [However, $H G^*=G$ need not hold, as may be seen from the example where $G$
  is cyclic of order $p^2$ ($p$ a prime), $H$ is its subgroup of order $p$, and
  $H^*=S=(1)$.]
  #idx("Character", "of $G$ constant on $S$")
]<lem:character-extensions-normal-kernel>
#proof[
  The irreducible characters $psi$ of $H$ which are constant on $H^*$ are in
  one-to-one correspondence with the irreducible characters $tilde(psi)$ of
  $H slash H^*$, according to the rule
  $ psi(h)=tilde(psi)(h H^*), quad h in H. $
  The character $tilde(chi)$ of the regular representation of $H slash H^*$ can
  be expressed as a sum of irreducible characters $tilde(psi)_i$, say
  $ tilde(chi)=a_1 tilde(psi)_1+dots+a_r tilde(psi)_r, quad a_i in Z. $
  Then
  $ chi=a_1 psi_1+dots+a_r psi_r $
  is a character of a representation of $H$ which is constant on $H^*$ by
  Exercise~@exc:character-degree-identity-matrix. By the hypothesis, each
  $psi_i$ can be extended to a character $psi'_i$ of $G$ which is constant on
  $S union H^*$. Let $bold(T)$ be the representation of $G$ whose character is
  $a_1 psi'_1+dots+a_r psi'_r$. Then $bold(T)$ is constant on $S union H^*$ by
  Exercise~@exc:character-degree-identity-matrix, and for $h in H$,
  $bold(T)(h)=I$ #source(256)implies $h in H^*$, since $tilde(chi)$ is the
  character of a faithful representation of $H slash H^*$. Now define
  $ G^*={g in G:bold(T)(g)=I}. $
  Then $G^* △ G$, $H ∩ G^*=H^*$, and $S subset G^*$. This proves the lemma.
]

#proof(head: none)[
  Now let us start the proof of Wielandt's theorem. We are given groups
  $H^* △ H subset G$ for which @eq:wielandt-complement-intersections holds. The
  theorem is trivially true for the case $H^*=H$ since then $G^*$ must be $G$.
  For the remainder of the proof, we may assume that $H^*$ is a proper subgroup
  of $H$. We show first the uniqueness of the solution $G^*$, if there is a
  solution. For suppose $G^*$ satisfies @eq:wielandt-normal-kernel-equations;
  then on the one hand $H ∩ G^*=H^*$ implies that $(H-H^*) ∩ G^*$ is empty,
  whence also
  $ (H-H^*)^g ∩ G^* $
  is empty for each $g in G$, and so $G^* subset S$. On the other hand, we note
  that from @eq:wielandt-complement-intersections we may deduce that
  $ (H-H^*)^x, quad (H-H^*)^y $
  either coincide or are disjoint, according to whether or not $y in H x$. Hence
  the number of elements in $S$ is
  $ [G:1]-[G:H]([H:1]-[H^*:1]); $
  that is, $S$ contains $[G:H][H^*:1]$ elements. But $G slash G^* ≅ H slash H^*$
  shows that
  $ [G:H][H^*:1]=[G^*:1], $
  so $S$ contains $[G^*:1]$ elements, and thus $G^*=S$.

  Second, we turn to the more difficult “existence” part of the theorem, and
  shall show that every irreducible character $psi$ of $H$ constant on $H^*$ may
  be extended to a character of $G$ constant on $S$. The result is clear when
  $psi$ is the 1-character $psi^((1))$, so we exclude this case hereafter. Let
  $chi$ be a (complex-valued) class function on $G$ which extends $psi$ and
  which is constant on $S$. Then necessarily
  $ chi(g)=cases(psi(1) & quad g in S, psi(g^(x^(-1))) & quad g in (H-H^*)^x). $
  Conversely the above serves to define a class function on $G$ which is
  constant on $S$ and extends $psi$. We wish to show that $chi$ is indeed a
  character of $G$, and to do this we shall make use of the orthogonality
  relations. Set
  $ omega=chi-t, quad t=chi(1)=psi(1), $
  #source(257)so that $omega$ is also a class function, and is given by
  $ omega(g)=cases(0 & quad g in S, psi(g^(x^(-1)))-t & quad g in (H-H^*)^x). $
  Now we may write $omega$ as a $K$-linear combination of the irreducible
  characters $zeta^((1)),dots,zeta^((s))$ of $G$, say
  $ omega=a_1 zeta^((1))+dots+a_s zeta^((s)), quad a_i in K. $
  The orthogonality relations yield
  $ a_i=[G:1]^(-1) sum_(g in G) omega(g) overline(zeta^((i))(g)). $
  Since $omega$ vanishes on $S$ and is a class function, we have
  $
    a_i & =[G:1]^(-1) sum_(g in G-S) omega(g) overline(zeta^((i))(g))
          =[G:1]^(-1) sum_(x in G, x "mod" H)
          sum_(g in (H-H^*)^x) omega(g) overline(zeta^((i))(g)) \
        & =[G:1]^(-1) [G:H] sum_(g in H-H^*) omega(g) overline(zeta^((i))(g)),
  $
  so that
  $
    a_i=[H:1]^(-1) sum_(g in H) omega(g) overline(zeta^((i))(g)),
    quad 1 <= i <= s.
  $
  In particular,
  $ a_1=[H:1]^(-1) sum_(g in H) (psi(g)-t)=-t $
  since $psi$ is not the 1-character of $H$.

  From the orthogonality relations on $H$ and the fact that $omega bar.v H$ and
  $zeta^((i)) bar.v H$ are $Z$-linear combinations of characters of $H$, it
  follows that all the coefficients $a_i in Z$. Further, from
  $omega=sum a_i zeta^((i))$ we have
  $
    sum_(i=1)^s a_i^2 & = [G:1]^(-1) sum_(g in G) abs(omega(g))^2
                        =[H:1]^(-1) sum_(h in H) abs(omega(h))^2 \
                      & =t^2+1,
  $
  the second equality holding because $omega$ vanishes on $S$ and is a class
  function, and the last equality following from the fact that
  $ omega bar.v H=psi-t dot psi^((1)). $
  But we know that $a_1=-t$ and that $sum a_i^2=t^2+1$, and so, for $i>1$, all
  but one $a_i=0$, and that exceptional $a_i$ is $±1$. Hence
  $ omega=±zeta-t zeta^((1)) $
  #source(258)where $zeta$ is an irreducible character of $G$,
  $zeta != zeta^((1))$, and so $chi=±zeta$. Since $chi(1)=t>0$, we conclude that
  $chi=zeta$, and we have shown that $chi$ is a character of $G$.#footnote(
    numbering: _ => "†",
  )[
    Another way of proving that $chi$ is a character on $G$ is by means of
    induced characters; see the proof due to Witt (for the case $H^*=1$) given
    in Speiser [@bib:Speiser1937].
  ]

  The above discussion has shown that every irreducible character of $H$ which
  is constant on $H^*$ may be extended to a character of $G$ constant on $S$. By
  Lemma~@lem:character-extensions-normal-kernel, it follows that there exists a
  subgroup $G^* △ G$ such that
  $ G^* supset S, quad H ∩ G^*=H^*. $
  To complete the proof, we need show only that $H G^*=G$. But
  $
    [H G^*:1] & =frac([H:1][G^*:1], [H^*:1]) >= frac([H:1][S:1], [H^*:1]) \
              & =frac([H:1][G:H][H^*:1], [H^*:1])=[G:1],
  $
  where $[S:1]="number of elements in" S$. Thus $H G^*=G$, and Wielandt's
  theorem is proved.
]

We leave as an exercise to the reader the deduction of the following formulation
of the Wielandt-Frobenius theorem in terms of permutation groups:

#corollary[
  Let $G$ be a transitive permutation group on the symbols $x_1,dots,x_n$, and
  let
  $ H={g in G:g x_1=x_1}. $
  Let
  $ V={g in H:g x_i=x_i "for at least one" i>1}, $
  and suppose that $V$ generates the subgroup $H^*$ of $H$. Then $G$ contains
  exactly one transitive normal subgroup $G^*$ such that $G^* ∩ H=H^*$.
  #idx(
    "Wielandt-Frobenius theorem, permutation groups",
    target: [@cor:wielandt-permutation-normal-kernel],
  )
]<cor:wielandt-permutation-normal-kernel>

Let us observe now that if $H != N_G lr((H))$, the normalizer of $H$ in $G$, we
may choose $t in N_G lr((H))$ such that $t in G-H$. For this $t$, we have
$ H ∩ H^t=H, $
and so @eq:wielandt-complement-intersections can only hold when $H^*=H$. Thus
the only time the Frobenius-Wielandt theorem can be used is when $H$ coincides
with #source(259)its own normalizer. We shall generalize
Theorem~@th:wielandt-normal-kernel still further so as to be able to obtain
non-trivial results even when $H != N_G lr((H))$.

#theorem(title: [Wielandt [@bib:Wielandt1958]])[
  Let $H^* △ H subset G$ be groups, and set $F=N_G lr((H))$. Assume that
  $ ([F:H],[H:H^*])=1 $
  and that
  $ H ∩ H^t subset H^* quad "for all" t in G-F. $
  Then there is at most one solution $G^*$ of
  $ G^* △ G, quad H ∩ G^*=H^*, quad H G^*=G. $
  <eq:generalized-wielandt-normal-kernel-equations>
  Such a solution exists if and only if there is a solution $F^*$ of
  $ H^* subset F^* △ F, quad [F:F^*]=[H:H^*]. $
  <eq:normalizer-wielandt-kernel-equations>
  This latter set of equations has at most one solution. From a solution $F^*$
  of @eq:normalizer-wielandt-kernel-equations one obtains a solution $G^*$ of
  @eq:generalized-wielandt-normal-kernel-equations by setting
  $ G^*=G-union.big_(x in G) (F-F^*)^x. $<eq:generalized-wielandt-kernel-set>
  #idx("Wielandt theorem", target: [@th:generalized-wielandt-normal-kernel])
]<th:generalized-wielandt-normal-kernel>
#proof[
  If $F^*$ satisfies @eq:normalizer-wielandt-kernel-equations, then $[F:H F^*]$
  divides both $[F:F^*]$ and $[F:H]$; hence $[F:H F^*]=1$. But then
  $ [H:H ∩ F^*]=[H F^*:F^*]=[F:F^*]=[H:H^*], $
  and since $H^* subset H ∩ F^*$, we conclude that
  $ H ∩ F^*=H^*, $
  and therefore $H^* △ F$. In that case we may form the factor group
  $F slash H^*$, and notice that $F^* slash H^*$ is a normal subgroup of
  $F slash H^*$, whose index $[F:F^*]$ ($=[H:H^*]$) and order $[F^*:H^*]$
  ($=[F:H]$) are relatively prime. It then follows (see
  Exercise~@exc:coprime-normal-subgroup) that the subgroup $F^* slash H^*$ is
  uniquely determined in $F slash H^*$, and so there is at most one $F^*$
  satisfying @eq:normalizer-wielandt-kernel-equations.

  Suppose now that $F^*$ is a solution of
  @eq:normalizer-wielandt-kernel-equations, and let us show that
  $ F ∩ F^t subset F^* quad "for all" t in G-F. $
  For let $t in G-F$, $x in F ∩ F^t$, and set
  $ i=[F:H], quad j=[H:H^*]=[F:F^*]. $
  Since $x in F$ we have $x^i in H$; likewise $x^i in H^t$, and so
  $x^i in H ∩ H^t subset H^* subset F^*$. On the other hand $x^j in F^*$. Thus
  also $x in F^*$, since #source(260)$[F:H]$ and $[H:H^*]$ are relatively prime.

  We may therefore apply Theorem~@th:wielandt-normal-kernel to deduce the
  existence of a subgroup $G^*$ of $G$ satisfying
  $ G^* △ G, quad F ∩ G^*=F^*, quad F G^*=G, $
  and $G^*$ is given by @eq:generalized-wielandt-kernel-set. We find readily
  that $G^*$ satisfies @eq:generalized-wielandt-normal-kernel-equations.

  Finally we must show that there is at most one solution $G^*$ of
  @eq:generalized-wielandt-normal-kernel-equations. For let $G^*$ be any such
  solution and set $F^*=F ∩ G^*$. We have
  $ H^* subset H subset F, quad H^* subset G^*, $
  so
  $ H^* subset F ∩ G^*=F^*. $
  Certainly $H^* △ F^*$. Finally,
  $ G=H G^* subset F G^* subset G, $
  so that $F G^*=G$, and we have $[F:F^*]=[G:G^*]=[H:H^*]$. Thus $F^*$ is the
  unique solution of @eq:normalizer-wielandt-kernel-equations, and so $G^*$ must
  be given by @eq:generalized-wielandt-kernel-set. This completes the proof.
]

As an application of this result, let us consider the problem of determining the
number of solutions of
$ x^n=1, quad x in G, $
where $n$ is some fixed divisor of $[G:1]$. We shall show later
(§@sec:applications), by using induced characters, that the number of solutions
is a multiple of $n$ (see also M. Hall [@bib:Hall1959], pp.136,137). It has been
conjectured that if there are exactly $n$ solutions, then the set $S$ of these
solutions is a subgroup of $G$. (In this case $S$ would automatically be a
normal subgroup of $G$.) As a step toward answering this question, we prove a
result due to Wielandt [@bib:Wielandt1958] which improves an earlier theorem of
Feit [@bib:Feit1956].

#theorem[
  Let $H^* △ H subset G$ be groups such that
  $ H ∩ H^g subset H^* quad "for all" g in G-N_G lr((H)). $
  Set
  $ [H:H^*]=j, quad [G:1]=m j $
  and assume that $(m,j)=1$. If the equation
  $ x^m=1, quad x in G, $
  has precisely $m$ solutions, these solutions form a characteristic #source(
    261,
  )subgroup $G^*$ of $G$, and we have
  $ H ∩ G^*=H^*, quad H G^*=G. $
]<th:wielandt-frobenius-root-subgroup>
#proof[
  Set $F=N_G lr((H))$, $i=[F:H]$, $s=[H^*:1]$, and let $M={x in G:x^m=1}$,
  $M_0={x in F:x^m=1}$. We note that $H^* △ H$ and $s divides m$, so that $H^*$
  is a normal subgroup of $H$ whose index $j$ is relatively prime to its order
  $s$. By Exercise~@exc:coprime-normal-subgroup, it follows that $H^*$ is the
  only subgroup of $H$ of order $s$, and consequently $H^* △ F$. Therefore we
  may form $F slash H^*$, and we observe that
  $ H slash H^* △ F slash H^*. $
  Now $H slash H^*$ has order $j$, and index $i$ (in $F slash H^*$) which is
  relatively prime to $j$. By Schur's theorem @th:schur-coprime-extension, we
  may conclude that $F slash H^*$ contains a subgroup $F^* slash H^*$ of order
  $i$, where $F^*$ is some subgroup of $F$. We have
  $ H^* subset F^* subset F, quad [F^*:H^*]=i=[F:H], quad [F:F^*]=[H:H^*]=j. $
  In order to apply Theorem~@th:generalized-wielandt-normal-kernel, we must
  verify that $F^* △ F$, and this we do by proving that $F^*=M_0$. Since $F^*$
  has order $i dot s$ which divides $m$, it is clear that $F^* subset M_0$. We
  are now going to show that $M_0$ contains $i dot s$ elements, and we already
  know (since $F^* subset M_0$) that $M_0$ contains at least $i dot s$ elements.
  Note that $F$ contains $i j s$ elements, so that the number of elements in
  $F-M_0$ is at most $i j s-i s$.

  Suppose next that $y in G-M$; the order of $y$ cannot divide $m$, and so there
  exists a prime $p$ such that $p divides j$ and $p divides "order of" y$. Hence
  some power of $y$, call it $u$, has order $p$, and $u=u^y$. Now $u$ lies in
  some $p$-Sylow subgroup $P_0$ of $G$; since $p divides.not [G:H]$, we see that
  any $p$-Sylow subgroup $P$ of $H$ is also a $p$-Sylow group of $G$, and so we
  may write $P_0=P^t$ for some $t in G$. Then $u^y in P^(t y)$, and hence
  $ u in P^t ∩ P^(t y)=(P ∩ P^(t y t^(-1)))^t. $
  If $t y t^(-1) in G-F$, then
  $ P ∩ P^(t y t^(-1)) subset H ∩ H^(t y t^(-1)) subset H^*, $
  which is impossible because the order of $H^*$ is relatively prime to $p$,
  whereas $u$ has order $p$. This shows that $t y t^(-1) in F$; that is, $y$
  lies in some conjugate of $F$. Consequently
  $ G-M=union.big_(t in G) (F-M_0)^t. $
  The number of distinct conjugates of $F$ is at most $[G:F]$, and the #source(
    262,
  )number of elements in $F-M_0$ is at most $i j s-i s$, so the number of
  elements in $G-M$ is at most
  $ [G:F](i j s-i s)=[G:1]-m. $
  Since $G-M$ contains exactly $[G:1]-m$ elements by hypothesis, this shows that
  $F-M_0$ contains exactly $i j s-i s$ elements, and so $M_0$ contains $i dot s$
  elements. Therefore $F^*=M_0$ as stated above, which implies that $F^* △ F$.

  Now we use Theorem~@th:generalized-wielandt-normal-kernel to deduce the
  existence of a normal subgroup $G^*$ in $G$ such that
  $ H ∩ G^*=H^*, quad H G^*=G. $
  Then we find at once that
  $ [G^*:1]=[G:1] slash [H:H^*]=m, $
  so every element of $G^*$ satisfies $x^m=1$. The hypothesis implies that $G^*$
  coincides with ${x in G:x^m=1}$, and the theorem is proved.
]

Additional results dealing with this problem may be found in Feit
[@bib:Feit1956].

#heading(level: 3, numbering: none, outlined: false)[Exercise]

#exercise[
  (Frobenius.) Let $H$ be a subgroup of $G$ whose index $m=[G:H]$ is relatively
  prime to its order $[H:1]$. Suppose that $H=N_G lr((H))$, and that for each
  $g in G$ either $H^g=H$ or $H^g ∩ H=1$. Prove that there are exactly $m-1$
  elements of $G$ not lying in any subgroup $H^g$, $g in G$, and that these
  together with $1$ form a normal subgroup $S$ of $G$. Show furthermore that
  $S={x in G:x^m=1}$.
]<exc:frobenius-coprime-complement-kernel>
