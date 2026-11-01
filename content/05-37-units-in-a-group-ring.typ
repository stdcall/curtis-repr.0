#import "main-defs.typ": *
#import "statements.typ": *

== Units in a Group Ring <sec:units-in-a-group-ring>

#idx("Units in a group ring", target: [@sec:units-in-a-group-ring])
#idx("Group ring", "units in", target: [@sec:units-in-a-group-ring])
We shall apply the theory of characters to study the units (elements which
possess multiplicative inverses) in the group ring $Z G$ of a finite abelian
group $G$ with coefficients in the ring of rational integers $Z$. This theory is
the work of G. Higman [@bib:Higman1940], and we prove only one of his results.
The result is sufficient, however, to yield the interesting theorem that if $G$
and $G'$ are finite abelian groups such that $Z G ≅ Z G'$, then $G ≅ G'$. The
question of whether $Z G ≅ Z G'$ implies $G ≅ G'$ for arbitrary finite groups
is, as far as we know, unsolved (see however Losey [@bib:Losey1960a], Berman
[@bib:Berman1953a; @bib:Berman1953b; @bib:Berman1953c].)

#[[If on the other hand we take for our coefficient ring the complex field $K$,
  then for all finite abelian groups $G$ and $G'$ such that $[G:1]=[G':1]$, we
  have $K G ≅ K G'$. (This follows readily from
  §@sec:theorems-of-burnside-frobenius-and-schur.) The question has been raised
  whether for finite groups $G$ and $G'$, $Omega G ≅ Omega G'$ for all
  algebraically closed fields $Omega$ of arbitrary characteristic implies
  $G ≅ G'$. This problem is also unsolved (see however Perlis and Walker
  [@bib:Perlis1950] and Deskins [@bib:Deskins1956]).]]

In this section, $G$ denotes always a finite abelian group, $Z$ the ring of
rational integers, and $Q$ the rational field. If $m$ is the exponent of $G$ and
$zeta$ is a primitive $m$th root of $1$, then $K=Q(zeta)$ is a splitting field
for $G$ [see Theorem~@th:one-dimensional-abelian-count], and there are $[G:1]$
irreducible one-dimensional $K$-representations of $G$, which we may identify
with their characters
$ zeta^((1)),zeta^((2)),dots,zeta^((n)), quad n=[G:1]. $
By Theorem~@th:central-idempotent-character-formula, the central idempotents in
$K G$ are given by
#source(275)
$ eta_i=1/[G:1] sum_(g in G) overline(zeta^((i)) lr((g))) g, quad 1 <= i <= n. $
An arbitrary element $a in K G$ can be expressed in the form
$ a=sum_(g in G) alpha_g g=sum_(i=1)^n beta_i eta_i, $
<eq:abelian-group-ring-idempotent-expansion>
where
$ beta_i=sum_(g in G) alpha_g zeta^((i)) lr((g)) $
<eq:abelian-group-ring-character-coordinates>
and
$ alpha_g=1/[G:1] sum_(i=1)^n beta_i overline(zeta^((i)) lr((g))). $
<eq:abelian-group-ring-inverse-coordinates>

#theorem[
  Let $R=op("alg. int."){K}$. Any unit of finite order in $R G$ has the form
  $epsilon g$ for some $g in G$ and some unit $epsilon$ in $R$.
]<th:torsion-units-abelian-cyclotomic-group-ring>
#proof[
  Let $a in R G$ satisfy $a^k=1$ for some $k$. Then
  @eq:abelian-group-ring-idempotent-expansion implies that
  $ beta_i^k=1, quad 1 <= i <= n. $
  Hence each $beta_i$ and all its conjugates have absolute value $1$; by
  Theorem~@th:one-dimensional-abelian-count, the same is true for
  $zeta^((i)) lr((g))$, for all $i$ and $g$. Since $a$ is a unit, some $alpha_g$
  in @eq:abelian-group-ring-idempotent-expansion is different from zero, and we
  have by @eq:abelian-group-ring-inverse-coordinates
  $
    abs(alpha_g)=1/[G:1] abs(
      sum_(i=1)^n
      beta_i overline(zeta^((i)) lr((g)))
    )
    <=1/[G:1] sum_(i=1)^n abs(beta_i overline(zeta^((i)) lr((g))))=1,
  $<eq:torsion-unit-coefficient-bound>
  and the same is true for any algebraic conjugate of $alpha_g$. The product of
  these conjugates is the norm of $alpha_g$, and is a rational integer since
  $alpha_g in R$. Therefore we must have equality in
  @eq:torsion-unit-coefficient-bound. By
  Exercise~@exc:roots-unity-sum-conjugates, we may conclude that
  $
    beta_1 overline(zeta^((1)) lr((g)))=dots
    =beta_n overline(zeta^((n)) lr((g)))=alpha_g
  $
  and hence
  $ beta_i=alpha_g zeta^((i)) lr((g)), quad 1 <= i <= n. $
  Substituting in @eq:abelian-group-ring-inverse-coordinates, we have the result
  that
  $ alpha_h=0, quad h != g, $
  and $alpha_g$ is a unit in $R$. This completes the proof.
]

Since $Z subset R$, we have as an immediate consequence

#corollary[
  #source(276)The units of finite order in $Z G$ have the form $plus.minus g$
  for some $g in G$.
]<cor:torsion-units-abelian-integral-group-ring>

#theorem[
  Let $G$ and $G'$ be finite abelian groups such that the group rings $Z G$ and
  $Z G'$ are isomorphic. Then $G ≅ G'$.
]<th:abelian-integral-group-ring-determines-group>
#proof[
  Let $U$ and $U'$ denote the groups of units in $Z G$ and $Z G'$, respectively.
  Then $U$ and $U'$ are (possibly infinite) abelian groups, and $Z G ≅ Z G'$
  implies that $U ≅ U'$. In any abelian group $U$ the elements of finite order
  form a subgroup $U_0$, and $U ≅ U'$ implies $U_0 ≅ U'_0$.
  Corollary~@cor:torsion-units-abelian-integral-group-ring implies
  $U_0 ≅ G times Z_2$, where $Z_2$ is the group ${plus.minus 1}$, and likewise
  $U'_0 ≅ G' times Z_2$. Then
  $ G times Z_2 ≅ G' times Z_2, $
  which implies $G ≅ G'$ by the elementary divisor theorem
  [Theorem~@th:elementary-divisor], and the proof is completed.
]

Other results on group rings over the integers may be found in Berman
[@bib:Berman1953a; @bib:Berman1953c; @bib:Berman1955a], Takahashi
[@bib:TakahashiUndatedB], Cohn and Livingstone [@bib:Cohn1963].

Additional references for this chapter are Dade [@bib:Dade1964], Gallagher
[@bib:Gallagher1962], and Sah [@bib:Sah1962].
