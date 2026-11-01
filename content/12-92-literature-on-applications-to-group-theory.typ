#import "main-defs.typ": *
#import "statements.typ": *

== Literature on Applications to Group Theory
<sec:literature-on-applications-to-group-theory>

The applications of character theory to finite groups are still rather
scattered, and we do not attempt to list all of them here. Our purpose is to
indicate the different sorts of applications that have been achieved so far and
to give references to a few of the major papers.

One of the most challenging problems in the theory of finite groups is the
determination of the finite non-cyclic simple groups. Many of the results we
quote have a bearing on this problem. For a general reference on the known
simple groups, we cite Dieudonné [@bib:Dieudonne1955], whose book contains
references to the older literature as well as to the new developments concerning
the finite analogues of the
#source(665)
simple Lie groups inaugurated by Chevalley's paper [@bib:Chevalley1955]. Our
terminology in this section will follow that of Dieudonné [@bib:Dieudonne1955].

=== Groups of a given order <ss:groups-of-a-given-order>
#idx("Group of a given order", target: [@ss:groups-of-a-given-order])

Because of Burnside's $p^a q^b$-theorem (see
§@sec:burnsides-criterion-for-solvable-groups), the order of a non-cyclic simple
group must contain at least three distinct primes. Brauer and Tuan
[@bib:Brauer1945c] proved that if the order of a non-cyclic simple group is
$g = p q r^m$ where $p$, $q$, $r$ are distinct primes, then $g = 60$ or $168$.
More generally, they proved that if $G$ is a non-cyclic simple group of order
$p q^b g^*$ where $p$, $q$ are primes and $0 < g^* < p - 1$, then
$G ≅ "PSL"(2,p)$ with $p = 2^m ± 1$, $p > 3$, or $G ≅ "PSL"(2,2^m)$,
$p = 2^m + 1$, $p > 3$.

Another result by Brauer ([@bib:Brauer1941d], §9) is that the only simple group
of order $4p^a q^b$, $p$, $q$ primes, $a ≤ 2$, is the alternating group $A_5$ of
order $60$. The only simple groups of order $3p^a q^b$, $a ≤ 2$, are the groups
$A_5$ of order $60$ and $"PSL"(2,7)$ of order $168$.

Suzuki ([@bib:Suzuki1955], §4) proved that if $G$ is a finite simple group of
order $p_1^2 p_2 dots p_n$ where the $p_i$ are primes such that
$p_1 < p_2 < dots < p_n$, then $G ≅ "PSL"(2,p_n)$.

Feit [@bib:Feit1960b] proved that a simple group of order $4g'$ where $g'$ is
odd, with the property that any two Sylow $2$-groups intersect in the identity
element, is isomorphic to $A_5$.

A somewhat different sort of result was proved by Brauer ([@bib:Brauer1942],
II). Let $G$ be an irreducible subgroup of $"GL"(n,K)$ where $K$ is the complex
field, which has no normal subgroup of order $p$, where $p$ is a prime. If the
order of $G$ is divisible by the prime $p$ to the first power only, then
$p ≤ 2n + 1$. This improves for the case $[G:1] ≢ 0 (mod p^2)$, a theorem of H.
Blichfeldt [@bib:Blichfeldt1903], who proved that $p ≤ (2n + 1)(n - 1)$. For
$p = 2n + 1$, Brauer proved that $G slash C(G) ≅ "PSL"(2,p)$. Applications of
this result were given in another paper on permutation groups (Brauer
[@bib:Brauer1943]). Using Brauer's work, Feit and Thompson [@bib:Feit1961] have
recently proved the following result: Let $G$ be a finite subgroup of
$"GL"(n,K)$, and let $p$ be a prime factor of $[G:1]$ such that $p > 2n + 1$;
then the $p$-Sylow subgroup of $G$ is an abelian normal subgroup.

Feit [@bib:Feit1959] proved the following result on permutation groups. Let $G$
be a doubly transitive permutation group on $m + 1$ letters such that no
non-trivial permutation leaves three letters fixed. Suppose
$[G:1] = q m(m + 1)$. Then either $G$ contains a normal subgroup of
#source(666)
order $m + 1$, or $m = p^e$ for some prime $p$. In the latter case,
$[S_p:[S_p,S_p]] < 4q^2$, where $S_p$ is the $p$-Sylow subgroup of $G$, and if
$S_p$ is abelian, there exists an exactly triply transitive permutation group
$G_0$ containing $G$ such that $[G_0:G] ≤ 2$. The proof of this result is based
on the theory of exceptional characters (see Chapter @ch:induced-characters) and
on an important paper by Zassenhaus [@bib:Zassenhaus1936a] in which a
characterization of exactly triply transitive permutation groups is given.

Other results on permutation groups have been given by Ito [@bib:Ito1960].

=== Characterizations of simple groups
<ss:characterizations-of-simple-groups>
#idx(
  "Simple groups",
  "characterizations of",
  target: [@ss:characterizations-of-simple-groups],
)

Any attempt to determine all finite simple groups must rest on workable
characterizations of the known ones. One of the first such characterizations is
contained in a deep and fundamental paper by Suzuki [@bib:Suzuki1955]. It is
known (M. Hall [@bib:Hall1959]) that if all the Sylow subgroups of a group $G$
are cyclic, then $G$ is solvable. Suzuki proved that if $G$ is a non-solvable
group of even order, whose $p$-Sylow subgroups are cyclic for odd primes $p$,
and whose $2$-Sylow subgroup is a dihedral group, then $G$ contains a normal
subgroup $G_1$ such that $[G:G_1] ≤ 2$, and $G_1 ≅ S × L$ where $S$ is solvable
and $L ≅ "PSL"(2,p)$. He proved also that a non-solvable group $G$ having cyclic
$p$-Sylow subgroups for odd primes $p$, and whose $2$-Sylow subgroup is a
generalized quaternion group, must contain a normal subgroup $G_1$ such that
$[G:G_1] ≤ 2$, and $G_1 ≅ S × T$ where $S$ is solvable and $T ≅ "SL"(2,p)$ for
some odd prime number $p$. The proof requires also a result from Brauer and
Suzuki [@bib:Brauer1959b].

Another basic result#footnote(numbering: n => [†])[For an extension of this
  theorem see Gorenstein and Walter [@bib:Gorenstein1962].] was proved by
Brauer, Suzuki, and Wall [@bib:Brauer1958b]. They proved the following theorem:
Let $G$ be a finite group of even order such that $G = [G,G]$, and with the
additional property that for any two cyclic subgroups $A$ and $B$ of even orders
such that $A ∩ B ≠ {1}$, there exists a cyclic subgroup $C$ of $G$ which
contains both $A$ and $B$. Then $G ≅ "PSL"(2,q)$ for a prime power $q ≥ 4$.
Their proof uses the result of Zassenhaus [@bib:Zassenhaus1936a].

We come now to some results that have been obtained characterizing simple groups
of even order in which it is assumed that the centralizer of an involution
(i.e., element of order two) has a given structure. Brauer and Fowler
[@bib:Brauer1955b] proved that there exist only a finite number of simple groups
in which the centralizer of an involution is isomorphic to a given group.

Suzuki ([@bib:Suzuki1959a], I) proved that if $G$ is a finite group of even
order
#source(667)
such that the centralizer of any involution in $G$ is abelian, we have one of
the following three possibilities:
#enum(
  numbering: "(1)",
  [the $2$-Sylow subgroups of $G$ are cyclic;],
  [a $2$-Sylow subgroup of $G$ is a normal subgroup; or],
  [$G ≅ L × A$, where $L ≅ "SL"(2,2^n)$ and $A$ is an abelian group of odd
    order.],
)

The following result was obtained by Feit [@bib:Feit1960b]: Let $G$ be a
non-cyclic simple group such that for any involution $u$ belonging to a
$2$-Sylow subgroup $S_2$ we have $C(u) ⊂ C(S_2)$. Then $G ≅ "SL"(2,2^a)$ for
some $a > 1$, and conversely, all the simple groups $"SL"(2,2^a)$ satisfy these
conditions.

Suzuki and Brauer have carried their program one step farther to obtain the
following characterizations of $"PSL"(3,q)$. Any involution of $"GL"(3,2^a)$ is
conjugate to
$ U = mat(1, 0, 0; 0, 1, 0; 1, 0, 1). $
Let $Omega$ be the totality of $3 × 3$ matrices in $"GL"(3,2^a)$ commuting with
$U$, and let $Sigma$ be the center of $"GL"(3,2^a)$. Then the centralizer of any
involution in $"PGL"(3,2^a)$ is isomorphic to $Omega slash Sigma$. Suzuki proved
([@bib:Suzuki1959a], II) that if $G$ is a group of even order containing an
involution $t$ such that $C(t) ≅ Omega slash Sigma$, and if every involution in
$G$ is conjugate to $t$, then $G ≅ "PGL"(3,2^a)$, $a ≥ 1$, with one exception.
The exceptional case occurs when the base field has two elements, and in this
case we have $G ≅ "PGL"(3,2)$ or $G ≅ A_6$. A corresponding result can be
obtained for the $3$-dimensional unitary group over a finite field of
characteristic $2$ (Suzuki [@bib:Suzuki1961a].)

The groups $"PSL"(3,q)$ for odd $q$ have been characterized by Brauer
[@bib:Brauer1954]. He announces the following result: Let $G$ be a finite group
containing an involution $t$ such that
#enum(
  numbering: "(i)",
  [$C(t) ≅ "GL"(2,q)$,],
  [if $c ≠ 1$ belongs to the center of $C(t)$, then $C(c) = C(t)$, and],
  [$G = [G,G]$.],
)
If $q ≡ -1 (mod 4)$, $q ≢ 1 (mod 3)$ and $q ≠ 3$, then $G ≅ "PSL"(3,q)$. If
$q = 3$ we have the additional case that $G$ can be the simple Mathieu group of
order $7920$.

A characterization of $"PSL"(n,p^n)$, $n > 4$, which does not make use of
character theory, has been obtained by Walter [@bib:Walter1961a].

Suzuki [@bib:Suzuki1959c] raised the following question. Let $S$ be a subset of
a finite group $H$, and suppose that another group $G$ contains $H$ in such a
way that for all $s ∈ S$, $C_G lr((s)) ⊂ H$. What can then be said about the
structure of $G$? In particular, for given $S$ and $H$, are there
#source(668)
infinitely many simple groups $G$ satisfying the above condition? Suzuki settled
the following special case of his problem. Let $G$ be a finite group containing
an element $s$ of order $4$, and suppose that $C(s)$ coincides with the cyclic
subgroup $[s]$. Then either $G$ contains a normal subgroup of index $2$ which
does not contain $s$, or $G$ contains an abelian normal subgroup $G_0$ of odd
order such that $G slash G_0$ is one of the following groups: $"SL"(2,3)$,
$"SL"(2,5)$, $"PSL"(2,7)$, $A_6$ or $A_7$. See also Feit and Thompson
[@bib:Feit1963], Gorenstein and Walter [@bib:Gorenstein1962].

=== Criteria for existence of normal subgroups
<ss:criteria-for-existence-of-normal-subgroups>
#idx(
  "Normal subgroup",
  "criteria for existence of",
  target: [@ss:criteria-for-existence-of-normal-subgroups],
)

Here the idea is to show that groups of various sorts cannot be simple. In
particular one would like to have results which assert that groups of odd order
cannot be simple, in keeping with Burnside's conjecture that all finite groups
of odd order are solvable.

We mention first a result by Brauer and Suzuki (see Suzuki [@bib:Suzuki1959d],
Brauer and Suzuki [@bib:Brauer1959b]) that, if a $2$-Sylow subgroup of a finite
group is a generalized quaternion group, then $G$ contains a normal subgroup $N$
of odd order such that the factor group $G slash N$ contains only one element of
order $2$.

Suzuki ([@bib:Suzuki1957]) proved that if $G$ is a non-abelian finite group of
odd order with the property that the centralizer of every non-identity element
is abelian, then $G$ cannot be simple. In their paper [@bib:Brauer1958b],
Brauer, Suzuki, and Wall showed that the only simple groups of even order
satisfying this condition are the groups $"SL"(2,2^a)$, $a > 1$ (see also Feit
[@bib:Feit1960b]).

Suzuki's result was improved by Feit, M. Hall, and Thompson [@bib:Feit1960c],
who proved that, if $G$ is a finite non-solvable group and if the centralizer of
every non-identity element is nilpotent, then $G$ is of even order.

Some extensions of the result of Frobenius given in
§@sec:frobenius-wielandt-normal-subgroups have been obtained by Feit
([@bib:Feit1956], [@bib:Feit1957]).

We conclude with the remark that besides the theory of characters and blocks,
one method which overlaps the structure theory of groups and representation
theory has played an important role in the proofs of some of the results stated
in this section. The simplest case of the method comes from the observation that
if $M$ is a direct product of cyclic groups of order $p$ for a fixed prime $p$,
then $M$ may be viewed as a vector space over the field of $p$ elements, and the
automorphisms of $M$ may be viewed as linear transformations of this vector
space. Some deep applications of this idea have been given by P. Hall and G.
Higman [@bib:Hall1956], and their work indicates a promising direction for
further applications of representation theory.

Additional references for this chapter are Berman [@bib:Berman1961d], Brauer
[@bib:Brauer1964b], Conlon [@bib:Conlon1965, @bib:Conlon1966], Fong
[@bib:Fong1963b], Green [@bib:Green1962a, @bib:Green1962b, @bib:Green1964],
Iizuka and Nakayama [@bib:Iizuka1962], Morita [@bib:Morita1951], Nagao
[@bib:Nagao1963], O'Reilly [@bib:OReilly1964, @bib:OReilly1965], Reynolds
[@bib:Reynolds1963, @bib:Reynolds1966, @bib:Reynolds1965b], Rukolaine
[@bib:Rukolaine1962, @bib:Rukolaine1964], Srinivasan [@bib:Srinivasan1964a,
@bib:Srinivasan1964b], Suzuki [@bib:Suzuki1961b, @bib:Suzuki1963].
