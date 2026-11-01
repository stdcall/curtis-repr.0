#import "main-defs.typ": *
#import "statements.typ": *

== Applications <sec:applications>

=== Splitting fields <ss:character-splitting-fields>
#idx("Splitting fields", target: [@ss:character-splitting-fields])

Let $S$ be a subfield of the complex field $K$, and let $G$ be a finite group.
We now restate some of the definitions and results of §
@sec:extension-of-the-ground-field, taking advantage of the simplifications
which arise from the fact that here we are working in the complex field. An
irreducible $S G$-module $V$ is called _absolutely irreducible_ if the extended
module $K⊗_S V$ is irreducible as $K G$-module. We have shown [Theorem
@th:absolute-irreducibility-endomorphisms] that, if $V$ is taken to be a minimal
left ideal in some simple component of $S G$, then $V$ is absolutely irreducible
if and only if that simple component is of the form $S_m$, a full matrix algebra
over $S$.

The field $S$ is called a _splitting field_ for $G$ if every irreducible
$S G$-module is absolutely irreducible. From §
@sec:extension-of-the-ground-field it follows at once that $S$ is a splitting
field for $G$ if and only if
$ S G ≅ S_(m_1) ∔ dots ∔ S_(m_k), $
a direct sum of full matrix algebras over $S$.

We recall that the _exponent_ of $G$ is the smallest positive integer $n$ such
#idx("Exponent of a group")
that $x^n = 1$ for all $x in G$. In this subsection we shall prove

#idx(
  "Brauer theorem on splitting fields",
  target: [@th:brauer-cyclotomic-splitting-field],
)
#idx(
  "Splitting fields",
  "Brauer's theorem on",
  target: [@th:brauer-cyclotomic-splitting-field],
)
#theorem[
  Let $n$ be the exponent of $G$ and let $Q$ denote the rational field. Then
  $Q(root(n, 1))$ is a splitting field for $G$.
]<th:brauer-cyclotomic-splitting-field>

This result was first conjectured by Maschke about 1900. Although special cases
of it were established subsequently, it was not until 1945 that Brauer
[@bib:Brauer1945b] (see also [@bib:Brauer1947d]) succeeded in proving the
general theorem. We shall present here a proof which makes use of the properties
of the Schur index.#idx("Schur index")#footnote(numbering: _ => "†")[
  A second proof, independent of the Schur index, will be given at the end of
  this subsection.
] A detailed discussion
#source(305)
of the Schur index will be given in Chapter
@ch:splitting-fields-and-separable-algebras, and it will suffice here to give
its definition and one of its main properties.

We start with a fixed subfield $F$ of the complex field $K$. If $mu$ is the
character afforded by an irreducible $K G$-module $M$, we let $F(mu)$ denote the
field obtained by adjoining to $F$ all the values ${mu(g): g in G}$. Now
consider those fields $S$ such that
$ F subset S subset K $<eq:character-realization-field-tower>
for which there exists an $S G$-module $V$ such that
$ M ≅ K⊗_S V. $<eq:character-realization-scalar-extension>
(Of course $V$ will have to be irreducible.) For such a field $S$ and module
$V$, it is clear that an $S$-basis of $V$ is also a $K$-basis of $M$ and that,
relative to such a $K$-basis, the module $M$ affords a representation of $G$ by
matrices with entries in the field $S$. We describe this situation by saying
that $M$ affords a matrix representation _realizable_ in $S$. #idx(
  "Realizable matrix representation",
) Conversely, this occurs only when @eq:character-realization-scalar-extension
holds for some $S G$-module $V$.

From @eq:character-realization-scalar-extension we deduce the obvious fact that
$ mu(g) in S, quad g in G, $
since each $mu(g)$ is the trace of a matrix with entries in $S$. Thus we must
have
$ F(mu) subset S subset K $
whenever $M$ affords a representation which is realizable in $S$.

#definition[
  The _Schur index_ $m_F lr((mu))$ of the module $M$ (or of the character $mu$)
  is defined as
  $ m_F lr((mu)) = min (S:F(mu)), $
  the minimum being taken over all fields $S$ such that $F subset S subset K$
  and such that $M$ affords a representation realizable in $S$. We note that
  obviously
  $ m_F lr((mu)) = m_(F(mu)) lr((mu)) $
  so that the Schur index is unchanged when $F$ is replaced by $F(mu)$. Further,
  $m_F lr((mu)) = 1$ if and only if $M$ affords a representation realizable in
  $F(mu)$.
]<def:character-schur-index>
#idx("Schur index", "definition of", target: [@def:character-schur-index])

Now let $M$ be an irreducible $K G$-module, which we may assume is a minimal
left ideal in the group algebra $K G$, and let $S$ be any subfield of $K$. From
Exercise @exc:irreducibles-descend-as-summands we know that there exists a
#source(306)
minimal left ideal $V$ in $S G$ such that $M$ is a direct summand of
$V^K = K⊗_S V$. Then @eq:character-realization-scalar-extension holds if and
only if $V^K$ is irreducible; that is, it holds if and only if $V$ is an
absolutely irreducible $S G$-module. It follows from these remarks, together
with @prop:irreducible-number-conjugacy-bound, that every irreducible
$K$-representation of $G$ is realizable in $S$ if and only if $S$ is a splitting
field for $G$.

The following basic result on the Schur index, which could in fact have been
used as an alternative definition thereof, will be proved in §
@sec:the-schur-index:

#claim[
  Let $M$ be an irreducible $K G$-module with character $mu$, and let $F$ be a
  subfield of $K$. Then for each $F G$-module $W$, the multiplicity with which
  $M$ occurs as a composition factor of $W^K$ is a multiple of $m_F lr((mu))$.
]<prop:schur-index-composition-multiplicity>

We may now prove Brauer's theorem on splitting fields
@th:brauer-cyclotomic-splitting-field. Let $M$ be an irreducible $K G$-module
with character $mu$, and set $F = Q(root(n, 1))$ where $n$ is the exponent of
$G$. Then $mu(g) in F$ for each $g in G$, and so surely $F(mu) = F$. To prove
the theorem, we need merely show that $m_F lr((mu)) = 1$ for each $mu$. But by
Brauer's theorem on induced characters, we may write
$
  mu = sum a_i omega_i^G, quad a_j in Z,
$<eq:splitting-character-linear-induction>
where the ${omega_i}$ are one-dimensional characters of elementary subgroups of
$G$. Now every one-dimensional representation of a subgroup of $G$ is realizable
in $F$, and from @eq:induced-matrix-representation we see that any induced
representation is realizable in the same field as the original representation of
the subgroup. Thus each $omega_i^G$ is the character of some $F G$-module, and
so the multiplicity of $mu$ in each $omega_i^G$ is a multiple of $m_F lr((mu))$.
However, the multiplicity of $mu$ in $sum a_i omega_i^G$ is one, by
@eq:splitting-character-linear-induction, and therefore $m_F lr((mu)) = 1$. This
completes the proof of Theorem @th:brauer-cyclotomic-splitting-field.

It is of interest to give a second proof of Theorem
@th:brauer-cyclotomic-splitting-field, due to Feit [@bib:Feit1958], which does
not use the Schur index. Again let $K =$ complex field, $F = Q(root(n, 1))$, and
let $M$ be an irreducible $K G$-module with character $mu$. Write $mu$ in the
form @eq:splitting-character-linear-induction, and observe that each $omega_i^G$
is the character of an $F G$-module. Hence there exist a pair of $F G$-modules
$T_1$ and $T_2$, with characters $tau_1$ and $tau_2$, such that
$tau_2 = tau_1 + mu$, or equivalently,
$ T_2^K ≅ T_1^K ∔ M. $
Changing notation, let $T_1$ be an $F G$-module of minimal dimension such that
the above holds for some $F G$-module $T_2$. We need only
#source(307)
show that $T_1 = 0$. If not, there exists an irreducible $F G$-module $U$ (with
character $eta$) which is a composition factor of $T_1$, and therefore the inner
product $(tau_1,eta)$ is positive (see
@eq:character-inner-product-coefficients). Then also $(tau_2,eta) > 0$, which
implies that $U$ is also a composition factor of $T_2$, since the relation
$(eta',eta) = 0$ for distinct irreducible characters $eta',eta$, is valid even
if the representations involved are not absolutely irreducible. We may therefore
find $F G$-modules $T_3$ and $T_4$ such that
$ T_1 = U ∔ T_3, quad T_2 = U ∔ T_4, $
and we have
$ U^K ∔ T_4^K ≅ U^K ∔ T_3^K ∔ M, $
which implies that $T_4^K ≅ T_3^K ∔ M$. This contradicts the minimality of the
dimension of $T_1$, and thus we must have $T_1 = 0$. The proof is complete.

=== A theorem of Frobenius <ss:frobenius-power-equation-theorem>

Let $G$ be a finite group of order $g$ with irreducible characters
$zeta^((1)), dots, zeta^((s))$ in the complex field. Let $epsilon$ be a
primitive $g$th root of $1$ over $Q$, and let $R = op("alg. int."){Q(epsilon)}$.
Define $char_R lr((G))$, the ring of generalized characters on $G$ with
coefficients in $R$, by
$ char_R lr((G)) = sum_(i=1)^s R zeta^((i)). $

Let us fix a positive integer $n$ for the remainder of the section. If $frak(C)$
denotes a conjugate class of $G$ containing $c$ elements, we define a mapping
$theta_(frak(C),G): G -> Z$ by means of
$
  theta_(frak(C),G) lr((x)) = cases(
    g slash (g,c n) quad x^n in frak(C),
    0 quad x^n in.not frak(C).
  )
$<eq:frobenius-power-class-function>
The aim of this section is to present a proof by Brauer [@bib:Brauer1953] of the
following theorem of Frobenius [@bib:Frobenius1907].

#idx("Frobenius theorem", target: [@th:frobenius-power-class-character])
#theorem[
  $theta_(frak(C),G) in char_R lr((G))$.
]<th:frobenius-power-class-character>

Before proceeding with the proof, we give several corollaries to emphasize the
importance of the result.

#corollary[
  For $psi in char(G)$ we have
  $ (g,c n)^(-1) sum_(x^n in frak(C)) psi(x) in R. $
  <eq:frobenius-character-power-sum>
]<cor:frobenius-character-power-sum>

[Throughout this section, $(a,b)$ denotes the greatest common divisor
#source(308)
of the integers $a$ and $b$, whereas $(theta,eta)$ denotes the inner product of
the characters $theta,eta$.]

#proof[
  For each such $psi$, Theorem @th:frobenius-power-class-character implies that
  $(psi,theta_(frak(C),G)) in R$. However,
  $
    (psi,theta_(frak(C),G))
    &= g^(-1) sum psi(x) overline(theta_(frak(C),G) lr((x))) \
    &= (g,c n)^(-1) sum_(x^n in frak(C)) psi(x).
  $
]

#corollary[
  The number of elements $x in G$ for which $x^n in frak(C)$ is a multiple of
  $(g,c n)$. In particular, the number of solutions of $x^n = 1$, $x in G$, is a
  multiple of $(g,n)$.
]<cor:frobenius-number-power-solutions>

#proof[
  Take $psi$ to be the principal character in the preceding corollary.
]

_Remark._ It should be pointed out that Corollary
@cor:frobenius-number-power-solutions can be proved without the use of group
characters (see M. Hall [@bib:Hall1959], Th. 9.1.1). We also remark that
Corollary @cor:frobenius-character-power-sum implies Theorem
@th:frobenius-power-class-character. Solomon [@bib:Solomon1962] gives a simple
proof of @cor:frobenius-character-power-sum for the special case where
$frak(C) = {1}$.

Let us begin the proof of Theorem @th:frobenius-power-class-character by making
three observations about the function $theta_(frak(C),G)$.

#case-list(
  numbering: "(i)",
  [#case[
    Let $G = G_1 times G_2$ be a direct product, and set $g_i = [G_i:1]$. Each
    class $frak(C)$ of $G$ is a product $frak(C)_1 frak(C)_2$ of a class
    $frak(C)_1$ of $G_1$ and a class $frak(C)_2$ of $G_2$. If $frak(C)_i$
    contains $c_i$ elements $(i = 1,2)$, then $frak(C)$ contains $c_1 c_2$
    elements. Suppose now that $(g_1,g_2) = 1$; then we have
    $ (g,c_1 c_2 n) = (g_1,c_1 n)(g_2,c_2 n), $
    and therefore
    $
      theta_(frak(C),G) lr((x_1 x_2))
      = theta_(frak(C)_1,G_1) lr((x_1)) dot.op
      theta_(frak(C)_2,G_2) lr((x_2)), quad x_i in G_i.
    $
    If we know further that
    $ theta_(frak(C)_i,G_i) in char_R lr((G_i)), quad i = 1,2, $
    then the remarks in Exercise @exc:direct-product-irreducibles-tensor show
    that $theta_(frak(C),G) in char_R lr((G))$.
  ]<case:frobenius-coprime-direct-product>],
  [#case[
    Let $frak(C)$ be a conjugate class in $G$ containing $c$ elements, and let
    $H$ be a subgroup of $G$ of order $h$. Clearly, $frak(C) inter H$ is made up
    of conjugate classes of $H$, say,
    $ frak(C) inter H = frak(C)'_1 union dots union frak(C)'_k. $
    If $frak(C)'_i$ contains $c'_i$ elements, it is easily verified that
    $ frac(g, (g,n c)) = u_i dot.op frac(h, (h,n c'_i)) $
    for some $u_i in Z$. Therefore for $y in H$ we have
    #source(309)
    $
      theta_(frak(C),G) lr((y))
      = sum_(i=1)^k u_i theta_(frak(C)'_i,H) lr((y)).
    $
    This shows that
    $ theta_(frak(C),G)|H = sum_(i=1)^k u_i theta_(frak(C)'_i,H). $
    If it is known that $theta_(frak(C)',H) in char_R lr((H))$ for each class
    $frak(C)'$ of $H$, the above shows that
    $theta_(frak(C),G)|H in char_R lr((H))$ for each class $frak(C)$ of $G$.
  ]<case:frobenius-subgroup-restriction>],
  [#case[
    Let $frak(C)_1 = {1}, frak(C)_2,dots,frak(C)_s$ be the classes of $G$, and
    let $frak(C)_i$ contain $c_i$ elements. For each $i$, $1 <= i <= s$, there
    exists an $r_i in Z$ such that
    $ (g,c_i n) = r_i (g,n), $
    and in particular $r_1 = 1$. Therefore
    $
      theta_(frak(C)_1,G) + sum_(i=2)^s r_i theta_(frak(C)_i,G)
      = frac(g, (g,n)) zeta^((1)),
    $<eq:frobenius-class-function-unity-relation>
    where $zeta^((1))$ is the character of the $1$-representation of $G$. The
    right-hand side of @eq:frobenius-class-function-unity-relation certainly
    lies in $char_R lr((G))$. Hence, if it can be shown that
    $theta_(frak(C),G) in char_R lr((G))$ for each class $frak(C) != {1}$, it
    will follow from @eq:frobenius-class-function-unity-relation that also
    $theta_(frak(C)_1,G) in char_R lr((G))$.
  ]<case:frobenius-identity-class-reduction>],
)

Suppose now that Theorem @th:frobenius-power-class-character has been
established for every elementary subgroup $H$ of $G$. From
@case:frobenius-subgroup-restriction it would then follow that
$ theta_(frak(C),G)|H in char_R lr((H)) $
for each class $frak(C)$ of $G$. Since this holds for every elementary subgroup
of $G$, Corollary @cor:integer-ring-character-elementary-restrictions implies
that $theta_(frak(C),G) in char_R lr((G))$. For the remainder of the proof we
may therefore restrict our attention to elementary subgroups.

Next we note that every elementary subgroup is a direct product of $p$-groups
for various primes $p$. By virtue of @case:frobenius-coprime-direct-product, it
therefore suffices to prove Theorem @th:frobenius-power-class-character for
$p$-groups. Finally, @case:frobenius-identity-class-reduction shows that we may
restrict ourselves to classes different from ${1}$. We must prove that, if $G$
is any $p$-group and $frak(C)$ a class of $G$ different from ${1}$, then
$theta_(frak(C),G) in char_R lr((G))$. By Exercise
@exc:elementary-linear-character-coefficient-criterion, this is equivalent to
showing that for each linear character $lambda$ on each subgroup $H$ of $G$, we
have
$ (theta_(frak(C),G)|H,lambda) in R. $<eq:frobenius-linear-inner-product-goal>

Let $H$ be a subgroup of $G$, and set
$ g = [G:1] = p^a, quad h = [H:1] = p^b, quad n = p^d n_0, p divides.not n_0. $
<eq:frobenius-prime-power-orders>
#source(310)
Let $lambda$ be any linear character on $H$, and denote $theta_(frak(C),G)$
briefly by $theta$. Then by definition
$ (theta|H,lambda) = h^(-1) sum_(y in H) theta(y) lambda(y^(-1)) $
<eq:frobenius-restricted-inner-product>
where $theta$ is given by @eq:frobenius-power-class-function. Therefore
$
  (theta|H,lambda) = h^(-1) dot.op frac(g, (g,n c))
  sum_(y in H \ y^n in frak(C)) lambda(y^(-1)).
$
Write $frak(C) inter H$ as a union of conjugate classes of $H$, say,
$ frak(C) inter H = frak(C)'_1 union dots union frak(C)'_k. $
Then
$
  (theta|H,lambda) = frac(h^(-1) g, (g,n c))
  sum_(i=1)^k sum_(y in H \ y^n in frak(C)'_i) lambda(y^(-1)).
$
It therefore suffices to show for each class $frak(C)'$ in $H$ different from
${1}$ that
$ frac(g, h(g,n c)) sum_(y in H \ y^n in frak(C)') lambda(y^(-1)) $
<eq:frobenius-class-restricted-root-sum>
lies in $R$.

Now let $y in H$ be such that $y^n in frak(C)'$, and let $p^e = "order of" y$.
Since $frak(C)' != {1}$ we have $e > d$, where $d$ is given by
@eq:frobenius-prime-power-orders. Let $z$ be an element of the cyclic group
$[y]$ for which $z^n = y^n$. Setting $z = y^r$, we obtain $y^(n r) = y^n$,
whence
$ n r equiv n quad (mod p^e) $
or
$ r equiv 1 quad (mod p^(e-d)). $
Thus $p divides.not r$, and so $[z] = [y]$. Hence the elements $y in H$ such
that $y^n in frak(C)'$ may be partitioned into disjoint sets $A(y)$, with two
such elements $y,z$ placed in the same set if and only if $[y] = [z]$ and
$y^n = z^n$. Further, the set $A(y)$ containing $y$ consists precisely of the
distinct elements
$ y^(1 + t dot.op p^(e-d)), quad 0 <= t <= p^d - 1. $

Let the elements of $frak(C)'$ be given by
$ u_1^(-1) v u_1, dots, u_m^(-1) v u_m, $
#source(311)
where $v,u_1,dots,u_m in H$ and $u_1 = 1$. For fixed $y in H$ such that
$y^n = v$, the sets
$ A(u_1^(-1) y u_1), dots, A(u_m^(-1) y u_m) $<eq:frobenius-conjugate-root-sets>
are disjoint. Further, if $y$ and $tilde(y)$ are elements in $H$ for which
$y^n = tilde(y)^n = v$, the sets
$ A(u_1^(-1) tilde(y) u_1), dots, A(u_m^(-1) tilde(y) u_m) $
either coincide with those in @eq:frobenius-conjugate-root-sets or are disjoint
from them. Hence the expression in @eq:frobenius-class-restricted-root-sum is a
sum of expressions of the form
$
  frac(g, h(g,n c)) sum_(i=1)^m sum_(t=0)^(p^d-1)
  lambda(u_i^(-1) y^(-(1+t dot.op p^(e-d))) u_i).
$<eq:frobenius-conjugate-cyclic-root-sum>
But $lambda$ is a linear character, and, if we set
$ omega = lambda(y^(p^(e-d))), $
the expression in @eq:frobenius-conjugate-cyclic-root-sum becomes
$ frac(g m lambda(y^(-1)), h(g,n c)) sum_(t=0)^(p^d-1) overline(omega)^t. $
<eq:frobenius-root-geometric-sum>
Since $y$ has order $p^e$, we see that $omega$ is a $p^d$th root of $1$, and
consequently
$
  sum_(t=0)^(p^d-1) overline(omega)^t
  = cases(p^d quad overline(omega) = 1, 0 quad overline(omega) != 1).
$
Therefore, the expression in @eq:frobenius-root-geometric-sum is either $0$ or
equals
$ frac(g m lambda(y^(-1)) p^d, h(g,n c)). $<eq:frobenius-nonzero-root-sum>

Let $r$ be the order of the centralizer of $v$ in $G$ and $delta$ the order of
the centralizer of $v$ in $H$. Then $delta divides r$, and furthermore
$c = g/r$, $m = h/delta$. Substituting into @eq:frobenius-nonzero-root-sum, we
obtain
$
  frac(c r m lambda(y^(-1)) p^d, m delta(c r, n c))
  = r delta^(-1) dot.op lambda(y^(-1)) dot.op frac(p^d, (r,n)).
$
However, $r$ is a power of $p$, and so $(r,n) = (r,p^d) divides p^d$. Therefore
the above expression lies in $R$, whence so does the expression in
@eq:frobenius-class-restricted-root-sum, and the proof of Theorem
@th:frobenius-power-class-character is completed.

#corollary[
  $theta_({1},G) in char(G)$.
]<cor:frobenius-identity-power-integral-character>

#proof[
  For brevity, denote $theta_({1},G)$ by $theta$. By Theorem
  @th:frobenius-power-class-character, we may write
  #source(312)
  $ theta = sum_(i=1)^s a_i zeta^((i)), quad a_i in R. $
  From the orthogonality relations we have
  $
    a_i = (theta,zeta^((i))) = g^(-1) sum_(x in G) theta(x)
    zeta^((i)) lr((x^(-1))).
  $
  If $tau$ is any element of the Galois group of $Q(epsilon)$ over $Q$, then
  $tau$ is given by $epsilon -> epsilon^t$ for some integer $t$ relatively prime
  to $g$. Consequently,
  $ tau: zeta^((i)) lr((x^(-1))) -> zeta^((i)) lr((x^(-t))), $
  and so $tau$ maps $a_i$ onto
  $ g^(-1) sum_(x in G) theta(x) zeta^((i)) lr((x^(-t))). $
  However, $x^n in {1}$ if and only if $(x^t)^n in {1}$, and so
  $theta(x) = theta(x^t)$. Therefore
  $ tau(a_i) = g^(-1) sum_(x in G) theta(x^t) zeta^((i)) lr((x^(-t))). $
  But as $x$ ranges over all elements of $G$, so does $x^t$, and thus
  $tau(a_i) = a_i$. We have thus shown that $a_i$ is invariant under all
  elements of the Galois group of $Q(epsilon)$ over $Q$, and so
  $a_i in Q inter R = Z$. Therefore $theta in char(G)$.
]

We shall now state (without proof) an interesting generalization of Theorem
@th:frobenius-power-class-character due to P. Hall [@bib:Hall1936]. Before
proceeding to the statement of Hall's theorem let us first give a modified
version of Corollary @cor:frobenius-character-power-sum. Let $a$ be some fixed
element of $frak(C)$, and let $d$ be the order of the centralizer of $a$ in $G$.
Then $g = c d$, and $(g,c n)^(-1) = c^(-1) (d,n)^(-1)$. On the other hand,
$ sum_(x^n in frak(C)) psi(x) = c sum_(x^n = a) psi(x). $
Therefore, Corollary @cor:frobenius-character-power-sum implies#footnote(
  numbering: _ => "†",
)[
  Note that Corollary @cor:frobenius-fixed-element-power-sum is equivalent to
  Theorem @th:frobenius-power-class-character.
]

#corollary[
  For fixed $a in G$ and any $psi in char(G)$, we have
  $ (n,d)^(-1) sum_(x^n = a) psi(x) in R, $
  where $d$ is the order of the centralizer of $a$.
]<cor:frobenius-fixed-element-power-sum>

Hall's generalization is as follows: Let $a_1,dots,a_r$ be fixed elements of
$G$, and let $f(x;a_1,dots,a_r)$ denote a word in the single variable $x$ and in
the elements $a_1,dots,a_r$. Let $S(f)$ be the sum of
#source(313)
the exponents to which $x$ occurs in $f$. We may now state

#idx("Hall theorem", target: [@th:hall-word-equation-character-sum])
#theorem(title: [P. Hall [@bib:Hall1936]])[
  Let $a_1,dots,a_r in G$ be fixed, and let $d$ be the order of the centralizer
  of ${a_1,dots,a_r}$ in $G$; that is,
  $d = "order of" {x in G: x a_1 = a_1 x, dots, x a_r = a_r x}$. Let
  $f_i lr((x;a_1,dots,a_r))$, $1 <= i <= k$, be words in $x,a_1,dots,a_r$, and
  suppose
  $ n divides S(f_i), quad 1 <= i <= k. $
  Define
  $ A = {x in G: f_i lr((x;a_1,dots,a_r)) = 1, 1 <= i <= k}. $
  Then for each $psi in char(G)$ we have
  $ (n,d)^(-1) sum_(x in A) psi(x) in R. $
]<th:hall-word-equation-character-sum>

We shall not give the proof of this theorem here since it involves detailed
considerations of $p$-groups and is essentially group-theoretic in nature. Also
see Sehgal [@bib:Sehgal1962].

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $H$ be a subgroup of $G$, and let $frak(C)' subset frak(C)$ where
  $frak(C)'$ is a conjugate class of $H$ containing $c'$ elements, and $frak(C)$
  is a conjugate class of $G$ containing $c$ elements. If $g = [G:1]$ and
  $h = [H:1]$, show that there exists an integer $u in Z$ such that
  $ frac(g, (g,n c)) = u dot.op frac(h, (h,n c')) $
  where $n$ is some fixed positive integer.
]<exc:subgroup-class-gcd-divisibility>

#exercise[
  Let $S$ be the union of a collection of conjugate classes in $G$, and set
  $g = [G:1]$. Let $n$ be a fixed positive integer, and define
  $ theta(x) = cases(g slash (g,n) quad x^n in S, 0 quad x^n in.not S), $
  Using Theorem @th:frobenius-power-class-character, prove that
  $theta in char_R lr((G))$.
]<exc:union-class-power-character>
