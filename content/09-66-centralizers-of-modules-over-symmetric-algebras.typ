#import "main-defs.typ": *
#import "statements.typ": *

== Centralizers of Modules over Symmetric Algebras
<sec:centralizers-of-modules-over-symmetric-algebras>

#idx(
  "Centralizers of modules over symmetric algebras",
  target: [@sec:centralizers-of-modules-over-symmetric-algebras],
)
#idx(
  "Symmetric algebras, centralizers of modules over",
  target: [@sec:centralizers-of-modules-over-symmetric-algebras],
)

In this section, we denote by $A$ a symmetric algebra (to be defined below) over
an arbitrary field, $M$ a left $A$-module, and $C = Hom_A (M,M)$ the centralizer
of $M$. We shall show that if the ideal $B = {a in A: a M = 0}$ is a component
of $A$, then there is a one-to-one correspondence between the $C$-components of
$M$ and the right ideal components of a certain two-sided ideal of $A$. These
results hold in particular if $A = K G$ is the group algebra of a finite group,
and were established in this case by Weyl [@bib:Weyl1937]. In
§@sec:irreducible-tensor-representations-of-gl-v we shall apply these results to
construct the irreducible tensor representations of the full linear group,
following the ideas of Weyl in his book [@bib:Weyl1939]. Our presentation is
based on two papers by Curtis ([@bib:Curtis1956], [@bib:Curtis1958].)

#definition[
  A finite-dimensional algebra $A$ over a field $K$ is called a _symmetric
  algebra_ if $A$ admits a non-degenerate bilinear form $f: A times A -> K$
  which is associative:
  $ f(a b,c) = f(a,b c), quad a,b,c in A, $
  and symmetric:
  $ f(a,b) = f(b,a), quad a,b,c in A. $
  #idx("Symmetric algebra", "definition of", target: [@def:symmetric-algebra])
]<def:symmetric-algebra>

#remark[
  It follows at once from the definition and the proof of Theorem
  @th:frobenius-algebra-characterizations that $A$ is symmetric if and only if
  there exists a linear function $nu: A -> K$ whose kernel contains no left or
  right ideals different from zero, and contains all additive commutators
  $a b-b a$, $a,b in A$.
]<rem:symmetric-algebra-kernel-functional>

#remark[
  We have the following inclusions for classes of finite-dimensional algebras
  over $K$:
  $
    {"group algebras"} & subset {"symmetric algebras"} \
    & subset {"Frobenius algebras"} subset {"quasi-Frobenius algebras"}.
  $
  The second inclusion is immediate by Theorem
  @th:frobenius-algebra-characterizations and Definition @def:symmetric-algebra,
  the third has already been proved, and we shall now prove the first. Let
  $A = K G$ be the group algebra of a finite group $G$ and #source(453)define
  the linear function $lambda$ on $A$ by setting
  $ lambda lr((sum_(g in G) a_g g)) = a_1. $
  We have already proved in Theorem @th:group-algebra-frobenius that the kernel
  of $lambda$ contains no non-zero left or right ideals. It remains to prove
  that
  $ lambda(a b-b a) = 0 $
  for all $a,b in A$. Let $a = sum alpha_g g$, $b = sum beta_g g$; then the
  coefficient of $1$ in $a b$ is $sum_(g h=1) alpha_g beta_h$, whereas the
  coefficient of $1$ in $b a$ is $sum_(g h=1) beta_h alpha_g$, and we have
  $lambda(a b-b a) = 0$ as required.
]<rem:group-algebras-symmetric>

Now we assume that $A$ is an arbitrary symmetric algebra with associative
symmetric form $f$. Let ${a_i}$ and ${b_j}$ be dual bases of $A$ with respect to
$f$. Because of the symmetry of $f$, we have two sets of relations
$
  a b_i = sum_j b_j lambda_(j i) lr((a))
  <=> a_i a = sum_j lambda_(i j) lr((a)) a_j
$
<eq:symmetric-dual-basis-right-coefficients>
and
$
  b_i a = sum_j mu_(i j) lr((a)) b_j
  <=> a a_i = sum_j a_j mu_(j i) lr((a)),
$
<eq:symmetric-dual-basis-left-coefficients>
instead of the formulas @eq:frobenius-dual-basis-right-coefficients and
@eq:frobenius-dual-basis-left-coefficients which we used in
§@sec:projective-and-injective-modules-for-a-frobenius-algebra.

Now let $M$ be a left $A$-module, and let $M^* = Hom_K (M,K)$ be the $K$-dual of
$M$ viewed as a right $A$-module according to the definition
$ (psi a)(x) = psi(a x), quad psi in M^*, x in M, a in A. $
<eq:symmetric-module-dual-action>
We define a mapping $tau: M times M^* -> A$ by the rule
$ tau(x, psi) = sum_i b_i psi(a_i x). $
<eq:symmetric-module-algebra-pairing>
The mapping $tau$ is obviously biadditive, and it is immediate by
@eq:symmetric-dual-basis-right-coefficients,
@eq:symmetric-dual-basis-left-coefficients, and @eq:symmetric-module-dual-action
that $tau$ is $A$-bilinear in the sense that
$ tau(a x+b y, psi) = a tau(x, psi) + b tau(y, psi) $
and
$ tau(x, phi a+psi b) = tau(x, phi)a + tau(x, psi)b, $
for all $x,y in M$, $a,b in A$, $phi,psi in M^*$. The function $tau$ is
non-degenerate. Suppose, for example, that
$ tau(x, psi) = 0 $
#source(454)
for all $x in M$; since the ${b_i}$ are linearly independent, we then have
$ psi(a_i x) = 0, quad 1 <= i <= (A:K), x in M, $
and since $1$ is a linear combination of the ${a_i}$, we have $psi(M) = 0$ and
$psi = 0$. Similarly, $tau(x, psi) = 0$ for all $psi$ implies $x = 0$.

Because of the $A$-bilinearity of the form $tau$, the set of all finite sums
$ sum tau(x_i, psi_i), quad x_i in M, psi_i in M^*, $
is a two-sided ideal in $A$ which we shall call the _#idx("Nucleus")nucleus_ of
$M$ and denote by $A_M$.

#definition[
  A left $A$-module $M$ is called _regular with respect to the pairing
  $tau$_ if the nucleus $A_M$ contains an idempotent $epsilon$ such that
  $a epsilon = epsilon a = a$ for all $a in A_M$.
]<def:module-regular-pairing>

The next theorem shows that any module $M$ is regular if either $A$ acts
faithfully on $M$ or if $A$ is semi-simple. The theory we shall present later in
this section is based on a number of formal calculations which can be performed
in case $M$ is a regular module; it is not known what happens if $M$ fails to be
regular.

#theorem[
  A left $A$-module $M$ over a symmetric algebra $A$ is regular with respect to
  the pairing $tau$ given by @eq:symmetric-module-algebra-pairing if either
  #case-list(
    numbering: "(i)",
    [#case[$A$ is semi-simple, or]<case:nucleus-semisimple-algebra>],
    [#case[$M$ is a faithful $A$-module.]<case:nucleus-faithful-module>],
  )
  In case @case:nucleus-faithful-module, $A_M$ coincides with $A$.
]<th:symmetric-module-regularity>

#proof[
  Since $A_M$ is a two-sided ideal in $A$, we have $A = A_M ⊕ A'$ for some
  two-sided ideal $A'$, if $A$ is semi-simple, and it follows that
  $A_M = epsilon A = A epsilon$ for some central idempotent $epsilon$, proving
  that $M$ is regular with respect to $tau$ in this case.

  The proof that $M$ is regular with respect to $tau$ when $M$ is faithful, lies
  somewhat deeper. First, let us make the stronger assumption that $M$ contains
  a direct summand $R$ which is isomorphic to $lmodule(A, A)$. Let $x in R$
  correspond to $1$ in $A$ under the isomorphism; then the elements ${a_i x}$,
  $1 <= i <= (A:K)$, are linearly independent over $K$. Therefore there exists
  for each $i$ an element $psi_i in M^*$ such that $psi_i lr((a_i x)) = 1$,
  $psi_i lr((a_j x)) = 0$, $j != i$. Then from
  @eq:symmetric-module-algebra-pairing we have $tau(x, psi_i) = b_i$,
  $1 <= i <= (A:K)$, and thus $A_M = A$, which of course implies that $M$ is
  regular with respect to $tau$.

  Now let $M$ be an arbitrary faithful module. Because $A$ is a quasi-Frobenius
  algebra, Theorem @th:faithful-module-reduced-regular-summand implies that the
  direct sum of $M$ with itself a certain number of times contains a direct
  #source(455)summand isomorphic to $lmodule(A, A)$. We have shown that, for
  this larger module $U$, $A_U = A$, and since $A_(U_1) = A_(U_2)$ for
  isomorphic $A$-modules $U_1$ and $U_2$, the proof of Theorem
  @th:symmetric-module-regularity will be completed if we can prove the
  following lemma:
]

#lemma[
  Let $M$ be the direct sum of $A$-submodules $M_1$ and $M_2$. Then
  $A_M = A_(M_1) + A_(M_2)$.
]<lem:module-nucleus-direct-sum>

#proof[
  We have $M^* = M_2^perp ⊕ M_1^perp$ where $M_2^perp$ can be identified with
  $M_1^*$, and $M_1^perp$ with $M_2^*$. Let $tau_i$ be the form
  @eq:symmetric-module-algebra-pairing associated with $M_i$, $i = 1,2$, where
  $M_(3-i)^perp$ is taken as $M_i^*$. Let $x in M$, $psi in M^*$; then
  $x = x_1+x_2$, $x_i in M_i$, and $psi = psi_1+psi_2$, $psi_i in M_(3-i)^perp$,
  $i = 1,2$. Then, from @eq:symmetric-module-algebra-pairing we have
  $
    tau(x, psi) & = sum b_i psi(a_i x)
                  = sum b_i psi_1 lr((a_i x_1)) + sum b_i psi_2 lr((a_i x_2)) \
                & = tau_1 lr((x_1,psi_1)) + tau_2 lr((x_2,psi_2)),
  $
  and it follows that $A_M = A_(M_1)+A_(M_2)$. This completes the proof of Lemma
  @lem:module-nucleus-direct-sum as well as the proof of Theorem
  @th:symmetric-module-regularity.
]

Now we proceed to investigate the properties of an arbitrary regular module $M$
with respect to a pairing $tau$ given by @eq:symmetric-module-algebra-pairing.
The identity element $epsilon$ in $A_M$ can be expressed in the form
$ epsilon = sum tau(x_i^0, psi_i^0), quad x_i^0 in M, psi_i^0 in M^*. $
For all $psi in M^*$ we have
$ tau(epsilon x-x, psi) = epsilon tau(x, psi)-tau(x, psi) = 0, $
and because of the non-degeneracy of the form $tau$ we conclude that
$epsilon x = x$ for all $x in M$. Similarly $psi epsilon = psi$ for all
$psi in M^*$.

Let $C = Hom_A (M,M)$, and write the elements of $C$ as right operators on $M$.
Our object is to study the properties of $M$ as a right $C$-module. Our first
result is that the $A$-module $M$ has the double centralizer property.

#theorem[
  Let $gamma in Hom_C (M,M)$. Then there exists an element $a in A_M$ such that
  $a x = gamma x$ for all $x in M$.
]<th:regular-symmetric-module-double-centralizer>

#proof[
  First, we construct for each pair $(psi,x) in M^* times M$ an endomorphism
  $psi square.stroked x$ of $M$ by the rule
  $ m(psi square.stroked x) = tau(m, psi)x, quad m in M. $
  <eq:module-pairing-centralizer-operator>
  For all $a in A$ we have, because of the bilinearity of $tau$,
  $
    (a m)[psi square.stroked x] = tau(a m, psi)x
    = a(tau(m, psi)x) = a(m(psi square.stroked x)),
  $
  and we have proved that $psi square.stroked x in C$ for all $psi in M^*$ and
  $x in M$. We #source(456)are given that $gamma in Hom_C (M,M)$; therefore in
  particular $gamma$ must commute with all the endomorphisms
  $psi square.stroked x$, and we have for all $m in M$,
  $ (gamma m) psi square.stroked x = gamma(m(psi square.stroked x)). $
  From this equation, we have by @eq:module-pairing-centralizer-operator the
  result that
  $ tau(gamma m, psi)x = gamma[tau(m, psi)x] $
  <eq:double-centralizer-pairing-compatibility>
  for all $m,x$ in $M$ and $psi in M^*$. Now let
  $ a = sum tau(gamma x_i^0, psi_i^0) in A_M, $
  where $epsilon = sum tau(x_i^0, psi_i^0)$ is the identity element of $A_M$.
  Applying @eq:double-centralizer-pairing-compatibility, we obtain for all
  $m in M$
  $
    a m = sum tau(gamma x_i^0, psi_i^0)m
    = gamma lr((sum tau(x_i^0, psi_i^0)m)) = gamma(epsilon m) = gamma m
  $
  since $epsilon m = m$, and Theorem
  @th:regular-symmetric-module-double-centralizer is proved.
]

We shall establish a connection between right ideals in $A_M$ and $C$-submodules
of $M$ in the following way. For each right ideal $I subset A_M$, $I M$ is a
$C$-submodule of $M$, and for each $C$-submodule $R$ of $M$,
$ tau(R, M^*) = {sum tau(u_i, psi_i): u_i in R, psi_i in M^*} $
is a right ideal of $A$ contained in $A_M$, because of the bilinearity of $tau$.
In particular, $tau(M, M^*) = A_M$.

The mappings $I arrow.r I M$ and $R arrow.r tau(R, M^*)$ have the following
properties:
$ I supset tau(I M, M^*), quad R supset tau(R, M^*)M, $
<eq:nucleus-module-ideal-inclusions>
the first since $tau(I M, M^*) = I tau(M, M^*) subset I$ because $I$ is a right
ideal in $A_M$, the second because for all $r in R$, $psi in M^*$, $x in M$,
$ tau(r, psi)x = r(psi square.stroked x) $
and $R$ is a $C$-submodule of $M$. We are interested in the cases when these
inclusions can be replaced by equality.

#lemma[
  Let $R$ be a $C$-component of $M$. Then there exists an idempotent $e in A_M$
  such that $tau(R, M^*) = e A$ and $tau(R, M^*)M = R$.
]<lem:centralizer-component-nucleus-ideal>

#proof[
  Let $pi$ be a projection of $M$ upon $R$ which belongs to $Hom_C (M,M)$. By
  the proof of Theorem @th:regular-symmetric-module-double-centralizer,
  $pi x = e x$, $x in M$, where
  $ e = sum tau(pi x_i^0, psi_i^0) in tau(R, M^*). $
  If $a = sum tau(r_i, psi_i)$ is an arbitrary element of $tau(R, M^*)$, then
  #source(457)
  $ e a = sum tau(e r_i, psi_i) = a $
  since $e r_i = pi r_i = r_i$ for $r_i in R$. Therefore $tau(R, M^*) = e A$ and
  $e^2 = e$. Now let $x in R$; then $x = e x in tau(R, M^*)M$. In view of
  @eq:nucleus-module-ideal-inclusions, this implies $R = tau(R, M^*)M$, and
  Lemma @lem:centralizer-component-nucleus-ideal is proved.
]

#lemma[
  Let $I = e A$ where $e^2 = e in A_M$. Then $I M = e M$ is a $C$-component of
  $M$, and $tau(I M, M^*) = I$.
]<lem:nucleus-idempotent-centralizer-component>

#proof[
  We have $I M = e A M = e M$ and $M = e M ⊕ (1-e)M$, where $e M$ and $(1-e)M$
  are $C$-submodules of $M$, thus proving the first statement. For the second,
  let $a in I$; then
  $ a = a epsilon = sum tau(a x_i^0, psi_i^0) in tau(I M, M^*). $
  This result combined with @eq:nucleus-module-ideal-inclusions proves the
  second statement, and Lemma @lem:nucleus-idempotent-centralizer-component is
  established.
]

Now we come to the main theorem of this section.

#theorem[
  Let $A$ be a symmetric algebra, and let $M$ be a regular module with respect
  to the pairing $tau$ defined by @eq:symmetric-module-algebra-pairing. The
  mappings
  $ I = e A arrow.r I M = e M $
  and
  $ R arrow.r tau(R, M^*), $
  between the set of right ideal components $I$ of $A_M$ and the $C$-components
  $R$ of $M$, are one-to-one and are inverses of each other. Two right ideals
  $I_1 = e_1 A$ and $I_2 = e_2 A$, generated by idempotents belonging to $A_M$,
  are $A$-isomorphic if and only if the $C$-modules $e_1 M$ and $e_2 M$ are
  $C$-isomorphic.
]<th:nucleus-centralizer-component-correspondence>

#proof[
  The fact that the mappings are one-to-one and are inverses of each other has
  already been proved in Lemmas @lem:centralizer-component-nucleus-ideal and
  @lem:nucleus-idempotent-centralizer-component. It remains to discuss the last
  statement of the theorem. Let $theta: e_1 A arrow.r e_2 A$ be an
  $A$-isomorphism, and let $theta(e_1) = a$, $theta^(-1)(e_2) = b$. Then
  $
    theta(e_1 c) = theta(e_1)c = theta(e_1)e_1 c = a e_1 c,
    quad c in A
  $
  and
  $
    theta^(-1)(e_2 d) = theta^(-1)(e_2)d = b e_2 d,
    quad d in A.
  $
  Therefore $e_2 A = a e_1 A$, $e_1 A = b e_2 A$. Moreover, $b a c = c$ for all
  $c in e_1 A$, and $a b d = d$ for all $d in e_2 A$. Now we define mappings
  $tilde(theta)$ and $tilde(xi)$ between $e_1 M$ and $e_2 M$ by the rules
  #source(458)
  $ tilde(theta)(e_1 x) = a e_1 x, quad x in M $
  and
  $ tilde(xi)(e_2 y) = b e_2 y, quad y in M. $
  It is clear that $tilde(theta)$ and $tilde(xi)$ are $C$-homomorphisms, and
  from what has been proved, it follows that these mappings are inverses of each
  other. Therefore $e_1 M$ and $e_2 M$ are $C$-isomorphic.

  Conversely, suppose we have a $C$-isomorphism $eta: x arrow.r eta x$ of
  $e_1 M$ onto $e_2 M$. Define
  $ overline(eta): sum tau(x_i, psi_i) arrow.r sum tau(eta x_i, psi_i) $
  for $x_i in e_1 M$, $psi_i in M^*$. Then $overline(eta)$ maps
  $tau(e_1 M, M^*) = e_1 A$ onto $tau(e_2 M, M^*) = e_2 A$. We prove next that
  $overline(eta)$ is well defined. Suppose that $sum tau(x_i, psi_i) = 0$,
  $x_i in e_1 M$, $psi_i in M^*$. Then
  $ 0 = sum tau(x_i, psi_i)M = sum x_i (psi_i square.stroked M), $
  and since $eta$ is a $C$-isomorphism,
  $
    0 = sum eta x_i (psi_i square.stroked M)
    = sum tau(eta x_i, psi_i)M.
  $
  <eq:centralizer-isomorphism-pairing-kernel>
  Since $epsilon = sum tau(x_i^0, psi_i^0)$ is a right identity element in
  $A_M$, we have by @eq:centralizer-isomorphism-pairing-kernel,
  $
    sum tau(eta x_i, psi_i) = sum tau(eta x_i, psi_i)epsilon
    = sum_j tau(sum_i tau(eta x_i, psi_i)x_j^0, psi_j^0) = 0,
  $
  and we have proved that $overline(eta)$ is well defined. A similar argument
  shows that
  $
    overline(theta): sum tau(x_i, psi_i)
    arrow.r sum tau(eta^(-1)x_i, psi_i),
  $
  for $x_i in e_2 M$, $psi_i in M^*$, is a well-defined mapping of
  $tau(e_2 M, M^*)$ onto $tau(e_1 M, M^*)$ such that
  $
    overline(eta)overline(theta) = 1,
    quad overline(theta)overline(eta) = 1.
  $
  Moreover, it is clear that the mappings $overline(theta)$ and $overline(eta)$
  are right $A$-homomorphisms between the right ideals $tau(e_2 M, M^*)$ and
  $tau(e_1 M, M^*)$. It follows that $tau(e_2 M, M^*) ≅ tau(e_1 M, M^*)$ as
  right $A$-modules. This completes the proof of Theorem
  @th:nucleus-centralizer-component-correspondence.
]

Of particular importance is the following special case of the preceding theorem:

#source(459)
#theorem[
  Let $A$ be a symmetric algebra and $M$ a left $A$-module such that $M$ is
  regular relative to the pairing $tau$, and suppose that the nucleus $A_M$ of
  $tau$ is a semi-simple ring. Let $C = Hom_A (M,M)$. Then
  #case-list(
    numbering: "(i)",
    [#case[
      $I arrow.r I M$ is a one-to-one mapping of the set of all right ideals of
      $A_M$ onto the set of all $C$-submodules of $M$. Every $C$-submodule has
      the form $e M$ where $e$ is an idempotent in $A_M$. The $C$-module $e M$
      is irreducible if and only if $e$ is a primitive idempotent in $A_M$.
    ] <case:semisimple-nucleus-submodule-correspondence>],
    [#case[$M$ is a completely reducible $C$-module.]
      <case:semisimple-nucleus-complete-reducibility>],
  )
]<th:semisimple-nucleus-centralizer-modules>

#proof[
  Because $A_M$ is semi-simple, it follows easily from the structure theory that
  $A_M$ is a completely reducible right $A_M$-module, and every right ideal of
  $A_M$ is a component of $A_M$. Now let $e$ be a primitive idempotent in $A_M$;
  we shall prove that $e M$ is an irreducible $C$-submodule of $M$. In fact, let
  $R$ be a non-zero $C$-submodule of $e M$. Then from Lemma
  @lem:nucleus-idempotent-centralizer-component, we obtain
  $ e A = tau(e M, M^*) supset tau(R, M^*), $
  and since $e A = e A_M$ is a minimal ideal in $A_M$ and $tau(R, M^*) != 0$, we
  have
  $ e A = tau(R, M^*). $
  Then by @eq:nucleus-module-ideal-inclusions,
  $ tau(R, M^*)M = e M subset R, $
  and we have proved that $e M$ is an irreducible $C$-module. Because $A_M$ is a
  completely reducible right $A_M$-module, we have $A_M = sum e A_M$, where the
  ${e A_M}$ are minimal right ideals. It follows that
  $ M = sum e M, $
  where the ${e M}$ are irreducible $C$-modules, and by Theorem
  @th:complete-reducibility-equivalences, $M$ is a completely reducible
  $C$-module, and every $C$-submodule of $M$ is a component of $M$. The
  preceding theorem can now be applied, and shows that the mapping
  $I arrow.r I M$ carries the set of right ideals of $A_M$ onto the set of all
  $C$-submodules of $M$, and Theorem @th:semisimple-nucleus-centralizer-modules
  is completely proved.
]

We remark that all the hypotheses of Theorem
@th:semisimple-nucleus-centralizer-modules are automatically satisfied if
$A = K G$ is a semi-simple group algebra.

In applications of this theory, it may be easy to find primitive idempotents in
$A$ but difficult to tell whether they belong to the ideal $A_M$. Because of
this problem, the following result is often useful.

#source(460)
#corollary[
  Let $A$ and $M$ satisfy the hypotheses of Theorem
  @th:semisimple-nucleus-centralizer-modules. Let $e$ be any primitive
  idempotent in $A$. Then either $e M = 0$ or $e M$ is an irreducible
  $C$-submodule of $M$.
]<cor:symmetric-primitive-idempotent-centralizer-module>

#proof[
  Because $M$ is regular with respect to $tau$, there is an idempotent
  $epsilon in A_M$ such that $epsilon a = a epsilon = a$ for all $a in A_M$, and
  $epsilon m = m$ for all $m in M$. Now let $B = {b in A: b M = 0}$. Then, since
  $epsilon = sum tau(x_i, psi_i)$, $b in B ∩ A_M$ implies $b = b epsilon = 0$.
  For all $a in A$, $a epsilon - epsilon a in
  B ∩ A_M$, and it follows that $epsilon$ is a central idempotent in $A$. If $e$
  is any primitive idempotent in $A$, then
  $ e = e epsilon + e (1-epsilon) $
  where $e epsilon$ and $e (1-epsilon)$ are orthogonal. Since $e$ is a primitive
  idempotent, either $e epsilon = e$ and $e in A_M$ so that by Theorem
  @th:semisimple-nucleus-centralizer-modules, $e M$ is an irreducible
  $C$-module, or $e (1-epsilon) = e$ and $e M = 0$. This completes the proof of
  the Corollary.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Prove that any semi-simple algebra $A$ over an algebraically closed field is a
  symmetric algebra.
  #hint[@exc:semisimple-algebra-algebraically-closed-symmetric][
    Use the trace function in each of the simple components of $A$.
  ] <hint:semisimple-algebra-algebraically-closed-symmetric>
]<exc:semisimple-algebra-algebraically-closed-symmetric>

#exercise[
  Let $M$ be a left $A$-module for a symmetric algebra $A$, and let $B$ be the
  annihilating ideal of $M$. Prove that $M$ is regular if and only if
  $A = A_M ⊕ B$. Use this result to find an example of a module for a symmetric
  algebra $A$ which is not regular.
  #hint[@exc:regular-symmetric-module-annihilator-complement][
    Consider the algebra $A$ with basis ${1,n}$ where $n^2 = 0$.
  ] <hint:regular-symmetric-module-annihilator-complement>
]<exc:regular-symmetric-module-annihilator-complement>

#exercise[
  Let $A = K G$ be the group algebra of a finite group. Then ${g_1,g_2,dots}$
  and ${g_1^(-1),g_2^(-1),dots}$ are dual bases of $K G$ with respect to the
  bilinear form $f$ which assigns to the pair $(x,y)$ the coefficient of $1$ in
  the product $x y$. Let $M$ be a left $K G$-module and $M^*$ the $K$-dual of
  $M$. For $psi in M^*$, $x in M$, let $psi ⊗ x$ be the linear transformation
  $u arrow.r psi(u)x$. Let $tau$ be the function defined by
  @eq:symmetric-module-algebra-pairing, and $psi square.stroked x$ by
  @eq:module-pairing-centralizer-operator. Prove that
  $ psi square.stroked x = sum_(g in G) g^(-1)(psi ⊗ x)g. $
  Prove that every element of $C = Hom_(K G) (M,M)$ is a sum of transformations
  $psi square.stroked x$ if and only if $M$ is a projective $K G$-module. \[Use
  the results of
  §@sec:projective-and-injective-modules-for-a-frobenius-algebra.\]
]<exc:group-algebra-centralizer-averaged-rank-one>

#exercise[
  (See Fitting [@bib:Fitting1932].) Let $A$ be a symmetric algebra over $K$ and
  $M$ a left $A$-module which is regular with respect to the pairing $tau$. Show
  that for any primitive idempotent $e$ in $A$, either $e M = 0$ or $e M$ is a
  $C$-component of $M$. For any $C$-component $R$ of $M$, prove that
  $ tau(R, M^*) = {a in A_M: a M subset R}. $
]<exc:symmetric-module-component-nucleus-characterization>
