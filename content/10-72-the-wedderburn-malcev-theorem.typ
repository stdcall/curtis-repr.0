#import "main-defs.typ": *
#import "statements.typ": *

== The Wedderburn-Malcev Theorem
<sec:the-wedderburn-malcev-theorem>

#idx("Wedderburn-Malcev theorem", target: [@sec:the-wedderburn-malcev-theorem])
We shall conclude this chapter with an application of the theory of separable
algebras. Our presentation follows closely a paper of #source(498)Hochschild
[@bib:Hochschild1941] in which the #idx("Levi-Malcev theorem for Lie algebras")
Levi-Malcev theorem for Lie algebras was also treated by the same method. The
results in this section seem to be the origin of the cohomology theory of
associative algebras (Hochschild [@bib:Hochschild1945], Cartan-Eilenberg
[@bib:Cartan1956].)

We begin with some elementary remarks concerning an algebra $A$ over a field
$K$, and left $A$-modules $M$. Throughout this section, as before, $A$ and $M$
are assumed to be finite dimensional over $K$. We shall omit some of the
computations, which the reader may easily fill in for himself.

#definition[
  #idx("Extension", "of a module", target: [@def:module-extension])
  #idx("Kernel of an extension of a module", target: [@def:module-extension])
  A left $A$-module $U$ is called an _extension_ of $M$ if there exists an
  $A$-homomorphism $phi$ of $U$ onto $M$. The kernel of $phi$ is called the
  _kernel of the extension_. The extension
  $ phi: U -> M $
  is called a #idx("Split extension")_split extension_ if the kernel of $phi$ is
  an $A$-direct summand of $U$.
]<def:module-extension>

#lemma[
  Let $phi: U -> M$ be an extension of $M$ with kernel $N$. The extension is a
  split extension if and only if there exists an $A$-homomorphism $psi$ of $M$
  into $U$ such that $phi psi = 1$.
]<lem:module-extension-splitting-section>
#proof[
  If $U$ is a split extension of $M$, then $U = N ⊕ M'$ for some $A$-submodule
  $M'$ of $U$. Then $phi$ maps $M'$ isomorphically upon $M$; for each $m in M$,
  we may let $psi(m)$ be the uniquely determined element in $M'$ such that
  $phi(psi(m)) = m$. Then $psi: M -> U$ is an $A$-homomorphism with the required
  property.

  The proof of the converse is the same as the argument following Definition
  @def:group-extension in Chapter~@ch:background, and we shall omit the details.
]

Now let $phi: U -> M$ be an arbitrary extension with kernel $N$, and let
$ T = Hom_K (M,N). $
Then $T$ becomes an $(A,A)$-bimodule if we define
$
  (tau a)m = tau(a m), quad (a tau)m = a(tau m),
  quad m in M, tau in T, a in A.
$
Let $psi$ be a $K$-homomorphism of $M$ into $U$ such that $phi psi = 1$; the
existence of $psi$ is clear since there exist $K$-subspaces of $U$ complementary
to $N$. Now we define $f in Hom_K (A,T)$ by
$ f(a)m = psi(a m) - a psi(m), quad a in A, m in M. $
<eq:module-extension-derivation>
Roughly speaking, $f$ measures the extent to which $psi$ misses being an
$A$-homomorphism. We note first that $f(a)m$ is indeed an element #source(499)of
$N$ because for all $a in A$ and $m in M$ we have
$
  phi(f(a)m) & = (phi psi)a m - phi(a psi(m)) \
             & = a m - a(phi psi(m)) = 0.
$
It is easily checked that $f$ is a $K$-homomorphism and that in addition, we
have
$ f(a b) = a f(b) + f(a)b, quad a,b in A. $
<eq:generalized-derivation-product-rule>
These remarks lead to the following definition:

#definition[
  #idx(
    "Generalized derivation, definition of",
    target: [@def:generalized-derivation],
  )
  Let $T$ be an arbitrary $(A,A)$-bimodule. A $K$-homomorphism $f: A -> T$ is
  called a _generalized derivation_ if
  $ f(a b) = a f(b) + f(a)b, quad a,b in A. $
]<def:generalized-derivation>
For any fixed $t in T$, the function $f: A -> T$ defined by
$ f(a) = a t - t a, quad a in A, $
<eq:inner-generalized-derivation>
is a generalized derivation called an #idx(
  "Inner generalized derivation, definition of",
) _inner generalized derivation_.

We leave it to the reader to check that @eq:inner-generalized-derivation does
indeed define a generalized derivation. The connection between these ideas and
extensions of modules is given by the following lemma:

#lemma[
  Let $phi: U -> M$ be an extension of a left $A$-module $M$ with kernel $N$,
  and let $psi: M -> U$ be a $K$-homomorphism such that $phi psi = 1$. The
  extension $phi: U -> M$ is a split extension if and only if the generalized
  derivation
  $ f: A -> T = Hom_K (M,N) $
  given by @eq:module-extension-derivation is inner.
]<lem:module-extension-inner-derivation>
#proof[
  First, suppose that $f$ is inner. Then there exists an element $tau in T$ such
  that
  $ f(a) = a tau - tau a, quad a in A. $
  Define a new $K$-homomorphism $psi': M -> U$ by the rule
  $ psi'(m) = psi(m) + tau(m), quad m in M. $
  Then $phi psi' = 1$ since $phi psi = 1$ and $phi tau = 0$. Moreover for all
  $a in A$ we have
  $
    psi'(a m) & = psi(a m) + tau(a m) \
              & = a psi(m) + f(a)m + (tau a)m \
              & = a psi(m) + (a tau - tau a)m + (tau a)m \
              & = a psi(m) + a tau(m) = a psi'(m).
  $
  <eq:inner-derivation-adjusted-section>
  #source(500)Therefore $psi' in Hom_A (M,U)$, and, by Lemma
  @lem:module-extension-splitting-section, $phi: U -> M$ is a split extension.

  Conversely, suppose there exists an $A$-homomorphism $psi^*: M -> U$ such that
  $phi psi^* = 1$. Define $tau in T$ by setting
  $ tau(m) = psi^* lr((m)) - psi(m). $
  Then $phi tau = 0$ so that $tau(m)$ is in $N$ as we claim. Moreover, for all
  $a in A$ we have, by reversing the argument
  @eq:inner-derivation-adjusted-section, the result that
  $ f(a)m = psi(a m) - a psi(m) = (a tau - tau a)m, $
  and this lemma is proved.#footnote(numbering: _ => "*")[
    The reader should compare this result and the concept of generalized
    derivations with their analogues in
    §@sec:introduction-integral-representations.
  ]
]

A second extension problem which arises naturally in the theory of algebras is
described in the following definition:

#definition[
  #idx("Extension", "of an algebra", target: [@def:algebra-extension])
  Let $B$ be a finite-dimensional algebra, let $phi: B -> A$ be a homomorphism
  of $B$ onto an algebra $A$, and let $N$ be the kernel of $phi$. Then $B$ is
  called an _extension_ of $A$ with kernel $N$ [cf. Definition
  @def:group-extension]. The extension $phi: B -> A$ is called a #idx(
    "Split extension",
  )_split extension_ if there exists an algebra homomorphism $psi$ of $A -> B$
  such that $phi psi = 1$.
]<def:algebra-extension>

As in the case of extensions of modules and groups [see
@lem:module-extension-splitting-section and the discussion following
@def:group-extension], the following result is easily proved:

#lemma[
  Let $phi: B -> A$ be an extension of $A$ with kernel $N$. The extension is a
  split extension if and only if there exists a subalgebra $A_1$ of $B$ such
  that $B$ is the semi-direct sum of $A_1$ and $N$ in the sense that
  $ B = A_1 ⊕ N quad ("vector space direct sum"). $
]<lem:algebra-extension-semidirect-splitting>

_Remark._ We point out that, if $B$ is the semi-direct sum of a subalgebra $A_1$
and a two-sided ideal $N$, it does not necessarily follow that $A_1 N = 0$ or
that $A_1$ is an ideal in $B$.

As in the case of modules, we can in certain cases associate with an extension
$phi: B -> A$ a function from $A$ to an $(A,A)$-bimodule. Let $psi$ be a
$K$-homomorphism of $A -> B$ such that $phi psi = 1$. Then, again letting $N$ be
the kernel of $phi$, the equation
#idx("Factor set", target: [@eq:algebra-extension-factor-set])
$ f(a,b) = psi(a b) - psi(a) psi(b), quad a,b in A, $
<eq:algebra-extension-factor-set>
defines a bilinear function $f: A times A -> N$ which measures the extent
#source(501)to which $psi$ fails to be an algebra homomorphism. Besides being
bilinear, $f$ satisfies another condition which is a consequence of the
associative law. We have from @eq:algebra-extension-factor-set
$
  psi((a b)c) & = psi(a b) psi(c) + f(a b,c) \
              & = psi(a) psi(b) psi(c) + f(a,b) psi(c) + f(a b,c)
$
whereas
$
  psi(a(b c)) & = psi(a) psi(b c) + f(a,b c) \
              & = psi(a) psi(b) psi(c) + psi(a) f(b,c) + f(a,b c).
$
Subtracting, we have
$ f(a b,c) - f(a,b c) + f(a,b) psi(c) - psi(a) f(b,c) = 0. $
We are ready to define the function $f$ abstractly as soon as we can make $N$
into an $(A,A)$-bimodule in which the operations are defined by
$ n a = n psi(a) $
and
$ a n = psi(a)n, quad n in N, a in A. $
This does not make $N$ into an $(A,A)$-bimodule except under special conditions.
A sufficient condition for these definitions to make $N$ into an
$(A,A)$-bimodule is that $N^2 = 0$. For in that case
$
  (n a)b - n(a b) & = (n psi(a)) psi(b) - n psi(a b) \
                  & = -n f(a,b) = 0
$
if $N^2 = 0$, since $f(a,b) in N$.

The next definition is motivated by what has been said, together with the easily
worked out condition in terms of $f$ for the extension to be split in the
special case $N^2 = 0$.

#definition[
  Let $A$ be an algebra over $K$ and $N$ an $(A,A)$-bimodule. A bilinear
  function $f: A times A -> N$ is called a _factor set_ provided that
  $ f(a b,c) - f(a,b c) + f(a,b)c - a f(b,c) = 0 $
  <eq:algebra-factor-set-cocycle>
  for all $a,b,c$ in $A$. The factor set $f$ is called a #idx(
    "Split factor set, definition of",
  )_split factor set_ provided that there exists a linear transformation
  $F: A -> N$ such that for all $a$ and $b$,
  $ f(a,b) = a F(b) - F(a b) + F(a)b. $
  <eq:algebra-split-factor-set>
]<def:algebra-factor-set>

#source(502)
#lemma[
  Let $phi: B -> A$ be an extension whose kernel $N$ has the property that
  $N^2 = 0$, and let $f$ be the factor set defined by
  @eq:algebra-extension-factor-set relative to a vector space homomorphism
  $psi: A -> B$ such that $phi psi = 1$. Then $f$ is a split factor set if and
  only if the extension is a split extension.
]<lem:algebra-extension-split-factor-set>
The proof is entirely analogous to the proof of Lemma
@lem:module-extension-splitting-section and will be omitted.

Now we come to an important property of separable algebras.

#theorem[
  Let $A$ be a separable algebra over a field $K$. Then every generalized
  derivation is inner and every factor set defined on $A$ is a split factor set.
]<th:separable-algebra-derivations-factor-sets>
#proof[
  The proof is based entirely on statement
  @case:separable-algebra-dual-coefficients of Theorem
  @th:higman-separable-algebra-criterion. We are given a basis
  $lr({a_1, dots, a_n})$ of $A$ together with a set of elements
  $lr({a'_1, dots, a'_n})$ in $A$ such that
  $ sum_i a'_i a_i = 1 $
  <eq:separability-dual-coefficient-unit>
  and for all $a in A$,
  $
    a_i a = sum_(j=1)^n lambda_(i j) lr((a)) a_j,
    quad lambda_(i j) lr((a)) in K,
    "implies" a a'_i = sum_(j=1)^n a'_j lambda_(j i) lr((a)).
  $
  <eq:separability-dual-coefficient-invariance>
  First, let $f: A -> T$ be a generalized derivation of $A$, and let
  $t = sum a'_i f(a_i)$. Then, using @eq:generalized-derivation-product-rule,
  @eq:separability-dual-coefficient-unit, and
  @eq:separability-dual-coefficient-invariance, we obtain the result that for
  all $a in A$,
  $
    a t - t a & = sum a a'_i f(a_i) - sum a'_i f(a_i)a \
              & = sum a a'_i f(a_i) - sum a'_i f(a_i a) + (sum a'_i a_i) f(a) \
              & = f(a).
  $
  Thus $f$ is an inner generalized derivation.

  Now let $h$ be a factor set, and let $F$ be the linear mapping of $A$ into the
  given $(A,A)$-bimodule defined by
  $ F(a) = sum h(a,a'_i) a_i. $
  Then, applying @eq:algebra-factor-set-cocycle to the first summand below and
  @eq:separability-dual-coefficient-unit and
  @eq:separability-dual-coefficient-invariance later on, we have
  $
    a F(b) - F(a b) + F(a)b
    &= sum a h(b,a'_i) a_i - sum h(a b,a'_i) a_i + sum h(a,a'_i) a_i b \
    &= sum h(a b,a'_i) a_i - sum h(a,b a'_i) a_i + sum h(a,b) a'_i a_i \
    &quad - sum h(a b,a'_i) a_i + sum h(a,a'_i) a_i b \
    &= h(a,b),
  $
  #source(503)and we have proved that $h$ is a split factor set. This completes
  the proof of Theorem @th:separable-algebra-derivations-factor-sets.
]

#theorem(title: [Wedderburn-Malcev])[
  Let $B$ be a finite-dimensional algebra over a field $K$ with radical $N$ such
  that the residue class algebra $A = B slash N$ is separable. Then there exists
  a semi-simple subalgebra $S$ of $B$ such that $B$ is the semi-direct sum of
  $S$ and $N$. If $S_1$ and $S_2$ are subalgebras such that $B = S_i ⊕ N$,
  $i = 1,2$, then there exists an element $n in N$ such that
  $S_1 = (1-n) S_2 (1-n)^(-1)$.
]<th:wedderburn-malcev>
#proof[
  #idx("Wedderburn-Malcev theorem", "proof of", target: [@th:wedderburn-malcev])
  We first prove the existence of at least one subalgebra $S$. We use induction
  on the dimension of $B$, assuming the truth of the first part of the theorem
  for all algebras of dimension less than the dimension of $B$. We may assume
  that $N^2 != 0$; otherwise the assertion of the theorem is immediate from
  Theorem @th:separable-algebra-derivations-factor-sets and Lemma
  @lem:algebra-extension-split-factor-set. Since $N^2 != 0$,
  $(B slash N^2:K) < (B:K)$. The radical of $B slash N^2$ is $N slash N^2$,
  since $N slash N^2$ is a nilpotent ideal and
  $(B slash N^2) slash (N slash N^2) ≅ B slash N = A$, which is separable by
  assumption. Therefore we can apply our induction hypothesis, and conclude that
  there exists a subalgebra $S_1$ of $B$ such that
  $ B = S_1 + N, quad S_1 inter N = N^2. $
  <eq:wedderburn-malcev-first-induction>
  Since $N != N^2$, $S_1 != B$. Moreover $S_1 slash N^2 ≅ A$, so that the
  induction hypothesis can be applied to $S_1$, yielding a subalgebra $S$ of
  $S_1$ such that
  $ S_1 = S + N^2, quad S inter N^2 = 0. $
  <eq:wedderburn-malcev-second-induction>
  Combining @eq:wedderburn-malcev-first-induction and
  @eq:wedderburn-malcev-second-induction, we obtain
  $ B = S + N, quad S inter N = 0, $
  and the first part of the theorem is proved.

  Now we prove Malcev's uniqueness assertion (Malcev [@bib:Malcev1942]). Given
  the subalgebras $S_1$ and $S_2$, there exist algebra homomorphisms $psi_1$ and
  $psi_2$ of $A$ into $B$ such that $phi psi_1 = 1$ and $phi psi_2 = 1$, where
  $phi$ is the natural mapping of $B -> A$, and $S_i = psi_i lr((A))$,
  $i = 1,2$. Because the $lr({psi_i})$ are algebra homomorphisms, $N$ becomes an
  $(A,A)$-bimodule if we define
  $ n a = n psi_2 lr((a)) $
  and
  $ a n = psi_1 lr((a)) n. $
  Then consider the function $f: A -> B$ defined by
  $ #source(504)f(a) = psi_1 lr((a)) - psi_2 lr((a)). $
  Since $phi psi_i = 1$, $i = 1,2$, $f(a) in N$ for all $a in A$, and we have,
  $
    f(a b) & = psi_1 lr((a b)) - psi_2 lr((a b)) \
           & = psi_1 lr((a)) [psi_1 lr((b)) - psi_2 lr((b))]
             + [psi_1 lr((a)) - psi_2 lr((a))] psi_2 lr((b)) \
           & = a f(b) + f(a)b, quad a,b in A.
  $
  Therefore $f$ is a generalized derivation, and by Theorem
  @th:separable-algebra-derivations-factor-sets there exists an element $n in N$
  such that
  $
    f(a) = psi_1 lr((a)) - psi_2 lr((a)) = a n - n a
    = psi_1 lr((a)) n - n psi_2 lr((a)), quad a in A.
  $
  Rewriting this equation, we have
  $ psi_1 lr((a)) [1-n] = [1-n] psi_2 lr((a)), quad a in A. $
  Since $n$ is a nilpotent element, $1-n$ is invertible. Therefore we have
  $ psi_1 lr((a)) = (1-n) psi_2 lr((a)) (1-n)^(-1) $
  for all $a in A$. In other words
  $ S_1 = (1-n) S_2 (1-n)^(-1), $
  and Theorem @th:wedderburn-malcev is proved.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Prove that if every generalized derivation of a finite-dimensional algebra $A$
  is inner, the algebra is separable. [Cf. Theorem
  @th:separable-algebra-derivations-factor-sets.]
]<exc:inner-derivations-characterize-separability>

#exercise[
  Let $K$ be a perfect field; that is, every finite algebraic extension of $K$
  is separable in the sense of Galois theory. A linear transformation $S$ on a
  vector space $V$ over $K$ is called completely reducible if $V$ is a
  completely reducible $K[S]$-module. Prove that every linear transformation $X$
  of $V$ over $K$ can be expressed as a sum of a completely reducible linear
  transformation $S$ and a nilpotent transformation $N$, such that both $S$ and
  $N$ belong to the algebra $K[X]$ generated by $X$. Prove that, if
  $X = S' + N'$ where $S'$ and $N'$ are completely reducible and nilpotent,
  respectively, and $S' N' = N' S'$, then $S = S'$, $N = N'$.
  #hint[@exc:perfect-field-jordan-decomposition][
    Apply Theorem @th:wedderburn-malcev.
  ]<hint:perfect-field-jordan-decomposition>
]<exc:perfect-field-jordan-decomposition>
