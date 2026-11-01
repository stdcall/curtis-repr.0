#import "main-defs.typ": *
#import "statements.typ": *

== Separable Extensions of the Base Field
<sec:separable-extensions-of-the-base-field>

#idx(
  "Separable extensions of the base field",
  target: [@sec:separable-extensions-of-the-base-field],
)
#idx(
  "Base field",
  "separable extensions of",
  target: [@sec:separable-extensions-of-the-base-field],
)
In this section we prove that, if $A$ is a semi-simple algebra over a field $K$
and if $E$ is a finite separable extension field of $K$, then $A^E = A ⊗_K E$ is
a semi-simple algebra. (See §~@sec:extension-of-the-ground-field, especially
Exercise~@exc:inseparable-scalar-extension-radical). This section also contains
an application to representation theory and will serve as motivation for the
more elaborate theory of separable algebras to be presented in
§~@sec:separable-algebras.

Our methods in this section are based on the theory of Frobenius algebras.
Although we could make our presentation independent of
Chapter~@ch:frobenius-algebras, the reader will have a better appreciation of
our procedure if he has some familiarity with the results of Gaschütz and Ikeda
discussed in Chapter~@ch:frobenius-algebras. Some results from the theory of
finite separable field extensions such as are given in Zariski-Samuel
[@bib:Zariski1958] are also assumed.
#idx("Frobenius algebras")

Throughout this section, $E$ denotes a finite extension field of $K$. Let
$lr({e_1, dots, e_r})$ be a basis of $E$ over $K$. For any $x in E$, we have a
system of equations
$ x e_i = sum_(j=1)^r α_(i j) lr((x)) e_j, quad α_(i j) lr((x)) in K. $
<eq:field-multiplication-coefficients>
We set (see §~@ss:norm-algebraic-number of Chapter~@ch:algebraic-number-theory)
$
  T_(E slash K) lr((x)) = tr (α_(i j) lr((x))) = sum_(i=1)^r α_(i i) lr((x)).
$
<eq:field-trace-multiplication-matrix>
Then $T_(E slash K) lr((x))$ is a $K$-linear function on $E$ to $K$ and is
independent #source(472)of the choice of the basis $lr({e_1, dots, e_r})$ of $E$
over $K$. The only result from field theory which we assume is the following
characterization of separable extensions.

#claim[
  A finite extension field $E$ of $K$ is separable if and only if there exists
  an element $x in E$ such that $T_(E slash K) lr((x)) != 0$.
]<prop:separability-nonzero-field-trace>

For a proof, we refer the reader to Zariski and Samuel [@bib:Zariski1958],
Corollary to Theorem 22, p. 95. In particular,
@prop:separability-nonzero-field-trace implies that $E$ is always separable over
$K$ if $"char" K = 0$, since $T_(E slash K) lr((1)) = (E: K) != 0$ in this case.

Our main result is the following theorem:

#theorem[
  Let $E$ be a finite separable extension field of $K$, and let $A$ be a
  semi-simple algebra over $K$. Then $A^E$ is a semi-simple algebra over $E$.
]<th:separable-extension-preserves-semisimplicity>

#proof[
  First, we define a bilinear form $f$ on $E$ by setting
  $ f(x, y) = T_(E slash K) lr((x y)) $
  <eq:field-trace-bilinear-form>
  and will prove that $f$ is non-degenerate. If $f(x, E) = 0$ for $x != 0$, then
  since $x E = E$, we have
  $T_(E slash K) lr((x E)) = T_(E slash K) lr((E)) = 0$, contrary to
  @prop:separability-nonzero-field-trace. Since $f$ is obviously symmetric, we
  see also that $f(E, y) = 0$ implies $y = 0$, and therefore $f$ is
  non-degenerate. It is also clear from the definition that for all $x, y, z$ in
  $E$, we have
  $ f(x y, z) = f(x, y z). $
  Thus $f$ is a non-degenerate associative bilinear form on $E$, and therefore
  $E$ is a Frobenius algebra over $K$. Now let $lr({e_1, dots, e_r})$ and
  $lr({e'_1, dots, e'_r})$ be dual bases of $E$ over $K$, that is,
  $f(e_i, e'_j) = delta_(i j)$ for $1 <= i, j <= r$. We shall exploit the
  special nature of the form $f$ to prove that
  $ sum_(i=1)^r e_i e'_i != 0. $<eq:trace-dual-basis-product-nonzero>
  Suppose that @eq:trace-dual-basis-product-nonzero is false; then
  $sum e_i e'_i = 0$; and for each $j$, $1 <= j <= r$, we have, using
  @eq:field-multiplication-coefficients,
  $
    sum_(i=1)^r e_j e_i e'_i
    = sum_(i=1)^r sum_(k=1)^r α_(i k) lr((e_j)) e_k e'_i = 0.
  $
  Taking traces, we obtain
  $
    sum_(i,k=1)^r α_(i k) lr((e_j)) T_(E slash K) lr((e_k e'_i))
    = sum_(i,k=1)^r α_(i k) lr((e_j)) delta_(k i) = 0;
  $
  hence #source(473)$
    sum_(i=1)^r α_(i i) lr((e_j))
    = T_(E slash K) lr((e_j)) = 0, quad 1 <= j <= r.
  $
  It follows that $T_(E slash K) lr((x)) = 0$ for all $x in E$, contrary to
  @prop:separability-nonzero-field-trace. Therefore
  @eq:trace-dual-basis-product-nonzero is valid. If we set
  $x = (sum e_i e'_i)^(-1)$, we have
  $ sum_(i=1)^r e_i x e'_i = 1. $<eq:trace-dual-basis-normalization>

  With these preliminary steps out of the way, we are now ready to complete the
  proof of Theorem~@th:separable-extension-preserves-semisimplicity. It is
  sufficient to prove that, if $M$ is any finite-dimensional left $A^E$-module,
  then $M$ is completely reducible [see
  Theorem~@prop:semi-simple-all-modules-reducible]. Let $N$ be a non-zero
  $A^E$-submodule of $M$. Since $A^E$ contains the semi-simple subalgebra $A$,
  it follows that $N$ is an $A$-component of $M$. Therefore there exists a
  projection $pi in Hom_A lr((M, M))$ such that $pi(M) subset N$ and
  $pi bar_N = 1$. As in the proofs of the theorems of Gaschütz and Ikeda (see
  Chapter~@ch:frobenius-algebras), we define $pi' in Hom_K lr((M, M))$ by
  setting
  $ pi'(m) = sum_(i=1)^r e_i pi x e'_i m, quad m in M, $
  where $x in E$ is defined by @eq:trace-dual-basis-normalization. By
  Lemma~@lem:casimir-averaging-module-homomorphism we have
  $pi' in Hom_E lr((M, M))$. Since we have also $a e = e a$ for all $a in A$,
  $e in E$, it follows from the definition of $pi'$ that
  $pi' in Hom_A lr((M, M))$ and hence that $pi' in Hom_(A^E) lr((M, M))$. We
  have obviously $pi'(M) subset N$, and for $n in N$ we have
  $ pi'(n) = sum_(i=1)^r e_i pi x e'_i n = sum_(i=1)^r e_i x e'_i n = n $
  because of @eq:trace-dual-basis-normalization and the fact that
  $pi bar_N = 1$. We have proved that $pi'$ is an $A^E$-projection of $M$ upon
  $N$, and hence that $N$ is an $A^E$-component of $M$. Thus $M$ is completely
  reducible, and the theorem is proved.
  #idx("Gaschütz-Ikeda-Higman theory")
]

#corollary[
  Let $A$ be an arbitrary finite-dimensional algebra over $K$, and let $M$ be a
  completely reducible left $A$-module. Then, for any finite separable extension
  field $E$ of $K$, $M^E$ is a completely reducible left $A^E$-module.
]<cor:separable-extension-preserves-complete-reducibility>

#proof[
  Let $A_L$ denote the algebra of all linear transformations $a_L: m arrow a m$
  of $M$ determined by the elements of $A$. Since $M$ is completely reducible,
  $A_L$ has a faithful completely reducible module, and it follows from the
  results of Chapter~@ch:semi-simple-rings-and-group-algebras that $A_L$ is
  semi-simple. Then, by
  Theorem~@th:separable-extension-preserves-semisimplicity, $A_L^E$ is a
  semi-simple algebra, and #source(474)hence $M^E$ is a completely reducible
  $A_L^E$-module. This means that $M^E$ is a completely reducible $A^E$-module,
  and the corollary is proved.
]

As a special case of
Corollary~@cor:separable-extension-preserves-complete-reducibility, we may state

#corollary[
  Let $G$ be a finite group, $K$ an arbitrary field, and $M$ a completely
  reducible $K G$-module. Let $E$ be a finite separable extension field of $K$.
  Then $M^E$ is a completely reducible $E G$-module.
]<cor:separable-extension-group-module-reducibility>

Still another useful result is

#corollary[
  Let $A$ be an arbitrary finite-dimensional algebra over $K$, and let $E$ be a
  finite separable extension field of $K$. Then $rad A^E = (rad A)^E$.
]<cor:radical-separable-scalar-extension>

#proof[
  The inclusion $(rad A)^E subset rad A^E$ is clear, since $(rad A)^E$ is a
  nilpotent ideal. On the other hand, $M = A slash rad A$ is a completely
  reducible left $A$-module. By
  Corollary~@cor:separable-extension-preserves-complete-reducibility,
  $M^E = A^E slash (rad A)^E$ is a completely reducible left $A^E$-module.
  Therefore
  $ (rad A^E) M^E = 0, $
  and it follows that $rad A^E subset (rad A)^E$. This completes the proof.
]

We conclude this section with the following result on the existence of splitting
fields, which is a generalization of
Theorem~@th:group-algebra-number-splitting-field:

#theorem[
  Let $G$ be a finite group and $K$ a perfect field. Then there exists a
  splitting field $E supset K$ for $G$ such that $(E: K)$ is finite.
]<th:perfect-field-finite-splitting-extension>

#proof[
  [Cf. @prop:finite-splitting-extension.] Let $A$ denote the semi-simple algebra
  $K G slash rad K G$. The hypothesis implies that every finite extension field
  $E$ of $K$ is separable over $K$, and hence by
  Corollary~@cor:radical-separable-scalar-extension that
  $ A^E ≅ E G slash (rad K G)^E ≅ E G slash rad E G. $
  Therefore the irreducible $E G$-modules are the same as the irreducible
  $A^E$-modules, and it follows that $E$ is a splitting field for $G$ if and
  only if $E$ is a splitting field for $A$.

  Now let $K^*$ be the algebraic closure of $K$. We prove first that $A^(K^*)$
  is semi-simple. Suppose to the contrary that $a^* != 0$ belongs to a nilpotent
  two sided ideal in $A^(K^*)$. If $lr({a_1, dots, a_r})$ is a basis of $A$ over
  $K$, we have
  $ a^* = xi_1^* a_1 + dots + xi_r^* a_r, quad xi_i^* in K^*. $
  Then $a^* in A^E$ where $E = K(xi_1^*, dots, xi_r^*)$ is a finite separable
  extension #source(475)field of $K$, and thus $A^E$ is not semi-simple. This
  contradicts Theorem~@th:separable-extension-preserves-semisimplicity, and we
  have proved that $A^(K^*)$ is semi-simple. By @prop:finite-splitting-extension
  [which is essentially the argument of
  Theorem~@th:group-algebra-number-splitting-field], we can find a finite
  extension field $E$ of $K$ with $K subset E subset K^*$ such that $E$ is a
  splitting field for $A$. From our discussion in the first part of the proof,
  $E$ is also a splitting field for $G$, and the theorem is proved.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $D$ be a finite-dimensional division algebra over a field $K$, and let $C$
  be the center of $D$. Then $D supset C supset K$. Prove that if $C$ is
  separable over $K$, then $D^E = D ⊗_K E$ is semi-simple for all extension
  fields $E$ of $K$.
  #hint[@exc:division-algebra-separable-center-scalar-extension][
    Write
    $ D ⊗_K E = D ⊗_C (C ⊗_K E). $
    We have
    $ C ⊗_K E = K(alpha) ⊗_K E ≅ E[X] slash (f(X)) $
    for some element $alpha in C$, where $f(X) = "Irr" (alpha, K)$. Let
    $ f(X) = product_(i=1)^r f_i lr((X)) $
    in $E[X]$, where the $lr({f_i lr((X))})$ are distinct irreducible factors.
    It follows that
    $ C ⊗_K E ≅ F_1 ∔ dots ∔ F_r $
    where each $F_i ≅ E[X] slash (f_i lr((X)))$ is an extension field of $C$.
    Then
    $ D ⊗_K E = D ⊗_C (C ⊗_K E) ≅ sum D ⊗_C F_i $
    is semi-simple by Theorem~@th:central-simple-scalar-extension.
  ]<hint:division-algebra-separable-center-scalar-extension>
]<exc:division-algebra-separable-center-scalar-extension>

#exercise[
  Letting the notation be as in
  Exercise~@exc:division-algebra-separable-center-scalar-extension, prove that
  if $C$ is an inseparable extension of $K$, there exists a field $E supset K$
  such that $C ⊗_K E$ is not semi-simple.
  #hint[@exc:inseparable-center-nilpotent-scalar-extension][
    If $C$ is inseparable, then $"char" K = p > 0$, and there exists an element
    $alpha in C$ such that
    $
      "Irr" (alpha, K) = (X^p)^n + xi_1 (X^p)^(n-1) + dots + xi_n,
      quad xi_i in K.
    $
    Let $E$ be the field $K(xi_1^(1 slash p), dots, xi_n^(1 slash p))$. Then
    $ beta = alpha^n + xi_1^(1 slash p) alpha^(n-1) + dots + xi_n^(1 slash p) $
    belongs to the center of $C ⊗_K E$ and has the property that $beta != 0$ and
    $beta^p = 0$. Thus $C ⊗_K E$ is not semi-simple.
  ]<hint:inseparable-center-nilpotent-scalar-extension>
]<exc:inseparable-center-nilpotent-scalar-extension>
