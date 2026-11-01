#import "main-defs.typ": *
#import "statements.typ": *

#source(492)
== Separable Algebras
<sec:separable-algebras>

In §@sec:separable-extensions-of-the-base-field we proved that if $E$ is a
finite separable extension field of $K$ and if $A$ is a semi-simple algebra over
$K$, then $A^E = A ⊗_K E$ is a semi-simple algebra. In this section, we shall
characterize those algebras $A$ over $K$ such that $A^E$ is semi-simple for
_every_ extension field $E$ of $K$. The main result we shall obtain is due to D.
G. Higman [@bib:Higman1955b] and is used in the theory of integral
representations presented in Chapter~@ch:integral-representations.

#definition[
  #idx("Separable algebras", "definition of", target: [@def:separable-algebra])
  An algebra $A$ over a field $K$ is called a _separable algebra_ (over $K$) if
  $A^E = A ⊗_K E$ is a semi-simple algebra over $E$ for every extension field
  $E$ of $K$. In particular $A^K ≅ A$ must be semi-simple if $A$ is separable.
]<def:separable-algebra>

#theorem[
  An algebra $A$ over $K$ is separable if and only if there exists an extension
  field $E$ of $K$ such that $A^E$ is isomorphic to a direct sum of full matrix
  algebras over $E$.
]<th:separable-algebra-matrix-splitting>
#proof[
  First let $A$ be separable over $K$, and let $E$ be an algebraically closed
  field containing $K$. Then by Definition @def:separable-algebra, $A^E$ is
  semi-simple; hence
  $ A^E ≅ A^((1)) ∔ dots ∔ A^((s)) $
  where the $lr({A^((i))})$ are finite-dimensional simple algebras over the
  algebraically closed field $E$. By the results of
  §@sec:theorems-of-burnside-frobenius-and-schur, each $A^((i)) ≅ E_(n_i)$ for
  some integer $n_i > 0$, and we have proved the “only if” part of the theorem.

  Conversely, suppose that for some extension field $E$ of $K$, we have
  $ A^E ≅ E_(n_1) ∔ dots ∔ E_(n_s) $
  <eq:separable-algebra-split-matrix-decomposition>
  for some positive integers $n_1, dots, n_s$. Let $F$ be an arbitrary extension
  field of $K$; we have to prove that $A^F$ is semi-simple. First, we show that
  there exists a common extension field $F E$ of both $F$ and $E$. In fact, let
  $F ⊗_K E$ be the tensor product algebra of $F$ and $E$. The fields $F$ and $E$
  may be identified with subfields $F ⊗ 1$ and $1 ⊗ E$ of $F ⊗_K E$. By the
  maximum principle (§@sec:completely-reducible-modules), there exists a maximal
  ideal $M$ of $F ⊗_K E$. Then $(F ⊗_K E) slash M$ is a field $F E$. Moreover
  the natural homomorphism of $F ⊗_K E$ onto $F E$ maps both $F$ and $E$
  isomorphically onto subfields of $F E$. Thus, after the identifications have
  been made, $F E$ can be viewed as a common extension field of $F$ and $E$.

  #source(493)Now we are ready to prove that $A^F$ is semi-simple. From
  @eq:separable-algebra-split-matrix-decomposition, we obtain
  $
    A^(F E) ≅ (A^E)^(F E) ≅ E_(n_1)^(F E) ∔ dots ∔ E_(n_s)^(F E)
    ≅ (F E)_(n_1) ∔ dots ∔ (F E)_(n_s);
  $
  consequently $A^(F E)$ is a semi-simple algebra. On the other hand,
  $ A^(F E) ≅ (A^F)^(F E) ≅ (A ⊗_K F) ⊗_F F E. $
  <eq:common-field-scalar-extension>
  If $A^F$ is not semi-simple, then $A^F$ has a non-zero nilpotent ideal, and it
  follows from @eq:common-field-scalar-extension that $A^(F E)$ also has a
  non-zero nilpotent ideal, contrary to the fact that $A^(F E)$ is semi-simple.
  Therefore $A^F$ is semi-simple, and Theorem
  @th:separable-algebra-matrix-splitting is proved.
]

Theorem @th:separable-algebra-matrix-splitting has the disadvantage that in
order to use it to decide whether an algebra $A$ is separable, it is necessary
to consider algebras $A^E$ for extension fields $E$ of $K$, just as in the
original definition (@def:separable-algebra). The main purpose of this section
is to give an #idx("Separability, intrinsic criterion for")_intrinsic_ criterion
for separability, so that separability can be decided in the original algebra
$A$ without passing to extensions $A^E$. For this we shall use the theory of
Frobenius algebras from Chapter~@ch:frobenius-algebras.

Let $A$ be a Frobenius algebra over an arbitrary field $K$, and let $f$ be an
associative non-degenerate bilinear form on $A$. Let $lr({a_1, dots, a_n})$ and
$lr({b_1, dots, b_n})$ be a pair of dual bases of $A$ with respect to $f$, i.e.,
$f(a_i, b_j) = delta_(i j)$. Lemma @lem:casimir-averaging-module-homomorphism
implies that for all $a in A$, the element
$ c(a) = sum_(i=1)^n b_i a a_i in C(A), $
where $C(A)$ is the center of the algebra $A$.#footnote(numbering: _ => "†")[
  The mapping $c: A -> C$ will be referred to as the “#idx(
    "Gaschütz-Ikeda operator",
  )Gaschütz-Ikeda operator” associated with $f$.
] Let us set
$ Gamma(A) = lr({sum b_i a a_i, a in A}) = lr({c(a): a in A}). $
<eq:gaschutz-ikeda-center-ideal>
Then it is immediate that $Gamma(A)$ is an ideal in the center of $A$. It will
be shown now that the ideal $Gamma(A)$ is independent of the choice of the form
$f$ and the dual bases $lr({a_i})$ and $lr({b_i})$.

First, let $lr({a_i})$, $lr({b_i})$ and $lr({a'_i})$, $lr({b'_i})$ be two pairs
of dual bases of $A$ with respect to a fixed associative bilinear form $f$. Let
$
  a'_i = sum_j xi_(i j) a_j, quad b'_i = sum_j eta_(i j) b_j,
  quad xi_(i j), eta_(i j) in K.
$
Then for fixed $i$ and $j$ we have
$
  delta_(i j) & = f(a'_i, b'_j)
                = f(sum_k xi_(i k) a_k, sum_l eta_(j l) b_l) \
              & = sum_(k,l) xi_(i k) eta_(j l) f(a_k, b_l)
                = sum_(k,l) xi_(i k) eta_(j l) delta_(k l) \
              & = sum_k xi_(i k) eta_(j k).
$

#source(494)In terms of the matrices $(xi_(i j))$ and $(eta_(i j))$, we have
shown that
$ attach((xi_(i j)), tl: t) (eta_(i j)) = I^((n)). $
Now let $a in A$. Then
$
  sum_i b'_i a a'_i & = sum_i (sum_j eta_(i j) b_j) a (sum_k xi_(i k) a_k) \
                    & = sum_(j,k) (sum_i eta_(i j) xi_(i k)) b_j a a_k \
                    & = sum_(j,k) delta_(j k) b_j a a_k = sum_j b_j a a_j.
$

Now let $f_1$ and $f_2$ be non-degenerate associative bilinear forms on
$A times A -> K$. Then as we saw in the proof of Theorem
@th:frobenius-algebra-characterizations, the mappings $theta_1$ and $theta_2$
defined by
$ theta_i lr((y)) x = f_i lr((x,y)), quad i = 1,2, $
are $A$-isomorphisms of $lmodule(A, A)$ onto $(A_A)^*$. Therefore
$theta_2^(-1) theta_1$ is an $A$-automorphism of $lmodule(A, A)$, and we have
$ theta_2^(-1) theta_1 = c_R $
for some invertible element $c in A$. From this, we have
$theta_1 = theta_2 c_R$, and for all $x,y in A$, it follows that
$
  f_1 lr((x,y)) = theta_1 lr((y)) x = (theta_2 c_R)(y) x
  = theta_2 lr((y c)) x = f_2 lr((x,y c)).
$
Now let $lr({a_i})$ and $lr({b_i})$ be dual bases of $A$ with respect to $f_1$.
Then $lr({a_i})$ and $lr({b_i c})$ are dual bases with respect to $f_2$, and for
all $a in A$, we have
$ sum b_i a a_i = sum b_i c (c^(-1) a) a_i. $
Since $c^(-1) A = A$, our remarks show that $Gamma(A)$ is independent of the
choice of the form $f$ and the dual bases with respect to $f$.

#theorem(title: [D. G. Higman [@bib:Higman1955b]])[
  The following statements concerning a finite-dimensional algebra $A$ over a
  field $K$ are equivalent:
  #case-list(
    numbering: "(i)",
    [#case[$A$ is a separable algebra.]<case:separable-algebra-condition>],
    [#case[
      $A$ is a Frobenius algebra such that the ideal $Gamma(A)$ defined by
      @eq:gaschutz-ikeda-center-ideal coincides with the center of $A$.
    ]<case:separable-algebra-center-ideal>],
    [#case[
      For some $K$-basis $lr({a_1, dots, a_n})$ of $A$, there exist elements
      $a'_1, dots, a'_n$ in $A$ such that
      $ sum_(i=1)^n a'_i a_i = 1, $
      and such that, #source(495)for $a in A$,
      $
        a_i a = sum_(j=1)^n lambda_(i j) lr((a)) a_j,
        quad lambda_(i j) lr((a)) in K
      $
      implies
      $ a a'_i = sum_(j=1)^n a'_j lambda_(j i) lr((a)). $
    ]<case:separable-algebra-dual-coefficients>],
  )
]<th:higman-separable-algebra-criterion>
#proof[
  Statement @case:separable-algebra-condition implies
  @case:separable-algebra-center-ideal. Given that $A$ is separable, we know by
  Theorem @th:separable-algebra-matrix-splitting that there exists an extension
  field $E$ of $K$ such that $A ⊗_K E$ is a direct sum of full matrix algebras
  over $E$. We shall prove first of all that the statement
  @case:separable-algebra-center-ideal holds for the algebra $A ⊗_K E$ over $E$.
  Because $A ⊗_K E$ is a direct sum of full matrix algebras over $E$, $A ⊗_K E$
  has a basis over $E$ consisting of matrix units $lr({e_(i j)^k})$ where, for
  each $k$, the $lr({e_(i j)^k})$ are the matrix units in the $k$th matrix
  algebra. The $lr({e_(i j)^k})$ satisfy the multiplication rule
  $ e_(i j)^k e_(p q)^r = delta_(k r) delta_(j p) e_(i q)^k. $
  Define a bilinear form $f_E$ on $A^E times A^E -> E$ by its action on the
  basis elements as follows:
  $ f_E lr((e_(i j)^k, e_(p q)^r)) = delta_(k r) delta_(i q) delta_(j p). $
  It is clear that $f_E$ is non-degenerate, and we shall prove the associative
  law $f_E lr((x y,z)) = f_E lr((x,y z))$, $x,y,z in A^E$. We have
  $
    f_E lr((e_(i j)^k e_(q r)^p, e_(v w)^u))
    &= delta_(k p) delta_(j q) f_E lr((e_(i r)^k, e_(v w)^u)) \
    &= delta_(k p) delta_(j q) delta_(k u) delta_(i w) delta_(r v)
  $
  whereas
  $
    f_E lr((e_(i j)^k, e_(q r)^p e_(v w)^u))
    &= delta_(p u) delta_(r v) f_E lr((e_(i j)^k, e_(q w)^p)) \
    &= delta_(p u) delta_(r v) delta_(k p) delta_(i w) delta_(j q),
  $
  and it is clear that the two expressions are equal for all choices of the
  indices.

  From the properties of $f_E$, it follows by Theorem
  @th:frobenius-algebra-characterizations that $A ⊗_K E$ is a Frobenius algebra.
  For each basis element $e_(i j)^k$, define $(e_(i j)^k)^* = e_(j i)^k$; then
  $ f_E lr(((e_(i j)^k)^*, e_(q r)^p)) = 0 $
  unless $(e_(i j)^k)^*$ is the basis element $(e_(q r)^p)^*$ paired with
  $e_(q r)^p$, and we have
  $ f_E lr(((e_(q r)^p)^*, e_(q r)^p)) = 1. $
  #source(496)Therefore $lr({e_(i j)^k})$ and $lr({(e_(i j)^k)^*})$ form a pair
  of dual bases if we order the second basis in such a way that $(e_(i j)^k)^*$
  stands in the same position in the second basis as $e_(i j)^k$ stands in the
  first. Now let $b = sum_t e_(1 1)^t in A^E$. Applying the averaging process to
  $b$, we obtain
  $
    sum_(i,j,k) e_(i j)^k b e_(j i)^k
    &= sum_(i,j,k,t) e_(i j)^k e_(1 1)^t e_(j i)^k \
    &= sum_(i,j,k) e_(i j)^k e_(1 1)^k e_(j i)^k
    = sum_(i,k) e_(i i)^k = 1.
  $
  Therefore $Gamma(A^E)$ contains the identity element of $A^E$, and since
  $Gamma(A^E)$ is an ideal in the center of $A^E$, we have
  $Gamma(A^E) = C(A^E)$.

  Now we have to prove that @case:separable-algebra-center-ideal holds also for
  the algebra $A$ itself. Because $A$ is semi-simple, $A$ is a quasi-Frobenius
  algebra. In Exercise~@exc:semisimple-algebra-frobenius, we indicated that in
  fact $A$ is a Frobenius algebra. We shall give a fuller account of the details
  here. By part @case:frobenius-algebra-annihilator-dimensions of Theorem
  @th:frobenius-algebra-characterizations, it is sufficient to prove that for
  any left ideal $L$ in $A$,
  $ (L:K) + (r(L):K) = (A:K), $
  <eq:semisimple-annihilator-dimension>
  and a similar result for right ideals. Since $A$ is semi-simple, we have
  $L = A e$ for some idempotent $e$, and $r(L) = (1-e) A$. In order to prove
  @eq:semisimple-annihilator-dimension, it is enough to show that
  $(A e:K) = (e A:K)$. Let $e = e_1 + dots + e_k$ where the $e_i$ are primitive
  idempotents; then our problem reduces to proving that $(e_i A:K) = (A e_i:K)$
  for a primitive idempotent $e_i$. This has already been done in
  @lem:semisimple-left-right-ideal-dimensions, and the proof of
  @eq:semisimple-annihilator-dimension is completed. The same argument proves
  the analogous statement for right ideals, and we have shown that $A$ is a
  Frobenius algebra.

  Let $phi$ be a non-degenerate associative bilinear form on $A times A -> K$,
  and let $phi^E$ denote the extension of $phi$ to $A^E$. Let $lr({a_i})$,
  $lr({b_i})$ be dual bases of $A$ with respect to $phi$; then they are also
  dual bases of $A^E$ with respect to $phi^E$. By what has been proved, the
  equation
  $ sum_(i=1)^n b_i a a_i = 1 $
  <eq:separability-averaging-unit>
  has a solution for some $a in A^E$, since $Gamma(A^E) = C(A^E)$, and
  $Gamma(A^E)$ is independent of the choice of the bilinear form. The formula
  @eq:separability-averaging-unit is equivalent to the assertion that a certain
  system of linear equations with coefficients in $K$ has a solution in $E$. It
  is well known that there must then also exist a solution in $K$. Therefore
  @eq:separability-averaging-unit has a solution $a in A$, and it follows that
  $Gamma(A) = C(A)$. This completes the #source(497)proof that
  @case:separable-algebra-condition implies
  @case:separable-algebra-center-ideal.

  The implication @case:separable-algebra-center-ideal $->$
  @case:separable-algebra-dual-coefficients is obvious from the existence of an
  element $a^* in A$ such that $sum b_i a^* a_i = 1$; it is only necessary to
  take $a'_i = b_i a^*$, $1 <= i <= n$.

  Finally we have to prove that @case:separable-algebra-dual-coefficients
  implies @case:separable-algebra-condition. Let $E$ be an extension field of
  $K$; we shall prove that every left $A^E$-module $M$ is completely reducible.
  [For this argument, see also the proof of Theorem
  @th:separable-extension-preserves-semisimplicity.] Let $N$ be an
  $A^E$-submodule of $M$, and let $pi in Hom_E (M,M)$ be a projection of $M$
  upon $N$. Let $pi'$ be the linear transformation of $M$ defined by
  $ pi'(x) = sum (a'_i ⊗ 1) pi (a_i ⊗ 1) x, quad x in M. $
  Because of @case:separable-algebra-dual-coefficients, it follows as in the
  proof of Lemma @lem:casimir-averaging-module-homomorphism that
  $pi' in Hom_(A^E) (M,M)$. Moreover it is easily checked that $pi'$ is a
  projection on $M$ upon $N$. Therefore $N$ is an $A^E$-component of $M$, and
  $M$ is completely reducible. This completes the proof of the theorem.
]

#corollary[
  A finite algebraic extension field $E$ of $K$ is a separable algebra over $K$
  if and only if $E$ is a separable extension of $K$ in the sense of Galois
  theory.
]<cor:separable-field-algebra-equivalence>
#proof[
  This result is immediate from Theorem @th:higman-separable-algebra-criterion
  and the results of §@sec:separable-extensions-of-the-base-field.
]

#theorem[
  Let $B$ be a semi-simple algebra and $A$ a separable algebra over $K$. Then
  $A ⊗_K B$ is semi-simple.
]<th:separable-algebra-semisimple-tensor-product>
Using Theorem @th:higman-separable-algebra-criterion, we can prove Theorem
@th:separable-algebra-semisimple-tensor-product by an argument wholly analogous
to the proof of Theorem @th:separable-extension-preserves-semisimplicity, and we
shall leave this discussion as an exercise for the reader.

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Prove that, if the group algebra $K G$ of a finite group $G$ over a field $K$
  is semi-simple, then $K G$ is a separable algebra over $K$.
]<exc:semisimple-group-algebra-separable>

#exercise[
  Let $A$ be a semi-simple algebra over $K$, and let $A = A_1 ⊕ dots ⊕ A_r$
  where the $lr({A_i})$ are simple algebras over $K$ with centers
  $lr({C_1, dots, C_r})$, respectively. Prove that $A$ is a separable algebra if
  and only if each field $C_i$ is a separable extension field of $K$.
  #hint[@exc:semisimple-algebra-separable-centers][
    Use Exercises~@exc:division-algebra-separable-center-scalar-extension and
    @exc:inseparable-center-nilpotent-scalar-extension.
  ]<hint:semisimple-algebra-separable-centers>
]<exc:semisimple-algebra-separable-centers>
