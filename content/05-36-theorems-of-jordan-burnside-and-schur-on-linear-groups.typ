#import "main-defs.typ": *
#import "statements.typ": *

== Theorems of Jordan, Burnside, and Schur on Linear Groups
<sec:theorems-of-jordan-burnside-and-schur-on-linear-groups>

#idx(
  "Jordan theorem on linear groups",
  target: [@sec:theorems-of-jordan-burnside-and-schur-on-linear-groups],
)
#idx(
  "Schur theorem of linear groups",
  target: [@sec:theorems-of-jordan-burnside-and-schur-on-linear-groups],
)
#idx(
  "Schur theorems",
  target: [@sec:theorems-of-jordan-burnside-and-schur-on-linear-groups],
)
Throughout this section, let $K$ be the complex field, $GL(n, K)$ the group of
all non-singular $n times n$ matrices over $K$. A subgroup $G$ of $GL(n, K)$ is
_periodic_ if each $g in G$ is of finite order, that is, $g^m=1$ for some
positive integer $m$. We call $G$ _periodic of bounded period_ if there is an
upper bound on the orders of the elements of $G$, or equivalently, if there
exists a positive integer $m$ such that $g^m=1$ for all $g in G$.

Burnside conjectured that a finitely generated abstract group of bounded period
must necessarily be finite. This has been established for small values of $m$
(see Hall [@bib:Hall1959]), but recently a negative example to this conjecture
has been announced (Novikov [@bib:Novikov1959]). Nevertheless, #source(263)we
may prove

#theorem(title: [Burnside [@bib:Burnside1911]])[
  Every periodic subgroup of $GL(n, K)$ of bounded period is finite.
  #idx(
    "Burnside theorem of linear groups",
    target: [@th:burnside-bounded-period-linear-finite],
  )
  #idx(
    "Finite periodic subgroup",
    target: [@th:burnside-bounded-period-linear-finite],
  )
]<th:burnside-bounded-period-linear-finite>
#proof[
  Let $G$ be a subgroup of $GL(n, K)$ such that $g^m=1$ for all $g in G$, where
  $m$ is some fixed positive integer. Consider first the case where $G$ is an
  irreducible group of linear transformations acting on an $n$-dimensional
  vector space $M$ over $K$. Letting $chi(g)$ denote the trace of the linear
  transformation $g$, we see that for each $g in G$, the number $chi(g)$ is a
  sum of $n$ $m$th roots of unity. Therefore the set ${chi(g):g in G}$ has only
  a finite number of distinct elements. Relative to some fixed $K$-basis of $M$,
  let the matrix of $g in G$ be
  $ (f_(i j) lr((g)))_(1 <= i,j <= n), quad f_(i j) lr((g)) in K. $
  By Corollary~@cor:group-coordinate-independence, there exist $n^2$ elements
  $g_1,dots,g_(n^2) in G$ such that the $n^2$ $n^2$-tuples
  $ {f_(i j) lr((g_k)):1 <= i,j <= n}, quad 1 <= k <= n^2, $
  are linearly independent over $K$. For $g in G$, we have
  $
    chi(g_k g)=sum_(i=1)^n f_(i i) lr((g_k g))
    =sum_(i,j=1)^n f_(i j) lr((g_k)) f_(j i) lr((g)).
  $
  Regarding this as a set of $n^2$ linear equations in the $n^2$ unknowns
  ${f_(j i) lr((g))}$, we see that the rows of the matrix of coefficients are
  linearly independent over $K$, and hence there is a unique solution for the
  ${f_(j i) lr((g))}$, this solution of course depending on the values
  ${chi(g_k g)}$. But $chi$ takes on only a finite number of possible values,
  and hence so does each $f_(j i) lr((g))$. Therefore the group $G$ is finite in
  this case.

  We now use induction on $n$, and note that we have established the result when
  $G$ is irreducible. Now let $G$ be a reducible set of linear transformations.
  Relative to some $K$-basis of $M$, the matrices corresponding to the elements
  of $G$ take the form
  $ mat(delim: "[", bold(T)(g), bold(U)(g); bold(0), bold(V)(g)). $
  The $m$th power of such a matrix has $bold(T)^m lr((g))$ and
  $bold(V)^m lr((g))$ as diagonal blocks, and thus the groups
  $ {bold(T)(g):g in G}, quad {bold(V)(g):g in G} $
  are periodic groups of linear transformations of bounded period. By the
  induction hypothesis, both of these groups are finite.

  Set
  #source(264)
  $ H_1={g in G:bold(T)(g)=I}, quad H_2={g in G:bold(V)(g)=I}. $
  Then $H_1$ and $H_2$ are normal in $G$ and are of finite index. Hence also
  $[G:H_1 ∩ H_2]$ is finite. To complete the proof, we show that $H_1 ∩ H_2=1$.
  For if $g in H_1 ∩ H_2$, the matrix of $g$ is just
  $ mat(delim: "[", I, bold(U)(g); bold(0), I), $
  and its $m$th power is
  $ mat(delim: "[", I, m bold(U)(g); bold(0), I). $
  Hence $bold(U)(g)=bold(0)$, and so $g=1$. This completes the proof of
  Burnside's theorem.
]

We may remark that the result is false for $K$ an infinite field of
characteristic $p != 0$. For example, the matrices
$ {mat(1, alpha; 0, 1), alpha in K}, $
form an infinite group whose elements other than the identity have order $p$.

#theorem(title: [Schur [@bib:Schur1911b]])[
  Any finitely generated periodic subgroup of $GL(n, K)$ is finite.
  #idx(
    "Finitely generated periodic subgroup",
    target: [@th:schur-periodic-linear-finite],
  )
  #idx(
    "Schur theorem of linear groups",
    "proof of",
    target: [@th:schur-periodic-linear-finite],
  )
]<th:schur-periodic-linear-finite>
#proof[
  Let $bold(A)_1,dots,bold(A)_r$ generate a periodic subgroup $G$, and let $E$
  be the field obtained by adjoining to the rational field $Q$ the entries of
  all of these $r$ matrices. Then the entries of each $g in G$ lie in the field
  $E$, and so each characteristic root of any such matrix is a root of unity
  which satisfies an $n$th degree equation with coefficients in $E$. We shall
  show that there are finitely many such roots of unity, whence there will exist
  a positive integer $m$ such that each root of unity will be an $m$th root of
  unity. The matrix $g^m$ will have all its characteristic roots equal to $1$.
  Since also $g^m$ has finite order, it follows from
  Exercise~@exc:finite-order-matrix-exponent that $g^m=I$. Thus $G$ is of
  bounded period, and hence finite by Burnside's theorem.

  We complete the proof as follows: We may write
  $ E=Q(a_1,dots,a_k,a_(k+1),dots,a_t) $
  where the subscripts are so arranged that ${a_1,dots,a_k}$ form a
  transcendence basis for $E$ over $Q$. Let us set
  $ T=Q(a_1,dots,a_k). $
  #source(265)Then $a_(k+1),dots,a_t$ are algebraic over $T$, and hence
  $(E:T)=d$ is finite. Now let
  $ F={a in E:a "is algebraic over" Q}, $
  so that $F$ is a subfield of $E$. We shall prove that $(F:Q) <= d$. For let
  $alpha_1,dots,alpha_(d+1) in F$; these elements are linearly dependent over
  $T$, and thus we may find polynomials ${P_i lr((X_1,dots,X_k)):1 <= i <= d+1}$
  not all zero, with coefficients in $Q$, such that
  $ sum_(i=1)^(d+1) P_i lr((a_1,dots,a_k)) alpha_i=0. $
  Set
  $ R(X_1,dots,X_k)=sum_(i=1)^(d+1) P_i lr((X_1,dots,X_k)) alpha_i, $
  so that $R$ is a polynomial in $X_1,dots,X_k$ with algebraic coefficients. Let
  $R^sigma$ range over all possible conjugates of these polynomials and form
  $product_sigma R^sigma in Q[X_1,dots,X_k]$. This product vanishes at
  $(a_1,dots,a_k)$, hence must be the zero polynomial because ${a_1,dots,a_k}$
  are a transcendence basis for $E$ over $Q$. But then $R$ is the zero
  polynomial, so that if we choose $x_1,dots,x_k in Q$ so that some
  $P_i lr((x_1,dots,x_k)) != 0$, we see that
  $ 0=sum_i P_i lr((x_1,dots,x_k)) alpha_i $
  is a relation of linear dependence (over $Q$) among
  $alpha_1,dots,alpha_(d+1)$.

  Now let $rho$ be a primitive $m$th root of unity which satisfies a polynomial
  equation over $E$ of degree $n$, and set
  $ f(X)=op("Irr")(rho,E)=X^s+b_1 X^(s-1)+dots+b_s, $
  so that $s <= n$. Since $f(X) divides (X^m-1)$, we conclude that each
  $b_i in Q(root(m, 1))$ and thus that $f(X) in F[X]$. Let $f^sigma$ range over
  the conjugates of $f$; there are at most $d$ such conjugates. Then
  $ r(X)=product_sigma f^sigma in Q[X], $
  and $r(rho)=0$, whence $Phi_m lr((X)) divides r(X)$, where $Phi_m lr((X))$ is
  the cyclotomic polynomial of order $m$. Therefore
  $ n d >= s d >= "degree of" r(X) >= phi(m). $
  However $phi(m) -> infinity$ as $m -> infinity$, which proves that $m$ is
  bounded once $n$ and $d$ are known. This shows that there are only a finite
  #source(266)number of roots of unity which satisfy $n$th degree equations over
  $E$. This completes the proof of Theorem~@th:schur-periodic-linear-finite.
]

#corollary[
  Every periodic subgroup of $GL(n, K)$ is a completely reducible set of linear
  transformations.
  #idx(
    "Completely reducible set of linear transformations",
    target: [@cor:periodic-linear-complete-reducibility],
  )
]<cor:periodic-linear-complete-reducibility>
#proof[
  Let $G$ be a periodic subgroup of $GL(n, K)$, and let ${g_1,dots,g_r}$ be a
  maximal set of linearly independent elements of $G$. Every element of $G$ is a
  $K$-linear combination of these ${g_i}$. Let $H$ be the subgroup of $G$
  generated by ${g_1,dots,g_r}$. Then $H$ is finite by
  Theorem~@th:schur-periodic-linear-finite, and therefore by Maschke's theorem
  $H$ is completely reducible as a set of linear transformations. But if $M$ is
  the vector space on which $G$ and $H$ act, $G$-reducibility and
  $H$-reducibility are the same, since every element of $G$ is a $K$-linear
  combination of elements of $H$. This proves that $G$ is also completely
  reducible, and the corollary is established.
]

In order to derive further results on periodic subgroups of $GL(n, K)$, it will
be necessary for us to consider unitary matrices. We shall accordingly devote
the next few pages to a brief discussion of unitary matrices, in keeping with
our aim of making this book as self-contained as is practicable.

For each complex number $alpha$, let $overline(alpha)$ denote its complex
conjugate. If $M$ is an $n$-dimensional vector space over the complex field $K$,
we call a map $f:M times M -> K$ a _positive definite hermitian form_ if $f$ is
additive in each component separately, and
$
  f(alpha m,m')=alpha f(m,m'), quad f(m,m')=overline(f(m',m)), \
  f(m,m)>0 quad "for" m != 0,
$
where $m,m' in M$, $alpha in K$ (see Exercises @exc:invariant-hermitian-form–
@exc:unitary-complete-reducibility). The _unitary group_ on $M$ consists of all
$U in Hom_K lr((M,M))$ for which
$ f(U m,U m')=f(m,m'), quad m,m' in M. $
#idx("Hermitian form")#idx("Positive definite hermitian form")
#idx("Unitary group")
Choose $m_1 in M$ so that $f(m_1,m_1)=1$. Now let $m'_2 in M$, $m'_2 ∉ K m_1$,
and find $alpha in K$ such that
$ f(m_1,alpha m_1+m'_2)=0. $
Then set $m_2=beta(alpha m_1+m'_2)$, with $beta in K$ chosen so that
$f(m_2,m_2)=1$. Continuing in this way, we obtain a basis ${m_1,dots,m_n}$ of
$M$ such that
$ f(m_i,m_j)=delta_(i j), quad 1 <= i,j <= n. $
We call such a basis a _unitary basis_ of $M$.#idx("Unitary basis") We see at
once that a #source(267)transformation $U in Hom_K lr((M,M))$ is unitary if and
only if $U$ carries unitary bases onto unitary bases.
#idx("Unitary transformation")

Relative to a unitary basis of $M$, every $U in Hom_K lr((M,M))$ is represented
by a matrix $bold(U)$, and we find easily that $bold(U)$ is unitary if and only
if
$
  bold(U) dot attach(overline(bold(U)), tl: t)=I
$<eq:unitary-conjugate-transpose>
where $attach(overline(bold(U)), tl: t)$ is the transpose of the complex
conjugate of $bold(U)$. From the above, it follows that an $n times n$ matrix
$(u_(i j))$ is unitary if and only if
$ sum_(j=1)^n u_(i j) overline(u_(k j))=delta_(i k), quad 1 <= i,k <= n. $
<eq:unitary-matrix-row-orthogonality>
#idx("Unitary matrix")
The following theorem is an immediate consequence of the definitions, and we
omit its proof:

#theorem[
  #case-list(
    numbering: "(i)",
    [#case[Inverses of unitary matrices are unitary.]<case:unitary-inverses>],
    [#case[If $bold(U)$ and $bold(V)$ are unitary, so are
        $bold(V)^(-1) bold(U) bold(V)$ and $bold(U) bold(V)$.]
      <case:unitary-products-conjugates>],
    [#case[Every permutation matrix is
      unitary.]<case:permutation-matrix-unitary>],
    [#case[A triangular matrix which is unitary must be diagonal.]
      <case:triangular-unitary-diagonal>],
  )
]<th:unitary-matrix-properties>

A slightly more difficult result is

#theorem[
  Given a complex matrix $bold(A)$, there exists a unitary $bold(U)$ such that
  $bold(U)^(-1) bold(A) bold(U)$ is triangular.
]<th:unitary-triangularization>
#proof[
  Use induction on the size of $bold(A)$. Suppose $bold(A)$ is the matrix of a
  transformation $A in Hom_K lr((M,M))$ relative to some unitary basis of the
  vector space $M$. Replacement of $bold(A)$ by $bold(U)^(-1) bold(A) bold(U)$,
  $bold(U)$ unitary, amounts to change of unitary basis in $M$. Choose $m in M$,
  $m != 0$, to be a characteristic vector of $A$, so that $A m=alpha m$ for some
  $alpha in K$. The previous discussion shows that we can find a unitary basis
  ${m_1,dots,m_n}$ of $M$ with $m_1=beta m$ for some $beta in K$. Relative to
  this basis the matrix of $A$ is just
  $ mat(alpha, *; bold(0), bold(B)). $
  Use the induction hypothesis to triangularize $bold(B)$ by a unitary
  transformation, and the result is proved.
]

#corollary[
  If $bold(V)$ is unitary, there exists a unitary $bold(U)$ such that
  $bold(U)^(-1) bold(V) bold(U)$ is diagonal.
]<cor:unitary-diagonalization>
#proof[
  #source(268)Use @th:unitary-triangularization and
  @case:unitary-products-conjugates and @case:triangular-unitary-diagonal of
  @th:unitary-matrix-properties.
]

As an immediate consequence of the above, we have

#corollary[
  The characteristic values of a unitary matrix have absolute value $1$.
]<cor:unitary-characteristic-values>

We shall also need to know

#theorem[
  A pair of commuting unitary matrices can be simultaneously diagonalized by a
  unitary transformation.
  #idx(
    "Commuting unitary matrices",
    target: [@th:commuting-unitary-diagonalization],
  )
]<th:commuting-unitary-diagonalization>
#proof[
  Let $bold(U),bold(V)$ be commuting unitary matrices. We wish to show the
  existence of a unitary $bold(W)$ such that both $bold(W)^(-1) bold(U) bold(W)$
  and $bold(W)^(-1) bold(V) bold(W)$ are diagonal, and we may begin by taking
  $bold(U)$ in diagonal form, say
  $ bold(U)=op("diag"){alpha_1 I,dots,alpha_r I}, $
  where $alpha_1,dots,alpha_r$ are distinct. Since
  $bold(V) bold(U)=bold(U) bold(V)$, we have
  $ bold(V)=op("diag"){bold(V)_1,dots,bold(V)_r}. $
  Choose $bold(W)_i$ unitary such that $bold(W)_i^(-1) bold(V)_i bold(W)_i$ is
  diagonal, and set
  $ bold(W)=op("diag"){bold(W)_1,dots,bold(W)_r}. $
  Then both $bold(W)^(-1) bold(U) bold(W)$ and $bold(W)^(-1) bold(V) bold(W)$
  are diagonal matrices, and the proof is completed.
]

We have seen that any finite subgroup of $GL(n, K)$ can be identified with a
group of unitary transformations on an $n$ dimensional vector space (see
Exercise~@exc:invariant-hermitian-form). Indeed if $G$ is a finite group of
linear transformations acting on the $n$-dimensional space $M$, let $h$ be any
positive definite hermitian form on $M$, and set
$ f(m,m')=sum_(x in G) h(x m,x m'), quad m,m' in M. $
This yields a new positive definite hermitian form $f$ on $M$, and each $g in G$
is a unitary transformation on $M$ relative to $f$. From this we showed
(Exercise~@exc:unitary-complete-reducibility) that $G$ must be completely
reducible.

Suppose now that $G$ is an irreducible group of unitary transformations of $M$
relative to some positive definite hermitian form $f$. We claim that $f$ is
unique up to a non-zero constant factor. For let $f'$ be another such form for
which
$ f' lr((g m,g m'))=f' lr((m,m')), quad m,m' in M. $
Let ${m_1,dots,m_n}$ be a unitary basis of $M$ such that
$ f(m_i,m_j)=delta_(i j). $
#source(269)Then each $m in M$ is expressible as
$ m=sum_j f(m,m_j) m_j. $
Observe next that the map
$ m mapsto sum_j f' lr((m,m_j)) m_j $
is a $K$-homomorphism of $M$, and thus has a non-zero characteristic vector
$m_0$ relative to a characteristic root $lambda$, say. This gives
$ sum_j f' lr((m_0,m_j)) m_j=lambda m_0=lambda sum_j f(m_0,m_j) m_j, $
which implies that
$ f' lr((m_0,m_j))=lambda f(m_0,m_j) quad "for all" j, $
and thus that
$ f' lr((m_0,x))=lambda f(m_0,x) quad "for all" x in M. $
Let
$ N={m in M:f' lr((m,x))=lambda f(m,x) "for all" x in M}. $
Then $N != (0)$, and surely $N$ is a $G$-subspace of $M$. The irreducibility of
$M$ implies that $N=M$, and therefore
$ f' lr((m,x))=lambda f(m,x), quad m,x in M. $
In other words, $f'$ is a constant multiple of $f$, and clearly the multiplier
$lambda$ is different from zero.

Having completed our preliminary remarks on unitary transformations, we are
ready to resume our study of periodic subgroups of $GL(n, K)$. We have seen
above that every finite group of linear transformations on a vector space $M$
consists of unitary transformations relative to some positive definite hermitian
form on $M$. More generally we have

#theorem(title: [Schur [@bib:Schur1911b]])[
  Every periodic subgroup of $GL(M)$ consists of unitary transformations
  relative to some positive definite hermitian form on $M$. In other words,
  every periodic subgroup of $GL(n, K)$ is similar to a group of unitary
  transformations.
  #idx(
    "Schur theorem of linear groups",
    "proof of",
    target: [@th:periodic-linear-unitarization],
  )
]<th:periodic-linear-unitarization>
#proof[
  Because of @cor:periodic-linear-complete-reducibility, it suffices to prove
  the result for $G$ an irreducible periodic subgroup of $GL(M)$. The argument
  in @cor:periodic-linear-complete-reducibility shows the existence of a finite
  irreducible subgroup $H$ contained in $G$. But then $H$ consists of unitary
  transformations for some form $f$ on $M$. We shall show that for each
  $g in G$,
  #source(270)
  $ f(g m,g m')=f(m,m'), quad m,m' in M, $<eq:periodic-invariant-hermitian-form>
  so that every transformation in $G$ is unitary. Choose $g in G$, and let $H'$
  be the subgroup of $G$ generated by $g$ and $H$. Then $H'$ consists of unitary
  transformations for some form $f'$ on $M$. But then every transformation in
  $H$ is unitary for $f'$, and by the irreducibility of $H$, we conclude that
  $f'$ is a constant multiple of $f$. Therefore
  @eq:periodic-invariant-hermitian-form holds since $g in H'$, and the theorem
  is established.
]

We shall now turn our attention to the question of the existence of abelian
normal subgroups of a group $G subset GL(n, K)$. In this direction we have

#theorem(title: [Jordan [@bib:Jordan1878]])[
  There exists a positive integer-valued function $f$ defined on the positive
  integers such that every finite subgroup $G$ of $GL(n, K)$ contains an abelian
  normal subgroup of index $<= f(n)$.
]<th:jordan-finite-linear-abelian-index>

Jordan's proof was simplified by Blichfeldt (see Miller, Blichfeldt, and Dickson
[@bib:Miller1938]), Bieberbach [@bib:Bieberbach1911], and Frobenius
[@bib:Frobenius1911], the last of whom also sharpened the bound $f(n)$. We shall
give here the following generalization:

#theorem(title: [Schur [@bib:Schur1911b]])[
  Let $G$ be a periodic subgroup of $GL(n, K)$. Then $G$ contains an abelian
  normal subgroup of index at most equal to
  $ (sqrt(8 n)+1)^(2 n^2)-(sqrt(8 n)-1)^(2 n^2). $
]<th:schur-periodic-linear-abelian-index>

By Theorem~@th:periodic-linear-unitarization we may assume that $G$ is a
periodic group of unitary transformations. In order to prove
Theorem~@th:schur-periodic-linear-abelian-index it will be necessary to develop
some properties of unitary matrices which are more special and perhaps less well
known than those considered earlier. The following chain of reasoning is due
primarily to Frobenius [@bib:Frobenius1911], and was applied by Schur
[@bib:Schur1911b] to prove the above theorem.

For a square matrix $bold(A)$ over the complex field, we define a “norm”
$norm(bold(A))$ as follows:
$
  norm(bold(A))=tr(bold(A) dot attach(overline(bold(A)), tl: t))
  =sum_(i,j) abs(a_(i j))^2,
$
where $bold(A)=(a_(i j))$. We have at once
$
  norm(bold(U) bold(A))=norm(bold(A) bold(U))=norm(bold(A))
  quad "for" bold(U) "unitary."
$

#lemma[
  Let $bold(A),bold(B)$ be unitary $n times n$ matrices, and set
  $bold(C)=bold(A) bold(B) bold(A)^(-1) bold(B)^(-1)$. If
  $bold(A) bold(C)=bold(C) bold(A)$ and $norm(I-bold(B))<4$, then
  $bold(A) bold(B)=bold(B) bold(A)$.
  #idx(
    "Commuting unitary matrices",
    target: [@lem:small-unitary-central-commutator],
  )
]<lem:small-unitary-central-commutator>
#proof[
  #source(271)From $bold(A) bold(C)=bold(C) bold(A)$, we deduce at once that
  $bold(A)$ commutes with $bold(B) bold(A) bold(B)^(-1)$. Since replacing each
  matrix $bold(X)$ by its unitary transform $bold(U)^(-1) bold(X) bold(U)$
  ($bold(U)$ unitary) does not affect either the hypotheses or the conclusion of
  the lemma, we may assume by @th:commuting-unitary-diagonalization that both
  $bold(A)$ and $bold(B) bold(A) bold(B)^(-1)$ are diagonal, say
  $ bold(A)=op("diag"){alpha_1 I,dots,alpha_r I}, quad {alpha_i} "distinct." $
  But $bold(A)$ and $bold(B) bold(A) bold(B)^(-1)$ have the same characteristic
  roots, and so there exists a permutation matrix $bold(P)$ (which is
  automatically unitary) such that
  $ bold(B) bold(A) bold(B)^(-1)=bold(P)^(-1) bold(A) bold(P). $
  Setting $bold(R)=bold(P) bold(B)$, we have $bold(A) bold(R)=bold(R) bold(A)$,
  and thus $bold(R)$ has the form
  $ bold(R)=op("diag"){bold(R)_1,dots,bold(R)_r}. $
  Assume now that $bold(B)$ does not commute with $bold(A)$; then neither does
  $bold(P)$, and so if we partition $bold(P)$ into blocks
  $
    bold(P)=mat(
      delim: "[", bold(P)_(1 1), dots, bold(P)_(1 r);
      dot, dots, dot; bold(P)_(r 1), dots, bold(P)_(r r)
    ),
  $
  then some block above the diagonal must be different from $bold(0)$, and
  therefore also some block below the diagonal is not zero. Hence there exist at
  least two non-zero entries of $bold(P)$ not in any diagonal block, say
  $p_(i j)=1$, $p_(k l)=1$. Now we have
  $ norm(I-bold(B))=norm(bold(P)(I-bold(B)))=norm(bold(P)-bold(R)), $
  and, setting $bold(R)=(r_(i j))$,
  $
    norm(bold(P)-bold(R)) & >= abs(p_(i j)-r_(i j))^2+abs(p_(k l)-r_(k l))^2 \
                          & +sum_(r_(i m) in bold(R)_alpha)
                            abs(p_(i m)-r_(i m))^2
                            +sum_(r_(k t) in bold(R)_beta)
                            abs(p_(k t)-r_(k t))^2.
  $
  Let $bold(R)_alpha,bold(R)_beta$ be the diagonal blocks containing the $i$th
  and $k$th rows, respectively. Then $r_(i j)=r_(k l)=0$, $p_(i m)=0$ for
  $r_(i m) in bold(R)_alpha$, $p_(k t)=0$ for $r_(k t) in bold(R)_beta$, so we
  have
  $ norm(bold(P)-bold(R)) >= 1+1+sum abs(r_(i m))^2+sum abs(r_(k t))^2, $
  and each of the latter sums equals $1$ by
  @eq:unitary-matrix-row-orthogonality. We have thus shown that if $bold(B)$
  does not commute with $bold(A)$, then $norm(I-bold(B)) >= 4$, and this implies
  the truth of the lemma.
]

#lemma[
  Let $bold(A)$ and $bold(B)$ be unitary, and let
  $bold(C)=bold(A) bold(B) bold(A)^(-1) bold(B)^(-1)$. Then
  #source(272)
  $ norm(I-bold(C)) <= 2 norm(I-bold(A)) norm(I-bold(B)). $
]<lem:unitary-commutator-norm>
#proof[
  Without loss of generality, we may assume that $bold(A)$ is a diagonal matrix;
  set $bold(A)=(a_(i j))$, $bold(B)=(b_(i j))$. Then
  $
    norm(I-bold(C)) & =norm(I-bold(A) bold(B) bold(A)^(-1) bold(B)^(-1))
                      =norm(bold(B) bold(A)-bold(A) bold(B)) \
                    & =norm((bold(B)-I) bold(A)+bold(A)(I-bold(B))) \
                    & =sum_(i,j) abs(
                        (b_(i j)-delta_(i j)) a_(j j)
                        +a_(i i)(delta_(i j)-b_(i j))
                      )^2 \
                    & =sum_(i,j) abs(a_(i i)-a_(j j))^2
                      abs(delta_(i j)-b_(i j))^2.
  $
  But
  $
    abs(a_(i i)-a_(j j))^2 &=abs((1-a_(i i))-(1-a_(j j)))^2
    <= {abs(1-a_(i i))+abs(1-a_(j j))}^2 \
    &<=2 {abs(1-a_(i i))^2+abs(1-a_(j j))^2} <=2 norm(I-bold(A))
  $
  for $i != j$; the final bound is trivial when $i=j$. Thus
  $
    norm(I-bold(C)) <=2 norm(I-bold(A)) sum_(i,j) abs(delta_(i j)-b_(i j))^2
    =2 norm(I-bold(A)) norm(I-bold(B)).
  $
]

#lemma[
  Let $bold(A)$ and $bold(B)$ be unitary matrices belonging to some periodic
  group, and assume
  $ norm(I-bold(A))<1 slash 2 quad "and" quad norm(I-bold(B))<4. $
  Then $bold(A) bold(B)=bold(B) bold(A)$.
]<lem:small-periodic-unitary-commute>
#proof[
  The group $G$ generated by $bold(A)$ and $bold(B)$ is a finitely generated
  periodic group of linear transformations and hence is finite by
  Theorem~@th:schur-periodic-linear-finite. Consequently the numbers
  $ norm(I-bold(G)), quad bold(G) in G,bold(G) != I, $
  are bounded away from zero. Now set
  $
    bold(B)_0=bold(B), quad
    bold(B)_1=bold(A) bold(B)_0 bold(A)^(-1) bold(B)_0^(-1),
    dots, quad bold(B)_i=bold(A) bold(B)_(i-1)
    bold(A)^(-1) bold(B)_(i-1)^(-1),dots.
  $
  Then setting $a=norm(I-bold(A))$, we have by @lem:unitary-commutator-norm,
  $
    norm(I-bold(B)_i) <=2 norm(I-bold(A)) norm(I-bold(B)_(i-1))
    =2 a norm(I-bold(B)_(i-1)),
  $
  and so by induction on $i$ we conclude that
  $ norm(I-bold(B)_i) <= (2 a)^i norm(I-bold(B)) quad "for" i >= 0. $
  Letting $i -> infinity$, we see that $norm(I-bold(B)_i) -> 0$, and thus
  $bold(B)_i=I$ for large enough $i$. Hence for some $n$, $bold(A)$ and
  $bold(B)_n$ commute. But surely $norm(I-bold(B)_(n-1))<4$, so by
  @lem:small-unitary-central-commutator also $bold(A)$ and $bold(B)_(n-1)$
  commute. Repeated use of @lem:small-unitary-central-commutator shows
  eventually that also $bold(A)$ and $bold(B)$ commute.
]

#proof(head: none)[
  #source(273)We may now prove Schur's theorem
  @th:schur-periodic-linear-abelian-index. Let $G$ be a periodic subgroup of
  $GL(n, K)$; we have seen that $G$ may be assumed to consist of unitary
  matrices. Let $H$ be the subgroup of $G$ generated by
  $ {bold(A) in G:norm(I-bold(A))<1 slash 2}. $
  Lemma~@lem:small-periodic-unitary-commute shows that $H$ is an abelian
  subgroup of $G$, and clearly $H △ G$. We must obtain an upper bound for the
  index $[G:H]$.
  #idx("Jordan theorem on linear groups", "proof of")

  Let ${bold(R)_i}$ be a possibly infinite collection of coset representatives
  of the cosets of $H$ in $G$. Since two matrices $bold(R)$ and $bold(S)$ in $G$
  belong to the same coset modulo $H$ if $norm(bold(R)-bold(S))<1 slash 2$, we
  have
  $ norm(bold(R)_i-bold(R)_j) >= 1 slash 2 quad "for" i != j. $
  We shall view each $n times n$ complex matrix $bold(A)$ as a point in a
  $2 n^2$-dimensional real space. Then $norm(bold(A))^(1 slash 2)$ gives the
  usual Cartesian distance $d(bold(A))$ from the origin $bold(0)$ to the point
  $bold(A)$. Each $bold(R)_i$ is unitary, so
  $ d(bold(R)_i)=norm(bold(R)_i)^(1 slash 2)=sqrt(n), $
  that is, each $bold(R)_i$ lies on the surface of a sphere of radius $sqrt(n)$
  with center at $bold(0)$. Further we know that
  $ d(bold(R)_i-bold(R)_j) >=1 slash sqrt(2), quad i != j, $
  so the little spheres of radius $1 slash sqrt(8)$ drawn about each $bold(R)_i$
  are non-overlapping (though possibly tangent). Each such sphere lies in the
  shell defined by
  $ sqrt(n)-1 slash sqrt(8) <= d(bold(X)) <= sqrt(n)+1 slash sqrt(8). $
  Letting $c dot r^(2 n^2)$ be the volume of a sphere of radius $r$ in this
  $2 n^2$-dimensional real space, we therefore have
  $
    [G:H] dot c(1 slash sqrt(8))^(2 n^2)
    <=c {sqrt(n)+1 slash sqrt(8)}^(2 n^2)-c {sqrt(n)-1 slash sqrt(8)}^(2 n^2).
  $
  This yields
  $ [G:H] <= (sqrt(8 n)+1)^(2 n^2)-(sqrt(8 n)-1)^(2 n^2), $
  and proves the theorem.
]

A slightly different approach to Jordan's theorem
@th:jordan-finite-linear-abelian-index may be found in Speiser
[@bib:Speiser1937], in which the upper bound $f(n)$ is given by
$ f(n)=n! 12^(n (pi(n+1)+1)), $
where $pi(n+1)$ is the number of primes $<= n+1$.

#source(274)Another interesting result on the existence of abelian subgroups of
matrix groups was proved by Blichfeldt [@bib:Blichfeldt1903] and improved by
Brauer [@bib:Brauer1942], Ito [@bib:Ito1953], Tuan [@bib:Tuan1944] and Feit and
Thompson [@bib:Feit1961]. Blichfeldt's original result asserts that, if $G$ is a
finite subgroup of $GL(n, K)$, then the set of elements in $G$ whose orders are
divisible by no prime $p <= (n-1)(2 n+1)$ forms an abelian normal subgroup of
$G$.

#heading(level: 3, numbering: none, outlined: false)[Exercise]

#exercise[
  (Burnside). For $K$ the complex field, prove that a subgroup of $GL(n, K)$
  which has only a finite number of conjugate classes is a finite group.
  #hint[@exc:finite-conjugacy-linear-finite][
    Imitate the proof of Theorem~@th:burnside-bounded-period-linear-finite.
  ]<hint:finite-conjugacy-linear-finite>
]<exc:finite-conjugacy-linear-finite>
