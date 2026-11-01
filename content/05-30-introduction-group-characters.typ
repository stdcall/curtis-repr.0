#import "main-defs.typ": *
#import "statements.typ": *

== Introduction <sec:introduction-group-characters>

The theory of group characters furnishes one of the most powerful methods for
studying groups and their representations. We shall now develop some of the
basic properties of characters, and shall apply them to the proof of several
important results. A thorough knowledge of
§§@sec:theorems-of-burnside-frobenius-and-schur and
@sec:extension-of-the-ground-field will be assumed throughout.

As usual, we let $K_n$ denote the full matrix algebra of all $n times n$
matrices over a field $K$, and let $I^((n))$ (or briefly $I$) denote the
identity matrix in $K_n$. Let $X$ be an indeterminate over $K$.

#definition[
  The _characteristic polynomial_ of a matrix $A in K_n$ is the determinant
  $abs(X I - A)$ viewed as a polynomial in $X$. The _characteristic roots_ of
  $A$ are the zeros of this characteristic polynomial, counted according to
  their multiplicities. The _trace_ of $A$ is the sum of the elements on the
  main diagonal of $A$. We have (see Exercises @exc:linear-transformation-trace,
  @exc:linear-transformation-characteristic-polynomial)
  $ abs(X I - A) = X^n - (tr A) X^(n-1) + dots + (-1)^n abs(A), $
  which shows that the trace of $A$ is the sum of the characteristic roots of
  $A$.
  #idx("Characteristic polynomial", "of a matrix")
  #idx("Matrix", "characteristic polynomial")#idx("Characteristic roots") #idx(
    "Matrix",
    "trace of",
  )#idx("Trace of a matrix")
]<def:characteristic-polynomial-roots-trace>

Now let $A in K_n$, and let $L$ be an extension field of $K$ over which the
characteristic polynomial of $A$ splits into linear factors. We may view $A$ as
an element of $L_n$ and let $A$ act on an $n$-dimensional vector space $V$ over
$L$. Then an element $alpha in L$ is a characteristic root of $A$ if and only if
$alpha I - A$ is singular, that is, if and only if there exists a non-zero
vector $v in V$ for which $A v = alpha v$.

If $A in K_n$ has the form
$
  A = mat(bold(B)_1, C; bold(0), bold(B)_2), quad
  bold(B)_i in K_(n_i), i = 1, 2,
$
where $bold(0)$ is a zero matrix of appropriate size, then we have
$ abs(X I - A) = abs(X I - bold(B)_1) abs(X I - bold(B)_2). $
#source(220)Thus the characteristic polynomial of $A$ is the product of that of
$bold(B)_1$ with that of $bold(B)_2$. Further, the characteristic roots of $A$
are those of $bold(B)_1$ together with those of $bold(B)_2$.

By Exercise~@exc:linear-transformation-characteristic-polynomial we may speak of
characteristic polynomials of linear transformations as well as of matrices. The
characteristic polynomial of a transformation $A in Hom_K lr((V,V))$, where $V$
is a finite-dimensional vector space over $K$, is defined as
$abs(X I - bold(A))$ where $bold(A)$ is the matrix of $A$ relative to any
$K$-basis of $V$. Let $W$ be a subspace of $V$ for which $A W subset W$, and set
$A_1 = A bar.v W$ (the restriction of $A$ to $W$), so that
$A_1 in Hom_K lr((W,W))$. Note that $A$ induces a linear transformation $A_2$ on
the factor space $V slash W$. The remarks of the preceding paragraph show that
$ "char. pol. of" A = ("char. pol. of" A_1)("char. pol. of" A_2). $
Using this, we may prove the well-known result:
#idx(
  "Characteristic polynomial",
  "of $A$",
  target: [@def:characteristic-polynomial-roots-trace],
)

#theorem[
  Let $A,B in K_n$ be such that $A B = B A$, and let $alpha_1, dots, alpha_n$ be
  the characteristic roots of $A$ and $beta_1, dots, beta_n$ those of $B$. Then
  renumbering the ${beta_i}$ if need be, the characteristic roots of $A B$ are
  $alpha_1 beta_1, dots, alpha_n beta_n$. If $F(X) in K[X]$, the characteristic
  roots of $F(A)$ are $F(alpha_1), dots, F(alpha_n)$. Further if $A$ is
  non-singular, then $A^(-1)$ has characteristic roots
  $alpha_1^(-1), dots, alpha_n^(-1)$.
]<th:commuting-matrix-characteristic-roots>

#proof[
  Replacing $K$ by $K(alpha_1, dots, alpha_n, beta_1, dots, beta_n)$, we may
  assume for the remainder of the proof that the characteristic polynomials of
  $A$ and $B$ split into linear factors in $K[X]$. Working with linear
  transformations instead of matrices, we let $A$ and $B$ be a pair of commuting
  elements of $Hom_K lr((V,V))$ where $V$ is an $n$-dimensional $K$-space. We
  use induction on $n$, remarking that the result is trivially true for $n=1$.
  Assume it true for matrices in $K_m$, $m<n$, where now $n>1$.

  Now define
  $ W = {v in V: A v = alpha_1 v}. $
  Since $alpha_1$ is a characteristic root of $A$, we conclude that $W != (0)$.
  Setting $A_1 = A bar.v W$, we have
  $ A_1 w = alpha_1 w, quad w in W. $
  Hence if $(W:K)=r$, then $A_1$ has $alpha_1$ as characteristic root with
  multiplicity $r$. Therefore $alpha_1$ is a characteristic root of $A$ with
  multiplicity at least $r$, say $alpha_1 = dots = alpha_r$. For each $w in W$,
  we have
  $ A B w = B A w = alpha_1 B w, $
  so $B W subset W$. Letting $B_1 = B bar.v W$, we see that
  $A_1 B_1 in Hom_K lr((W,W))$, #source(221)and the characteristic roots of
  $A_1 B_1$ are just $alpha_1$ times those of $B_1$. But the characteristic
  roots of $B_1$ are among those of $B$, say $beta_1, dots, beta_r$. Thus the
  characteristic roots of $A_1 B_1$ are $alpha_1 beta_1, dots, alpha_r beta_r$.
  If $W=V$, then the theorem is proved; therefore we may assume $W != V$.

  We next observe that $A$ induces a linear transformation $A_2$ on $V slash W$,
  and likewise $B$ induces $B_2$. Since $A B = B A$, we have also
  $A_2 B_2 = B_2 A_2$. By numbering the ${alpha_i}$ so that
  $alpha_(r+1), dots, alpha_n$ are the characteristic roots of $A_2$, the
  induction hypothesis shows that we may number the characteristic roots
  $beta_(r+1), dots, beta_n$ of $B_2$ so that
  $alpha_(r+1) beta_(r+1), dots, alpha_n beta_n$ are the characteristic roots of
  $A_2 B_2$. Since the characteristic roots of $A B$ are those of $A_1 B_1$
  together with those of $A_2 B_2$, this completes the proof of the first part
  of the theorem.

  Applying the foregoing argument to $B=F(A)$, we see that
  $ B dot w = F(alpha_1) dot w, quad w in W, $
  and so $B bar.v W$ has $F(alpha_1)$ as a characteristic root of multiplicity
  $r$. (Likewise when $B=A^(-1)$, the matrix of $B bar.v W$ has $alpha_1^(-1)$
  as characteristic root of multiplicity $r$.) Using the induction hypothesis to
  determine the characteristic roots of $B bar.v (V slash W)$, the result
  follows as above. This completes the proof of
  @th:commuting-matrix-characteristic-roots.
]

Now let $K G$ be the group algebra of a finite group $G$ over a field $K$. By a
_KG-module_ we shall mean here a left $K G$-module which has a finite $K$-basis.
If ${m_1, dots, m_n}$ is a $K$-basis of a $K G$-module $M$, then setting
$
  x m_i = sum_(j=1)^n t_(j i) lr((x)) m_j, quad
  t_(j i) lr((x)) in K, x in K G,
$
we have seen that $M$ affords the matrix representation $x -> bold(T)(x)$ of
$K G$ where $bold(T)(x) in K_n$ has $t_(i j) lr((x))$ as its $(i,j)$-entry. Set
$ mu(x) = tr(bold(T)(x)) = sum_(i=1)^n t_(i i) lr((x)), quad x in K G. $
By Exercise~@exc:linear-transformation-trace, for each $x in K G$ the value
$mu(x)$ depends only upon the module $M$ and not upon the $K$-basis used in
obtaining a matrix representation.

#definition[
  Let the $K G$-module $M$ afford a matrix representation $bold(T)$, and set
  $mu(x)=tr(bold(T)(x))$, $x in K G$. The map $mu:K G -> K$ given by
  $x -> mu(x)$ is called the _character_ of $M$ (or of $bold(T)$), and we say
  that $M$ (or $bold(T)$) _affords_ the character $mu$. Obviously #source(222)$
    mu(1) = (M:K),
  $
  where 1 is the unity element of $K G$. Furthermore we have
  $ mu(x+y)=mu(x)+mu(y), quad mu(a x)=a mu(x), quad x,y in K G, a in K. $
  <eq:character-linearity>
  #idx("Character", "afforded by a module")
]<def:module-character>

_Caution:_ $mu(x y) != mu(x)mu(y)$ in general, since the trace function is not
multiplicative.

By a _group character_ we mean the restriction of $mu$ to $G$. A character $mu$
is completely determined by its restriction to $G$, as is evident from
@eq:character-linearity. We shall use repeatedly
#idx("Group character", "definition of")

#claim[
  Each group character $mu$ is a _class function_ on $G$; that is, for $g in G$
  the value $mu(g)$ depends only upon the conjugate class to which $g$ belongs.
  #idx("Class function")
]<prop:group-character-class-function>

#proof[
  If $g,h in G$, we have
  $
    mu(g)=tr bold(T)(g)=tr lr((bold(T)(h)bold(T)(g)bold(T)(h)^(-1)))
    =tr bold(T)(h g h^(-1))=mu(h g h^(-1)).
  $
]

Isomorphic modules clearly afford the same character. In matrix terminology this
means that equivalent representations afford the same character. We shall see
later that the converse of this is valid if $char K=0$ but need not hold
otherwise.

As an illustration, let us calculate the character $mu$ afforded by the left
regular $K G$-module $K G$, using the $K$-basis consisting of the elements
$g_1(=1),g_2,dots,g_N$ of $G$. For each $g in G$, set
$ g dot g_i=sum_(j=1)^N t_(j i) lr((g))g_j, quad t_(j i) lr((g)) in K. $
Then by definition
$ mu(g)=sum_(i=1)^N t_(i i) lr((g)), quad g in G, $
so that in order to calculate $mu(g)$, it suffices to know for each $j$ the
coefficient of $g_j$ in the expression for $g g_j$. We evidently have $mu(1)=N$.
On the other hand if $g !=1$, then $g g_i$ is a group element distinct from
$g_i$, and so $t_(i i) lr((g))=0$. We have therefore shown that
$ mu(g)=cases([G:1] quad g=1\,, 0 quad g !=1.). $
Now let
$ M=M_k supset M_(k-1) supset dots supset M_1 supset M_0=(0) $
<eq:module-filtration-character>
#source(223)be a chain of $K G$-modules, and let $mu_i$ be the character
afforded by the factor module $M_i slash M_(i-1)$, $1 <= i <= k$. Then we claim
that $M$ affords the character $mu_1+dots+mu_k$. For, as in
@eq:composition-series-block-matrix, we may adapt a $K$-basis of $M$ to the
above chain of submodules. The matrix representation afforded by $M$ takes the
form
$
  x -> bold(T)(x)=mat(
    bold(T)_1 lr((x)), , , *;
    , bold(T)_2 lr((x)), , ;
    , , dots.down, ;
    bold(0), , , bold(T)_k lr((x));
  ), quad x in K G,
$
where $bold(T)_i$ is the representation afforded by $M_i slash M_(i-1)$,
$1 <= i <= k$. Therefore
$ tr bold(T)(x)=mu_1 lr((x))+dots+mu_k lr((x)), quad x in K G, $
which proves the result.

Of particular importance is the special case where
@eq:module-filtration-character is a composition series for $M$. From it we
deduce

#idx(
  "Composition factors of $M$",
  "sum of the characters of",
  target: [@th:composition-factor-character-sum],
)
#theorem[
  The character of a $K G$-module $M$ is the sum of the characters of the
  composition factors of $M$. The same reasoning shows that the character of a
  direct sum $M_1 ∔ dots ∔ M_k$ of $K G$-modules is the sum of the characters of
  the summands.
  #idx("Character", "of a direct sum")
]<th:composition-factor-character-sum>

Let $M,N$ be $K G$-modules with characters $mu,nu$ respectively. Since the
character of $M ∔ N$ is $mu+nu$, we see that the sum of two characters is again
a character. We shall show that also the product of two group characters is a
group character, by means of the following construction (see
§@sec:tensor-products): For each $x in G$, let $T(x):m -> x m$, $m in M$, and
let $U(x):n -> x n$, $n in N$. Then $T(x)$ and $U(x)$ are linear
transformations, and we may form the linear transformation $T(x)⊗U(x)$ of
$M⊗_K N$ into itself. Then $x -> T(x)⊗U(x)$ is a representation of $G$. If we
define
$
  x lr((sum m_i⊗n_i)) & =(T(x)⊗U(x))lr((sum m_i⊗n_i)) \
                      & =sum x m_i⊗x n_i, quad x in G,
$<eq:tensor-product-group-action>
and extend this definition by linearity to $K G$, then $M⊗_K N$ becomes a left
$K G$-module. By Exercise~@exc:tensor-trace, we know that
$
  tr(T(x)⊗U(x)) & =(tr T(x))(tr U(x)) \
                & =mu(x)nu(x), quad x in G.
$

#source(224)We have therefore established

#theorem[
  Let $M,N$ be $K G$-modules with characters $mu,nu$ respectively.
  Equation~@eq:tensor-product-group-action makes $M⊗_K N$ into a $K G$-module
  whose character $tau$ is given by
  $ tau(x)=mu(x)nu(x), quad x in G. $
  #idx("Characters", "product of", target: [@eq:tensor-product-group-action])
  #idx("Product of characters", target: [@eq:tensor-product-group-action])
  #idx("Product of modules", target: [@eq:tensor-product-group-action])
]<th:tensor-product-character>

Note that $tau(x)=mu(x)nu(x)$ does not hold for all elements $x in K G$. We
shall use repeatedly

#claim[
  Let $bold(T)$ be a matrix representation of $K G$ with character $tau$. Then
  for each $g in G$, $tau(g)$ is a sum of roots of unity over $K$.
]<prop:character-values-roots-of-unity>

#proof[
  Let $g in G$ have order $n$; then
  $ {bold(T)(g)}^n=bold(I). $
  From @th:commuting-matrix-characteristic-roots it follows that every
  characteristic root of $bold(T)(g)$ is an $n$th root of 1 over $K$. Since
  $tau(g)$ is the sum of the characteristic roots of $bold(T)(g)$, the result is
  established.
]

#corollary[
  Keeping the above notation, suppose further that $K$ is an algebraic number
  field, and let $t=$ degree of $bold(T)$. Then for each $g in G$ the value
  $tau(g)$ is an algebraic integer#footnote(numbering: _ => "†")[
    See §@sec:algebraic-integers.
  ], and we have
  $ abs(tau(g)) <= t $
  with equality if and only if $bold(T)(g)=alpha bold(I)$ for some $alpha in K$.
]<cor:character-bound-scalar-matrix>

#proof[
  Let $zeta_1,dots,zeta_t$ be the characteristic roots of $bold(T)(g)$. Each
  $zeta_i$ is an $n$th root of 1 over $Q$, where $n$ is the order of $g$, and so
  taking absolute values we have, since $abs(zeta_i)=1$,
  $
    abs(tau(g))=abs(zeta_1+dots+zeta_t)
    <=abs(zeta_1)+dots+abs(zeta_t)=t.
  $
  Furthermore, for non-zero complex numbers $xi,eta$, we have
  $abs(xi+eta)=abs(xi)+abs(eta)$ if and only if $xi=a eta$ for some real $a>0$.
  Hence $abs(tau(g))=t$ implies that
  $ zeta_1=dots=zeta_t. $
  For brevity, set $alpha=zeta_1$. Then $bold(T)(g)$ satisfies the two equations
  $ X^n=bold(I), quad (X-alpha bold(I))^t=bold(0), $
  and thus $bold(T)(g)$ is a zero of the G.C.D. of the polynomials
  $ X^n-1, quad (X-alpha)^t. $
  #source(225)This G.C.D. is precisely $X-alpha$, since $X^n-1$ has no repeated
  factors, and therefore $bold(T)(g)=alpha bold(I)$. This proves the corollary.
]

For the remainder of this section, let $Z_1,dots,Z_s$ denote a full set of
non-isomorphic irreducible $K G$-modules. (If $char K divides.not [G:1]$ and if
$K$ is a splitting field for $K G$, we know by
@th:irreducible-number-conjugate-classes that $s$ is the number of conjugate
classes in $G$, whereas if $char K divides [G:1]$ then $s$ is less than or equal
to the number of classes. For the time being we shall not assume
$char K divides.not [G:1]$, but shall consider the general case). If $M$ is any
$K G$-module, we write
$ M approx a_1 Z_1+dots+a_s Z_s, $
where the ${a_i}$ are non-negative integers, to indicate that of the composition
factors of $M$ exactly $a_1$ of them are isomorphic to $Z_1$, $a_2$ of them to
$Z_2$, and so on.

Let
$ zeta^((i))="character afforded by" Z_i, $
$ z_i=zeta^((i)) lr((1))=(Z_i:K), quad 1 <= i <= s. $
By @th:composition-factor-character-sum, the character $mu$ afforded by $M$ is
given by
$ mu=a_1 zeta^((1))+dots+a_s zeta^((s)). $
As a consequence of the Burnside-Frobenius-Schur theorem of
§@sec:theorems-of-burnside-frobenius-and-schur, we obtain the fundamental
result:

#theorem[
  The functions $zeta^((1)),dots,zeta^((s))$ are linearly independent over $K$
  under either of the following hypotheses:
  #case-list(
    numbering: "(i)",
    [#case[$K$ is a splitting field for $G$,]<case:characters-splitting-field>],
    [#case[$char K=0$.]<case:characters-characteristic-zero>],
  )
]<th:irreducible-characters-independent>

#proof[
  If @case:characters-splitting-field holds, then for every irreducible
  $K G$-module $M$ we have
  $ Hom_(K G) lr((M,M)) ≅ K. $<eq:splitting-irreducible-endomorphisms>
  Using this fact, we find that the proof of
  @th:frobenius-schur-coordinate-independence goes through even when $K$ is not
  algebraically closed, since only @eq:splitting-irreducible-endomorphisms is
  needed in the proof. But $zeta^((1)),dots,zeta^((s))$ are disjoint sums of
  coordinate functions and hence are linearly independent over $K$ by
  @th:frobenius-schur-coordinate-independence.

  Suppose on the other hand that $char K=0$, and choose an extension field $L$
  of $K$ which is a splitting field for $G$. [The existence of such an $L$
  follows from @prop:finite-splitting-extension]. Let $W_1,dots,W_r$ be a full
  set of non-isomorphic irreducible $L G$-modules, and let $omega^((j))$ be the
  character afforded by $W_j$, $1 <= j <= r$. We may set #source(226)$
    Z_i^L approx sum a_(i j) W_j, quad a_(i j) in Z,
  $
  and therefore (since $Z_i$ and $Z_i^L$ afford the same group character)
  $ zeta^((i))=sum a_(i j) omega^((j)), quad 1 <= i <= s, $
  where now $zeta^((i))$ is a character on $L G$. However, for $i != i'$, the
  modules $Z_i^L$ and $Z_(i')^L$ cannot have a composition factor in common,
  since if they did, then by @cor:scalar-extension-common-composition-factor
  also $Z_i$ and $Z_(i')$ would have a common composition factor, which is
  impossible. Thus no $omega^((j))$ can occur with positive coefficient in both
  $zeta^((i))$ and $zeta^((i'))$ when $i != i'$. By part
  @case:characters-splitting-field of this proof, the characters ${omega^((j))}$
  are linearly independent over $L$. Hence the ${zeta^((i))}$ are also linearly
  independent over $L$, and so also over $K$. This completes the proof.
]

#corollary[
  Let $M,N$ be $K G$-modules with characters $mu,nu$, respectively, and let
  $char K=0$. Then $M≅N$ if and only if $mu=nu$.
]<cor:character-determines-characteristic-zero-module>

#proof[
  We need only prove that $mu=nu$ implies $M≅N$. Let
  $
    M approx a_1 Z_1+dots+a_s Z_s, quad
    N approx b_1 Z_1+dots+b_s Z_s.
  $
  From $mu=nu$ we conclude that
  $ sum_(i=1)^s (a_i-b_i)zeta^((i))=0, $
  and so by the preceding theorem each $a_i-b_i=0$. Therefore $M$ and $N$ have
  the same composition factors. However, every $K G$-module is completely
  reducible since $char K=0$, and therefore $M≅N$.
]

We give an example to show that the hypothesis “$char K=0$” cannot be omitted.
Let $char K=p !=0$, let $G$ be any finite group, and define representations
$bold(T),bold(U)$ by means of
$ bold(T)(g)=bold(I)^((p)), quad bold(U)(g)=bold(I)^((2p)), quad g in G. $
Then the characters afforded by $bold(T)$ and $bold(U)$ vanish on $K G$, but
nevertheless $bold(T)$ and $bold(U)$ are not equivalent.

In the general case, we may however establish

#idx(
  "Absolutely irreducible $K G$-modules",
  target: [@th:absolutely-irreducible-character-determines-module],
)
#theorem[
  Let $M,N$ be absolutely irreducible $K G$-modules with characters $mu,nu$,
  respectively. Then $M≅N$ if and only if $mu=nu$.
]<th:absolutely-irreducible-character-determines-module>

#proof[
  It suffices to show that if $M≇N$, then $mu != nu$. Let us set
  $ A=K G slash rad K G. $
  #source(227)Then $A$ is a semi-simple algebra over $K$. Then [using
  @th:irreducible-modules-radical-quotient] $M$ and $N$ are irreducible
  $A$-modules, and may be taken as minimal left ideals in certain simple
  components of $A$, say $M$ is a left ideal in the component $A_1$, $N$ in
  $A_2$. Since $M≇N$, we conclude that $A_1$ and $A_2$ are distinct. The
  absolute irreducibility of $M$ and $N$ implies that
  $ A_1≅K_m, quad A_2≅K_n $
  where
  $ m=(M:K), quad n=(N:K). $
  If $M$ affords the matrix representation $bold(M)$ and $N$ affords $bold(N)$,
  the proof of Theorem~@th:frobenius-schur-coordinate-independence guarantees
  the existence of an element $overline(x) in A$ such that
  $
    bold(M)(overline(x))=mat(
      1, 0, dots, 0; 0, 0, dots, 0;
      dot, dot, dots, dot; 0, 0, dots, 0
    ), quad bold(N)(overline(x))=bold(0).
  $
  If $x in K G$ is chosen to lie in the residue class $overline(x)$ of $A$, we
  have
  $ mu(x)=1, quad nu(x)=0. $
  This shows that $mu != nu$, and completes the proof.
]

To obtain further information in the case where $char K !=0$, we consider the
characteristic roots instead of the traces of the representing matrices. We
prove

#idx(
  "Brauer-Nesbitt theorem",
  target: [@th:brauer-nesbitt-characteristic-roots],
)
#theorem(title: emph[Brauer-Nesbitt [@bib:Brauer1937a]])[
  Let $M,N$ be $K G$-modules affording matrix representations $bold(M),bold(N)$,
  respectively. Suppose there exists#footnote(
    numbering: _ => "*",
  )[
    In Chapter~@ch:splitting-fields-and-separable-algebras
    (§@sec:separable-extensions-of-the-base-field) we shall show that such a
    field $L$ exists if $K$ is any finite field, or more generally, any perfect
    field.
  ] an extension field $L$ of $K$ such that $L$ is a splitting field for $G$,
  and with the property that if $V$ is a completely reducible $K G$-module, then
  $V^L$ is a completely reducible $L G$-module. (We may take $L=K$ if $K$ is
  already a splitting field.) Then $M$ and $N$ have the same composition factors
  if and only if for each $g in G$, the matrices $bold(M)(g),bold(N)(g)$ have
  the same characteristic roots (counted according to their multiplicities).
]<th:brauer-nesbitt-characteristic-roots>

#proof[
  The result follows from
  Corollary~@cor:character-determines-characteristic-zero-module when
  $char K=0$, and so suppose hereafter that $char K=p !=0$. In one direction the
  #source(
    228,
  )proof is trivial, so now let us assume that, for each $g in G$, the matrices
  $bold(M)(g),bold(N)(g)$ have the same characteristic roots. Replacing $M$ by
  the direct sum of its composition factors does not change the set of
  characteristic roots of $bold(M)(g)$, so that for the remainder of the proof
  we may assume that $M$ and $N$ are direct sums of irreducible $K G$-modules.
  After pairing off as many summands as possible which occur in both $M$ and
  $N$, we are left with a pair of completely reducible $K G$-modules $M',N'$
  having no common composition factor, and such that for each $g in G$, the
  matrices $bold(M)' lr((g)),bold(N)' lr((g))$ have the same characteristic
  roots. We shall show that $M'=N'=(0)$, which will prove the theorem.

  If $M'$ and $N'$ are not $(0)$, set $T=(M')^L$, $U=(N')^L$. Then by
  @cor:scalar-extension-common-composition-factor, $T$ and $U$ have no common
  composition factor, and we know that for each $g in G$, the matrices
  $bold(T)(g),bold(U)(g)$ have the same characteristic roots. Let $W_1,dots,W_r$
  be a full set of non-isomorphic irreducible $L G$-modules; by
  @th:irreducible-characters-independent, their characters
  $omega^((1)),dots,omega^((r))$ are linearly independent over $L$. But if
  $ T approx sum a_i W_i, quad U approx sum b_i W_i, $
  then we have
  $ sum a_i omega^((i))=sum b_i omega^((i)), $
  whence for each $i$, $a_i-b_i=0$ in $L$; that is,
  $ a_i≡b_i quad (mod p). $
  However $T$ and $U$ have no common composition factor, and so for each $i$
  either $a_i=0$ or $b_i=0$. Therefore $p divides a_i$ and $p divides b_i$ for
  each $i$. Setting $a_i=p a'_i$, $b_i=p b'_i$ for each $i$, define
  $ T' approx sum a'_i W_i, quad U' approx sum b'_i W_i. $
  Then $T'$ and $U'$ have no common composition factor. Furthermore the
  characteristic roots of $bold(T)(g)$ are those of $bold(T)' lr((g))$, each
  counted $p$ times, and analogously for $bold(U)(g)$, which shows that for each
  $g in G$, the matrices $bold(T)' lr((g)),bold(U)' lr((g))$ have the same
  characteristic roots. But then as above $p divides a'_i$ and $p divides b'_i$
  for each $i$. This process can be continued indefinitely, and thus each $a_i$
  and each $b_i$ is divisible by arbitrarily high powers of $p$. Hence
  $a_i=b_i=0$ for all $i$, and so $M'=N'=(0)$. This completes the proof of the
  theorem.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Show by example that if $A,B in K_n$ fail to satisfy $A B=B A$, the #source(
    229,
  )characteristic roots of $A B$ need not be the products of those of $A$ and
  $B$.
]<exc:noncommuting-characteristic-roots>

#exercise[
  For the symmetric group on three symbols, compute the characters of its
  irreducible representations in the rational field. (See
  Exercise~@exc:symmetric-three-irreducible-matrices.)
]<exc:symmetric-three-rational-characters>

#exercise[
  Let the $K G$-module $M$ afford the character $mu$, where $K$ is the complex
  field. Show that for each $g in G$, $mu(g^(-1))=overline(mu(g))$, where the
  bar denotes the complex conjugate.
]<exc:character-inverse-complex-conjugate>

#exercise[
  Let $M,N$ be $K G$-modules with characters $mu,nu$, respectively, and assume
  that the composition factors of $M$ and $N$ are absolutely irreducible. Assume
  further that neither $M$ nor $N$ has a repeated composition factor. Prove that
  $mu=nu$ if and only if $M,N$ have the same composition factors.
]<exc:multiplicity-free-character-determination>

#exercise[
  Let $M$ be an irreducible $K G$-module, and let ${m_1,dots,m_n}$ be a
  $K$-basis of $M$. Show that the $K G$-module $M⊗_K M$ contains the
  $K G$-submodules
  $ N=sum_(1 <= i <= j <= n) K lr((m_i⊗m_j+m_j⊗m_i)) $
  and
  $ N'=sum_(1 <= i < j <= n) K lr((m_i⊗m_j-m_j⊗m_i)). $
  Hence if $n>1$ show that $M⊗_K M$ is reducible as $K G$-module.
]<exc:tensor-square-symmetric-alternating-submodules>

#exercise[
  Keeping the notation of Corollary~@cor:character-bound-scalar-matrix, show
  that $tau(g)=tau(1)$ if and only if $bold(T)(g)=bold(I)$.
]<exc:character-degree-identity-matrix>

#exercise[
  Let $T$ be a square matrix with complex entries such that $T^n=I$ for some
  positive integer $n$. For $m$ a positive integer, prove that $T^m=I$ if and
  only if every characteristic root of $T$ is an $m$th root of unity.
  #hint[@exc:finite-order-matrix-exponent][
    If every characteristic root of $T$ is an $m$th root of 1, every
    characteristic root of $T^m$ is 1. Since also $T^m$ has finite order, it
    follows that $T^m=I$.
  ]<hint:finite-order-matrix-exponent>
]<exc:finite-order-matrix-exponent>
