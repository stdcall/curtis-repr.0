#import "main-defs.typ": *
#import "statements.typ": *

== Introduction <sec:introduction-modular-representations>

Let us begin by showing how to associate with each representation
$bold(T): G arrow.r K_n$ a collection of $overline(K)$-representations of $G$.
Since $R_P$ is a principal ideal domain with quotient field $K$, we may apply
Theorem @th:principal-ideal-domain-integral-lattice to deduce that $bold(T)$ is
$K$-equivalent to an $R_P$-representation $bold(U)$ which maps each $x in G$
onto an $n times n$ matrix $bold(U)(x)$ with entries in $R_P$. Define
$overline(bold(U)): G arrow.r overline(K)_n$ by means of
$ overline(bold(U))(x) = overline(bold(U)(x)), quad x in G. $
It is easily seen that $overline(bold(U))$ is a $overline(K)$-representation of
$G$; we say that $overline(bold(U))$ is a _modular representation associated
with $bold(T)$_ (or with $bold(U)$). In general the $K$-representation $bold(T)$
does not determine $bold(U)$ up to $R_P$-equivalence, and hence the
$overline(K)$-representations $overline(bold(U))$ associated with $bold(T)$ are
not necessarily $overline(K)$-equivalent. For example, let $G = [x]$ be cyclic
of order $2$, and let
$
  bold(T)_1 lr((x)) = mat(1, 0; 0, -1),
  quad bold(T)_2 lr((x)) = mat(1, 1; 0, -1),
$
#source(599)
thereby defining a pair of $Q$-representations $bold(T)_1$ and $bold(T)_2$ of
$G$. We find readily that $bold(T)_1 scripts(tilde.op)_Q bold(T)_2$ but that
$overline(bold(T))_1$ and $overline(bold(T))_2$ are _not_
$overline(Q)$-equivalent where $overline(Q) = Z \/ 2 Z$. (Note however that
$overline(bold(T))_1$ and $overline(bold(T))_2$ have the same composition
factors!)

Let us restate the above in terms of modules. By Theorem
@th:principal-ideal-domain-integral-lattice, each $K G$-module $M_0$ contains an
$R_P G$-submodule $M$ having an $R_P$-basis of $(M_0:K)$ elements, and such that
$M_0 = K M$. We then form the left $overline(K)G$-module
$overline(M) = M \/ P M$, and obviously $(overline(M):overline(K)) = (M_0:K)$.
The module $M$ is not uniquely determined by $M_0$, not even up to $R_P G$
isomorphism, and so the module $overline(M)$ need not be determined up to
$overline(K)G$-isomorphism by $M_0$.

In view of this fact, the following basic result is even more remarkable:

#theorem(title: [Brauer and Nesbitt [@bib:Brauer1937a]])[
  Two $overline(K)$-representations of $G$ associated with the same
  $K$-representation have the same composition factors.
]<th:modular-reduction-composition-factor-independence>
#idx(
  "Brauer-Nesbitt theorem",
  target: [@th:modular-reduction-composition-factor-independence],
)

#proof(head: emph[First Proof.])[
  Let $bold(T)$ and $bold(U)$ be a pair of $R_P$-representations of $G$ which
  are $K$-equivalent. We must show that $overline(bold(T))$, $overline(bold(U))$
  have the same composition factors. For each $x in G$, the matrices
  $bold(T)(x)$ and $bold(U)(x)$ have the same characteristic polynomial since
  $bold(T) scripts(tilde.op)_K bold(U)$. But the characteristic polynomial of
  $overline(bold(T))(x)$ is gotten from that of $bold(T)(x)$ by taking each
  coefficient mod $P R_P$, and so for each $x in G$, the matrices
  $overline(bold(T))(x)$ and $overline(bold(U))(x)$ have the same characteristic
  roots. Since $overline(K)$ is a finite field, it follows from Chapter
  @ch:splitting-fields-and-separable-algebras
  \[§@sec:separable-extensions-of-the-base-field, especially
  @cor:separable-extension-group-module-reducibility and
  @th:perfect-field-finite-splitting-extension\] that the hypotheses of Theorem
  @th:brauer-nesbitt-characteristic-roots are valid, and consequently that
  $overline(bold(T))$ and $overline(bold(U))$ have the same composition factors.
]

#proof(head: emph[Second Proof.])[
  Let $bold(T)$ and $bold(U)$ be as above. Since
  $bold(T) scripts(tilde.op)_K bold(U)$, there exists a non-singular $K$-matrix
  $bold(W)$ such that
  $ bold(T)(x)bold(W) = bold(W)bold(U)(x), quad x in G. $
  Replacing $bold(W)$ by $pi^a bold(W)$ for suitable $a$, we may assume that all
  entries of $bold(W)$ are in $R_P$, with at least one entry a unit in $R_P$. If
  $abs(overline(bold(W))) != 0$, then from
  $overline(bold(T))(x)overline(bold(W))
  = overline(bold(W))overline(bold(U))(x)$, $x in G$, we deduce that
  $overline(bold(T)) scripts(tilde.op)_(overline(K)) overline(bold(U))$, and we
  have completed the proof. If $abs(overline(bold(W))) = 0$, choose $bold(Y)$
  and $bold(Z)$ unimodular over $R_P$ such that
  $ bold(Y)bold(W)bold(Z) = mat(bold(A), 0; 0, pi bold(B)) $
  where $bold(A)$ is unimodular over $R_P$ and $bold(B)$ is non-singular with
  entries in $R_P$. Set
  #source(600)
  $
    bold(T)' = bold(Y)bold(T)bold(Y)^(-1),
    quad bold(U)' = bold(Z)^(-1)bold(U)bold(Z).
  $
  Then
  $
    bold(T)' scripts(tilde.op)_K bold(U)', quad
    bold(T)' dot bold(Y)bold(W)bold(Z)
    = bold(Y)bold(W)bold(Z) dot bold(U)',
  $
  and it suffices to show that $overline(bold(T))'$, $overline(bold(U))'$ have
  the same composition factors. Let us write
  $
    bold(T)' = mat(bold(A)_1, bold(B)_1; bold(C)_1, bold(D)_1),
    quad bold(U)' = mat(bold(A)_2, bold(B)_2; bold(C)_2, bold(D)_2).
  $
  \[Actually we mean $bold(A)_1 lr((x))$, $dots$, $x in G$.\] Then we have
  $
    mat(bold(A)_1, bold(B)_1; bold(C)_1, bold(D)_1)
    mat(bold(A), ; , pi bold(B))
    = mat(bold(A), ; , pi bold(B))
    mat(bold(A)_2, bold(B)_2; bold(C)_2, bold(D)_2)
  $
  and so $bold(C)_1 bold(A) = pi bold(B)bold(C)_2$,
  $pi bold(B)_1 bold(B) = bold(A)bold(B)_2$. Since $overline(bold(A))$ is
  non-singular, this gives $overline(bold(C))_1 = 0$, $overline(bold(B))_2 = 0$,
  and consequently
  $
    overline(bold(T))'
    = mat(
      overline(bold(A))_1, overline(bold(B))_1;
      overline(0), overline(bold(D))_1
    ),
    quad overline(bold(U))'
    = mat(
      overline(bold(A))_2, overline(0);
      overline(bold(C))_2, overline(bold(D))_2
    ).
  $
  The composition factors of $overline(bold(T))'$ are those of
  $overline(bold(A))_1$ together with those of $overline(bold(D))_1$, whereas
  the composition factors of $overline(bold(U))'$ are those of
  $overline(bold(A))_2$ together with those of $overline(bold(D))_2$. But we
  have $bold(A)_1 bold(A) = bold(A)bold(A)_2$,
  $bold(D)_1 bold(B) = bold(B)bold(D)_2$, with $bold(B)$ non-singular. The first
  of these equations shows that $overline(bold(A))_1$ and $overline(bold(A))_2$
  have the same composition factors (indeed, are $overline(K)$-equivalent),
  whereas the second equation permits us to conclude by an induction argument
  that $overline(bold(D))_1$ and $overline(bold(D))_2$ have the same composition
  factors. This completes the proof.
]

(Other proofs are given by Brauer [@bib:Brauer1956, I, p. 443] and Swan
[@bib:Swan1960b].)

#corollary[
  If $p ∤ g$, and if $bold(T)$, $bold(U)$ are $R_P$-representations of $G$ which
  are $K$-equivalent, then $overline(bold(T))$ and $overline(bold(U))$ are
  $overline(K)$-equivalent.
]<cor:nonmodular-reduction-equivalence>

#proof[
  The preceding theorem shows that $overline(bold(T))$ and $overline(bold(U))$
  have the same composition factors. The result now follows from the
  semi-simplicity of $overline(K)G$.
]

\[This corollary has also been established in
@th:unit-cohomology-ideal-equivalence.\]

We shall refer to $overline(K)$-representations as _modular representations_. As
can be seen from Exercise @exc:modular-representation-not-rational-reduction,
there exist modular representations which are not associated with any
$K$-representation of $G$. We have already noticed, in the example preceding
Theorem @th:absolutely-irreducible-character-determines-module, that
inequivalent modular representations may have the same character. On the other
hand, we have used Theorem @th:brauer-nesbitt-characteristic-roots which states
that the composition factors of a modular representation are determined
#source(601)
by the characteristic roots of the representing matrices. Our next aim is to
improve this last result. For $x in G$, let $x = x_1 x_2$ be its decomposition
into a $p$-regular component $x_1$ and a $p$-singular component $x_2$ \[see
Lemma @lem:p-regular-singular-decomposition\]. If $bold(T)$ is any
$overline(K)$-representation of $G$, then
$ bold(T)(x) = bold(T)(x_1)bold(T)(x_2). $
Since $x_1$ and $x_2$ commute, so do $bold(T)(x_1)$ and $bold(T)(x_2)$, and from
this it follows \[by Theorem @th:commuting-matrix-characteristic-roots\] that
the characteristic roots of $bold(T)(x)$ are the products of the characteristic
roots of $bold(T)(x_1)$ with those of $bold(T)(x_2)$ in some order. But $x_2$ is
$p$-singular, so each characteristic root of $bold(T)(x_2)$ equals $1$. Thus the
characteristic roots of $bold(T)(x)$ coincide with those of $bold(T)(x_1)$, and
we have proved

#theorem[
  Let $bold(S)$ and $bold(T)$ be $overline(K)$-representations of $G$. Then
  $bold(S)$ and $bold(T)$ have the same composition factors if and only if for
  each $p$-regular $x in G$, the matrices $bold(S)(x)$ and $bold(T)(x)$ have the
  same characteristic roots.
]<th:modular-composition-factors-p-regular-roots>

The above remarks also establish

#theorem[
  Let $sigma$ and $tau$ be characters of $overline(K)$-representations of $G$.
  Then $sigma = tau$ if and only if $sigma(x) = tau(x)$ for all $p$-regular
  $x in G$.
]<th:modular-character-p-regular-determination>

As a consequence of this we have

#corollary[
  Let $bold(S)$ and $bold(T)$ be absolutely irreducible
  $overline(K)$-representations of $G$, with characters $sigma$ and $tau$,
  respectively. Then $bold(S) scripts(tilde.op)_(overline(K)) bold(T)$ if and
  only if $sigma(x) = tau(x)$ for all $p$-regular $x$ in $G$.
]<cor:absolutely-irreducible-modular-character-determination>

#proof[
  Use Theorems @th:absolutely-irreducible-character-determines-module and
  @th:modular-character-p-regular-determination.
]

Another important result which follows from the above is:

#corollary[
  The number of non-isomorphic absolutely irreducible $overline(K)G$-modules is
  less than or equal to the number of $p$-regular classes in $G$.
]<cor:modular-irreducible-count-p-regular-bound>

#proof[
  Let $overline(phi)^((1)),dots,overline(phi)^((r))$ be the characters of the
  absolutely irreducible $overline(K)G$-modules. These characters are linearly
  independent over $overline(K)$ by Theorem
  @th:irreducible-characters-independent. On the other hand, if $x_1,dots,x_t$
  are representatives of the $t$ $p$-regular classes in $G$, then by Theorem
  @th:modular-character-p-regular-determination each $overline(phi)^((i))$ is
  determined by the $t$-tuple
  $
    (overline(phi)^((i)) lr((x_1)),dots,
      overline(phi)^((i)) lr((x_t))),
  $
  and thus these $r$ $t$-tuples are also linearly independent over
  $overline(K)$. This shows at once that $r <= t$ and proves the result.
]

#source(602)
_Remarks._
#enum(
  numbering: "(i)",
  [When $p ∤ g$, this reduces to a special case of
    @prop:irreducible-number-conjugacy-bound.],
  [In §@sec:cartan-invariants-and-decomposition-numbers, we shall show that
    $r = t$ whenever $overline(K)$ is a splitting field for $G$.],
)

Now let $M$ be an $R_P G$-module affording the character $mu$. Clearly
$mu(x) in R_P$ for all $x in G$, and so we may form its residue class
$overline(mu(x))$ in $overline(K)$. The map
$ overline(mu): x arrow.r overline(mu(x)), quad x in G, $
is well defined, and indeed $overline(mu)$ is the character afforded by the
$overline(K)G$-module $overline(M) = M \/ P M$. Thus with each character $mu$ of
a $K$-representation of $G$ is associated a _modular character_ $overline(mu)$,
and $overline(mu)$ depends only on $mu$ because of Theorem
@th:modular-reduction-composition-factor-independence.

We shall now reverse this process, in a sense, and show how to assign to each
modular representation of $G$ a new kind of character, which we shall call the
#idx("Brauer character")_Brauer character_#footnote(
  numbering: _ => "*",
)[
  This “Brauer character” has sometimes been referred to in the literature as a
  “modular character.” We feel that our present terminology is less misleading.
] and which maps each $p$-regular element of $G$ onto a sum of _complex_ roots
of $1$. Let $m =$ L.C.M. of the orders of the $p$-regular elements of $G$, and
set
$ tilde(K) = K(root(m, 1)), quad tilde(R) = "alg. int." {tilde(K)}. $
Let $tilde(P)$ be some fixed prime ideal of $tilde(R)$ such that
$tilde(P) supset P$; then $tilde(R) \/ tilde(P)$ is a field which is a finite
extension of $overline(K)$. We again use $overline(alpha)$ to denote the image
in $tilde(R) \/ tilde(P)$ of an element $alpha in tilde(R)$. Let
$delta in tilde(R)$ be a primitive $m$th root of $1$ over $K$. If $X$ denotes an
indeterminate, we have
$ X^m - 1 = product_(a=1)^m (X-delta^a). $
Taking residues mod $tilde(P)$, we obtain
$ X^m - overline(1) = product_(a=1)^m (X-overline(delta)^a), $
which shows that $overline(delta)$ is a primitive $m$th root of $1$ over
$overline(K)$. Thus we have $tilde(R) \/ tilde(P) = overline(K)(overline(delta))
= overline(K)(root(m, overline(1)))$; also
$(K(delta):K) >= (overline(K)(overline(delta)):overline(K))$, but equality need
not hold. In any case, the mapping $delta^a arrow.r overline(delta)^a$,
$1 <= a <= m$, is an isomorphism of the multiplicative group of $m$th roots of
$1$ over $K$ onto the corresponding group over $overline(K)$. _This isomorphism
may be realized in more than one way, however, since there are usually several
choices for the ideal $tilde(P)$._

Suppose now that $bold(T): G arrow.r overline(K)_n$ is a modular representation
with
#source(603)
character $tau$, and let $x in G$ be $p$-regular. The characteristic roots of
$bold(T)(x)$ are powers of $overline(delta)$, and so we may write, say,
$ tau(x) = overline(delta)^(a_1) + dots + overline(delta)^(a_n). $
Define
$ chi(x) = delta^(a_1) + dots + delta^(a_n) in tilde(R). $
We call $chi$ the #idx("Brauer character", "of $T$")_Brauer character_ of
$bold(T)$ and $tau$ the (modular) _character_ of $bold(T)$. Clearly
$ overline(chi(x)) = tau(x), quad x in G, x thin #[$p$-regular]. $
Equivalent modular representations have the same Brauer character. On the other
hand, if $bold(W)$ is an $R_P$-representation of $G$ with character $omega$, and
if $overline(bold(W))$ is the modular representation of $G$ associated with
$bold(W)$, the Brauer character of $overline(bold(W))$ coincides with $omega$ on
the $p$-regular elements of $G$.

The importance of the Brauer character stems from

#theorem[
  Let $bold(T)$ and $bold(U)$ be $overline(K)$-representations of $G$ with
  Brauer characters $tau$ and $eta$, respectively. Then $bold(T)$ and $bold(U)$
  have the same composition factors if and only if $tau = eta$.
]<th:brauer-character-composition-factor-determination>

#proof[
  The implication is trivial in one direction. For the other, suppose that
  $tau(x) = eta(x)$ for $p$-regular $x$ in $G$. If $x in G$ is $p$-regular, so
  also are $x^2$, $x^3$, etc., and thus
  $ tau(x^c) = eta(x^c), quad c = 0,1,2,dots. $
  <eq:brauer-character-power-sum-equality>
  But for each such $x$, let us write, say,
  $
    tau(x) = delta^(a_1) + dots + delta^(a_n),
    quad eta(x) = delta^(b_1) + dots + delta^(b_n).
  $
  By @eq:brauer-character-power-sum-equality, we have
  $
    (delta^(a_1))^c + dots + (delta^(a_n))^c
    = (delta^(b_1))^c + dots + (delta^(b_n))^c,
    quad c = 0,1,2,dots.
  $
  This implies (see van der Waerden [@bib:Waerden1949, I]) that the elementary
  symmetric functions of the sets ${delta^(a_1),dots,delta^(a_n)}$ and
  ${delta^(b_1),dots,delta^(b_n)}$ coincide, and hence the sets are identical.
  We have thus shown that for each $p$-regular $x$ in $G$, the matrices
  $bold(T)(x)$ and $bold(U)(x)$ have the same characteristic roots. The result
  now follows from Theorem @th:modular-composition-factors-p-regular-roots.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $p$ be prime, $p > 3$. Let $G$ be cyclic, generated by an element $x$ of
  order $p$. Set $overline(Q) = Z \/ p Z$, and let $bold(T)$ be the
  $overline(Q)$-representation of $G$ defined by
  #source(604)
  $ bold(T)(x) = mat(1, 1; 0, 1). $
  Show that $bold(T)$ is not associated with any $Q$-representation of $G$.
]<exc:modular-representation-not-rational-reduction>

#exercise[
  Let $x$ and $y$ be $p$-regular elements of $G$ belonging to the same conjugate
  class, and let $chi$ be a Brauer character of $G$. Prove that
  $chi(x) = chi(y)$.
]<exc:brauer-character-class-function>
