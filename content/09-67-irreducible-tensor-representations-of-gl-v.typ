#import "main-defs.typ": *
#import "statements.typ": *

== Irreducible Tensor Representations of $G L(V)$
<sec:irreducible-tensor-representations-of-gl-v>
#idx(
  "Irreducible tensor representations of $G L(V)$",
  target: [@sec:irreducible-tensor-representations-of-gl-v],
)

#source(461)
In this section we shall formulate and solve a problem in which representations
of a certain infinite group are determined explicitly in terms of known
representations of a finite group (in this case the symmetric group), the
connecting link in this case being the results of
§@sec:centralizers-of-modules-over-symmetric-algebras.

Let $V$ be a vector space over a field $K$ of characteristic zero, and let
${e_1,dots,e_n}$ be a basis of $V$ over $K$. Let $G = G L(V)$ be the group of
all invertible linear transformations on $V$. For a fixed $m$, let $V^((m))$ be
the $m$-fold tensor product of $V$ with itself over $K$; then $V^((m))$ consists
of all tensors
$ u = sum_i v_1^i ⊗ dots ⊗ v_m^i $
where the $v_j^i in V$. The space $V^((m))$ has a basis consisting of the $n^m$
tensors $e_(i_1) ⊗ dots ⊗ e_(i_m)$, $1 <= i_j <= n$.

The group $G$ acts on $V^((m))$ in a natural way. If $F in G$, we let $F^((m))$
denote the linear transformation
$
  u arrow.r F^((m))u = underbracket((F ⊗ dots ⊗ F), m)u
  = sum_i F v_1^i ⊗ dots ⊗ F v_m^i.
$
<eq:general-linear-tensor-power-action>
Then the mapping $F arrow.r F^((m))$ defines a representation of $G$ in the
#idx("Tensor space $V$")tensor space $V^((m))$.
_We shall determine the #idx("Irreducible submodules of the tensor space $V$")
irreducible $G$-submodules of the tensor space $V^((m))$._

We attack the problem indirectly. We first consider the symmetric group $S_m$ on
$m$ symbols, and let $A = K S_m$ be the group algebra of $S_m$. For each
$s in S_m$ we wish to define the action of $s$ on the tensor space $V^((m))$.
Consider a tensor
$ v_1 ⊗ dots ⊗ v_m in V^((m)). $
Then we define
$ s(v_1 ⊗ dots ⊗ v_m) = v_(s^(-1)(1)) ⊗ dots ⊗ v_(s^(-1)(m)); $
<eq:symmetric-group-tensor-permutation-action>
in other words, the result of applying $s$ to the tensor $v_1 ⊗ dots ⊗ v_m$ is
to move the $i$th factor $v_i$ into the $s(i)$th place since the $s(i)$th factor
on the right side is $v_(s^(-1)(s(i)))$. It is important to note that the action
of $s$ on a particular tensor does not change the vectors of $V$ which appear as
“factors” in the tensor, but only the positions of the factors. Now let
$t in S_m$ also. We have
$
  (s t)(v_1 ⊗ dots ⊗ v_m)
  = v_((s t)^(-1)(1)) ⊗ dots ⊗ v_((s t)^(-1)(m)),
$
#source(462)
whereas from the definition we have
$
  s(t(v_1 ⊗ dots ⊗ v_m))
  &= s(v_(t^(-1)(1)) ⊗ dots ⊗ v_(t^(-1)(m))) \
  &= v_(t^(-1)(s^(-1)(1))) ⊗ dots ⊗ v_(t^(-1)(s^(-1)(m))).
$
It follows that @eq:symmetric-group-tensor-permutation-action defines a
representation of $S_m$ on the tensor space $V^((m))$, and therefore $V^((m))$
becomes a left $K S_m$-module. An element $a in K S_m$,
$a = sum_(s in S_m) alpha_s s$, viewed as a linear transformation on the tensor
space $V^((m))$, is called a #idx("Symmetry operator")_symmetry operator_ on
$V^((m))$.

Our first observation is that the transformations $F^((m))$ all commute with the
symmetry operators. For this it is sufficient to show that for $s in S_m$,
$v_i in V$, we have
$
  F^((m))(s(v_1 ⊗ dots ⊗ v_m))
  = s(F^((m))(v_1 ⊗ dots ⊗ v_m)),
$
and this is obvious from @eq:general-linear-tensor-power-action and
@eq:symmetric-group-tensor-permutation-action.

Because $K$ has characteristic zero, $K S_m$ is a semi-simple symmetric algebra,
and $V^((m))$ is a regular module with respect to the function $tau$ defined in
§@sec:centralizers-of-modules-over-symmetric-algebras. Moreover, the nucleus of
the module $V^((m))$ is also semi-simple, so that Theorem
@th:semisimple-nucleus-centralizer-modules can be applied to determine the
irreducible $C$-submodules of $V^((m))$, where
$ C = Hom_(K S_m) (V^((m)),V^((m))). $
These modules all have the form
$ e V^((m)) $
where $e$ is a primitive idempotent in $K S_m$, and for any primitive idempotent
$e$ in $K S_m$, either $e V^((m)) = 0$ or $e V^((m))$ is an irreducible
$C$-submodule of $V^((m))$. The primitive idempotents in $K S_m$ have all been
determined in §@sec:irreducible-representations-of-the-symmetric-group. We have
already shown that the transformations $F^((m))$, $F in G L(V)$, belong to $C$.
We shall prove the following basic lemma:

#lemma[
  Let $C = Hom_(K S_m) (V^((m)),V^((m)))$. Then $C$ is the enveloping algebra of
  the set of transformations $F^((m))$, $F in G$. Therefore the $C$-submodules
  of $V^((m))$ are identical with the $G$-submodules of $V^((m))$.
]<lem:tensor-power-general-linear-enveloping-centralizer>

#proof[
  It is sufficient to prove that any linear function on $C$ which vanishes on
  all the $F^((m))$, $F in G$, vanishes on all of $C$. Let $gamma in C$; then
  $gamma$ is described by its coefficients
  $gamma(j_1, dots, j_m, i_1, dots, i_m)$ with respect to a basis, where
  $
    gamma(e_(i_1) ⊗ dots ⊗ e_(i_m))
    = sum_((j_1,dots,j_m)) gamma(j_1, dots, j_m, i_1, dots, i_m)
    e_(j_1) ⊗ dots ⊗ e_(j_m).
  $
  The statement $gamma in C$ is equivalent to the conditions
  #source(463)
  $
    gamma(j_1, dots, j_m; i_(s^(-1)(1)), dots, i_(s^(-1)(m)))
    = gamma(j_(s(1)), dots, j_(s(m)), i_1, dots, i_m),
  $
  <eq:tensor-centralizer-coefficient-symmetry>
  for $1 <= i_k,j_k <= n$, $s in S_m$. A linear function on $C$ assigns to each
  $gamma in C$ an element of $K$ given by
  $
    sum_((j_1,dots,j_m;i_1,dots,i_m))
    alpha(j_1, dots, j_m; i_1, dots, i_m)
    gamma(j_1, dots, j_m; i_1, dots, i_m),
  $
  <eq:tensor-centralizer-linear-functional>
  where the $alpha$'s are fixed elements of $K$ subject to the symmetry
  conditions @eq:tensor-centralizer-coefficient-symmetry. We are given that the
  linear function vanishes for all $F^((m))$. The coordinate functions of
  $F^((m))$ are given by
  $
    F^((m))(e_(i_1) ⊗ dots ⊗ e_(i_m))
    = sum xi_(j_1 i_1) dots xi_(j_m i_m)
    e_(j_1) ⊗ dots ⊗ e_(j_m),
  $
  where
  $ F e_i = sum xi_(j i)e_j $
  on $V$. Therefore we have
  $
    sum alpha(j_1, dots, j_m; i_1, dots, i_m)
    xi_(j_1 i_1) dots xi_(j_m i_m) = 0.
  $
  <eq:tensor-centralizer-functional-polynomial-vanishing>
  Let us rename the ${xi_(i j)}$ calling them $lambda_1,dots,lambda_(n^2)$. Then
  @eq:tensor-centralizer-functional-polynomial-vanishing can be rewritten as a
  polynomial
  $
    P(lambda_1,dots,lambda_(n^2))
    = sum beta(k_1, dots, k_(n^2))lambda_1^(k_1) dots
    lambda_(n^2)^(k_(n^2)) = 0
  $
  <eq:tensor-centralizer-homogeneous-polynomial>
  where $k_1 + dots + k_(n^2) = m$, and, by
  @eq:tensor-centralizer-functional-polynomial-vanishing,
  $beta(k_1, dots, k_(n^2))$ is $m!/(k_1 ! dots k_(n^2) !)$ times any one of the
  coefficients $alpha(j_1, dots, j_m; i_1, dots, i_m)$ of
  $xi_(j_1 i_1) dots xi_(j_m i_m)$ in which $k_1$ of the $xi_(j i)$ are equal to
  $lambda_1$, $k_2$ of them are equal to $lambda_2$, etc. The relation
  @eq:tensor-centralizer-homogeneous-polynomial holds for all $lambda$'s in $K$
  for which a second polynomial relation
  $ Q(lambda_1,dots,lambda_(n^2)) != 0, $
  namely, the relation which expresses the fact that the determinant of $F$ is
  different from zero. It follows that in the polynomial ring
  $K[X_1,dots,X_(n^2)]$ we have
  $ P(X_1,dots,X_(n^2))Q(X_1,dots,X_(n^2)) = 0. $
  Since $Q(X_1,dots,X_(n^2)) != 0$, we have
  $ P(X_1,dots,X_(n^2)) = 0. $
  Therefore all the coefficients $beta(k_1, dots, k_(n^2)) = 0$, and we have
  shown that all the original coefficients
  $alpha(j_1, dots, j_m; i_1, dots, i_m) = 0$. This completes the proof of Lemma
  @lem:tensor-power-general-linear-enveloping-centralizer.
]

On the strength of Lemma @lem:tensor-power-general-linear-enveloping-centralizer
and Theorem @th:semisimple-nucleus-centralizer-modules, we can state the
following result:

#source(464)
#theorem[
  Let $G = G L(V)$ be the general linear group on a vector space $V$ over a
  field of characteristic zero, and let $V^((m))$ be the space of $m$-fold
  tensors over $V$. Then $V^((m))$ is a completely reducible $G$-module, and the
  irreducible $G$-submodules are obtained as follows. Let $e$ be a primitive
  idempotent in the group algebra $K S_m$; then $e V^((m))$ is either zero or an
  irreducible $G$-submodule of $V^((m))$. All irreducible $G$-submodules of
  $V^((m))$ are obtained in this way. Moreover, two irreducible $G$-modules
  $e V^((m))$ and $e' V^((m))$ are $G$-isomorphic if and only if $e K S_m$ and
  $e' K S_m$ are isomorphic right $K S_m$-modules.
]<th:general-linear-irreducible-tensor-modules>

#heading(level: 3, numbering: none, outlined: false)[Exercises]

Let $G$, $V^((m))$, etc., satisfy the hypotheses of Theorem
@th:general-linear-irreducible-tensor-modules.

#exercise[
  Let
  $ e = 1/(m!) lr(sum_(s in S_m) s). $
  Then $e$ is a primitive idempotent in $K S_m$, and, for all $m$, $e V^((m))$
  is an irreducible $G$-module called the
  #idx("Symmetric tensors", target: [@exc:symmetric-tensors-polynomials])
  _space of symmetric tensors_. Prove that a tensor $u in V^((m))$ is a
  symmetric tensor if and only if $s u = u$ for all $s in S_m$. Prove that the
  space of symmetric tensors is $G$-isomorphic to the space of homogeneous
  polynomials in $n = (V:K)$ variables of degree $m$, viewed as a $G$-module in
  the obvious way.
]<exc:symmetric-tensors-polynomials>

#exercise[
  Let $epsilon_s$ be $plus.minus 1$ according as $s$ is even or odd, and let
  $ f = 1/(m!) sum_(s in S_m) epsilon_s s. $
  Then $f V^((m))$ is an irreducible $G$-submodule of $V^((m))$ for
  $1 <= m <= (V:K)$, called the
  #idx("Skew symmetric tensors", target: [@exc:skew-symmetric-tensor-dimension])
  _space of skew symmetric tensors_. Prove that for $1 <= m <= (V:K)$,
  $ (f V^((m)):K) = binom(n, m), $
  and that, for $m > n$, $f V^((m)) = 0$.
]<exc:skew-symmetric-tensor-dimension>

#exercise[
  Prove that, if $m <= (V:K)$, $V^((m))$ is a faithful $K S_m$-module.
]<exc:tensor-power-symmetric-group-faithfulness>
