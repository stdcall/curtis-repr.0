#import "main-defs.typ": *
#import "statements.typ": *

== Defect Groups <sec:defect-groups>
#idx("Defect groups", target: [@sec:defect-groups])

In the preceding section, we established a connection between defects of blocks
of $overline(K)G$ and defects of $p$-regular classes of $G$. This connection
will be made even stronger here, and we shall show how to assign to each block
$B$ of defect $d$ a subgroup of $G$ of order $p^d$, called the _defect group_ of
the block $B$. This defect group of $B$ will be uniquely determined by $B$ up to
conjugacy. Most of the results are due to Brauer [@bib:Brauer1944;
@bib:Brauer1946; @bib:Brauer1956], but for several proofs we shall use the
simplifications given by Osima [@bib:Osima1955].

#idx("Defect group of a class", target: [@def:conjugate-class-defect-group])
#definition[
  Let $N lr((x_i))$ be the normalizer (in $G$) of an element $x_i in frak(C)_i$.
  If $H_i$ is any $p$-Sylow subgroup of $N lr((x_i))$, we call $H_i$ a _defect
  group_ of the class $frak(C)_i$. [By Theorem @th:sylow-conjugacy, we see that
  $H_i$ is uniquely defined up to conjugacy in $N lr((x_i))$.] We then have
  $[H_i:1] = p^(h_i)$, where $h_i$ is the defect of $frak(C)_i$ [see Definition
  @def:conjugate-class-defect.]
]<def:conjugate-class-defect-group>

Briefly recalling some earlier definitions, we had denoted by $C_i$ the sum of
the elements in the class $frak(C)_i$, by $g_i$ the number of elements in
$frak(C)_i$ and $n_i = g slash g_i = [N lr((x_i)):1]$, $x_i in frak(C)_i$. Also
we used $frak(C)_(i *)$ for the class of inverses of the elements in
$frak(C)_i$. Now write
$ C_i C_j = sum_(k=1)^s a_(i j k) C_k, quad 1 <= i,j <= s, $
<eq:class-sum-multiplication-constants>
where the ${a_(i j k)}$ are non-negative integers. One easily verifies that
$ a_(i j k) = a_(j i k), quad sum_(i=1)^s a_(i j k) = g_j, $
<eq:class-sum-constant-symmetry-sum>
and we leave the proof of these as exercises.

#lemma[
  For $1 <= i,j,k <= s$, we have
  $ a_(i j k) = n_k/n_j a_(i * k j). $
]<lem:class-sum-constant-centralizer-relation>

#proof[
  From @eq:class-sum-multiplication-constants we see that $g_k a_(i j k)$ is the
  number of solutions of
  #source(633)
  $ x_i x_j in frak(C)_k, quad x_i in frak(C)_i, x_j in frak(C)_j, $
  <eq:class-product-solution-count>
  whereas $g_j a_(i * k j)$ is the number of solutions of
  $ y_(i *) y_k in frak(C)_j, quad y_(i *) in frak(C)_(i *), y_k in frak(C)_k. $
  <eq:inverse-class-product-solution-count>
  But if $(x_i,x_j)$ is any solution of @eq:class-product-solution-count, then
  $(x_i^(-1),x_i x_j)$ is a solution of
  @eq:inverse-class-product-solution-count. Therefore
  $ g_k a_(i j k) <= g_j a_(i * k j). $
  Since the argument may be reversed, equality must hold above. Substituting
  $g slash n_k$ for $g_k$, $g slash n_j$ for $g_j$, we obtain the desired
  result.
]

As an obvious consequence of Lemma @lem:class-sum-constant-centralizer-relation,
we have

#corollary[
  If $h_j < h_k$, then $p divides a_(i j k)$. Therefore
  $
    C_i C_j equiv sum_(1 <= k <= s \ h_k <= h_j) a_(i j k) C_k (mod P G).
  $
]<cor:class-product-defect-bound>

#definition[
  If $H$ and $H'$ are subgroups of $G$, the notation $H scripts(=)_c H'$ shall
  mean that $H$ and $H'$ are conjugate in $G$, whereas $H scripts(subset)_c H'$
  shall indicate that $H$ is contained in some conjugate of $H'$.
]<def:class-defect-subgroup-conjugate-containment>

We may now improve Corollary @cor:class-product-defect-bound as follows:

#lemma[
  For $1 <= i,j <= s$, we have
  $
    C_i C_j equiv sum_(1 <= k <= s \ H_k scripts(subset)_c H_j)
    a_(i j k) C_k (mod P G).
  $
]<lem:class-product-defect-group-containment>

#proof[
  Fix $i$ and $j$, and fix $x_k$ in $frak(C)_k$. Let $H_k$ be a $p$-Sylow
  subgroup of $N lr((x_k))$, and suppose that $H_k$ is not contained in any
  conjugate of $H_j$. Then we shall prove that $p divides a_(i j k)$, which will
  imply the desired result.

  We observe that $a_(i j k)$ is the number of solutions $(x,y)$ of
  $ x y = x_k, quad x in frak(C)_i, y in frak(C)_j. $
  <eq:fixed-class-product-solutions>
  With each solution $(x,y)$ we associate the set
  $ S lr((x,y)) = {(h^(-1) x h,h^(-1) y h): h in H_k}. $
  Two sets $S lr((x,y))$ and $S lr((x',y'))$ either coincide or are disjoint, as
  is easily verified.

  We shall now determine the number of distinct ordered pairs in $S lr((x,y))$.
  We have
  $ x = h^(-1) x h, quad y = h^(-1) y h, quad h in H_k, $
  if and only if
  #source(634)
  $ h in H_k ∩ N lr((x)) ∩ N lr((y)). $
  The number of distinct pairs in $S lr((x,y))$ is therefore
  $ [H_k:H_k ∩ N lr((x)) ∩ N lr((y))]. $
  Since $H_k$ is a $p$-group, each such index is a power of $p$ (possibly $p^0$)
  and therefore $a_(i j k)$ will be a multiple of $p$ unless for some
  $x in frak(C)_i$ and some $y in frak(C)_j$ we have
  $H_k subset N lr((x)) ∩ N lr((y))$. But then $H_k scripts(subset)_c H_j$ where
  $H_j$ is a $p$-Sylow subgroup of $N lr((y))$. Thus we have shown that if $H_k$
  is not contained in any conjugate of $H_j$, we have $p divides a_(i j k)$, and
  the lemma is proved.
]

One of the main results of this section is the connection between blocks of
$overline(K)G$ and blocks of $overline(K) dot N lr((H))$ for some subgroup $H$
of $G$. The basic tool in this discussion will be a certain homomorphism of the
center of $overline(K)G$ into the center of $overline(K) dot N lr((H))$, and we
now proceed to define this homomorphism.

Let $H$ be some $p$-subgroup of $G$ to be specified later, and let $N lr((H))$
be its normalizer, $C_G lr((H))$ its centralizer in $G$. Clearly
$H dot C_G lr((H)) subset N lr((H))$. We define
$ C'_i = sum_(x in frak(C)_i ∩ C_G lr((H))) x, quad 1 <= i <= s, $
<eq:centralizer-class-sum-projection>
or $C'_i = 0$ if $frak(C)_i ∩ C_G lr((H))$ is empty. Let us show that if
$C'_i != 0$, then $C'_i$ is a sum of elements which make up certain conjugate
classes in $N lr((H))$. For if $x in frak(C)_i ∩ C_G lr((H))$, the transform of
$x$ by any element of $N lr((H))$ also lies in $frak(C)_i ∩ C_G lr((H))$ (see
Exercise @exc:centralizer-normalizer-conjugation), and this proves the
assertion. Thus each $C'_i$ lies in the center of $overline(K) dot N lr((H))$.

We shall use repeatedly

#lemma[
  $C'_i != 0$ if and only if $H scripts(subset)_c H_i$. In particular, if
  $H = H_n$ (the defect group of $frak(C)_n$), then $C'_n != 0$, and in fact
  $frak(C)_n ∩ C_G lr((H))$ consists of a single class in $N lr((H))$.
]<lem:centralizer-class-sum-projection-nonzero>

#proof[
  We note that $C'_i != 0$ if and only if there exists an $x$ in
  $frak(C)_i ∩ C_G lr((H))$. But such an $x$ exists if and only if
  $H subset N lr((x))$ for some $x in frak(C)_i$, that is, if and only if
  $H scripts(subset)_c H_i$.

  Now let $H = H_n = p$-Sylow subgroup of $N lr((x))$, where $x in frak(C)_n$ is
  fixed. The above shows at once that $C'_n != 0$. We must now prove that if
  $t in G$ is such that $t^(-1) x t in C_G lr((H))$, then
  $ t^(-1) x t = z^(-1) x z quad "for some" thin z in N lr((H)). $
  <eq:class-centralizer-fusion-control>
  Now $t^(-1) x t in C_G lr((H))$ implies $H subset N lr((t^(-1) x t))$. Since
  $N lr((x))$ and $N lr((t^(-1) x t))$ have the same order and $H$ is a
  $p$-Sylow subgroup of $N lr((x))$, we conclude
  #source(635)
  that $H$ is also a $p$-Sylow subgroup of $N lr((t^(-1) x t))$. Each $p$-Sylow
  subgroup of $N lr((t^(-1) x t))$ is of the form $t^(-1) H_0 t$, where $H_0$ is
  a $p$-Sylow subgroup of $N lr((x))$. Thus
  $ H = t^(-1) H_0 t $
  for some $p$-Sylow subgroup $H_0$ of $N lr((x))$. But all $p$-Sylow subgroups
  of $N lr((x))$ are conjugate in $N lr((x))$, and so $H_0 = y^(-1) H y$ for
  some $y in N lr((x))$. This yields
  $ H = t^(-1) y^(-1) H y t, $
  whence $y t in N lr((H))$. Set $y t = z in N lr((H))$. Then
  $ x = y^(-1) x y = t z^(-1) x z t^(-1), $
  which implies @eq:class-centralizer-fusion-control, and the lemma is
  established.
]

#lemma[
  For $1 <= i,j <= s$,
  $ C'_i dot C'_j equiv sum_(1 <= k <= s) a_(i j k) C'_k (mod P G). $
]<lem:centralizer-class-sum-projection-multiplicativity>

#proof[
  Set $C_i = C'_i + C''_i$, where
  $ C''_i = sum_(x in frak(C)_i \ x in.not C_G lr((H))) x. $
  Then
  $
    (C'_i + C''_i)(C'_j + C''_j) =
    sum_(k=1)^s a_(i j k)(C'_k + C''_k).
  $
  Since no element of $C''_i C'_j$ or $C'_i C''_j$ can lie in $C_G lr((H))$, the
  lemma will be proved once we show that the number $N''$ of times an element
  $z in C_G lr((H))$ occurs in $C''_i C''_j$ is a multiple of $p$. Now $N''$ is
  the number of solutions of
  $
    x y = z, quad x in frak(C)_i, y in frak(C)_j,
    x in.not C_G lr((H)), y in.not C_G lr((H)).
  $
  The argument used in the proof of Lemma
  @lem:class-product-defect-group-containment can be readily applied to this
  case to show that $p divides N''$, and the result follows.
]

Let us set
$
  overline(Lambda) = "center of" thin overline(K)G,
  quad overline(Lambda)_H = "center of" thin overline(K) dot N lr((H)),
$
$ overline(Lambda)' = sum_(i=1)^s overline(K) C'_i subset overline(Lambda)_H. $
By Lemma @lem:centralizer-class-sum-projection-multiplicativity, we see that
$overline(Lambda)'$ is a subring of $overline(Lambda)_H$. We may define a
$overline(K)$-homomorphism of $overline(Lambda)$ onto $overline(Lambda)'$ by
means of $C_i arrow.r C'_i$, $1 <= i <= s$. Lemma
@lem:centralizer-class-sum-projection-multiplicativity shows that this map is in
fact an _algebra_
#source(636)
homomorphism; that is, it preserves addition, multiplication, and the action of
$overline(K)$. The kernel of the mapping is
$ overline(T) = sum_(C'_i=0) overline(K) C_i $
<eq:centralizer-class-sum-projection-kernel>
and is an ideal in $overline(Lambda)$. Then
$overline(Lambda) slash overline(T) ≅ overline(Lambda)'$ as
$overline(K)$-algebras.

We had denoted by $delta_1,dots,delta_t$ the block idempotents of
$overline(K)G$, and we had defined linear characters $psi_1,dots,psi_t$ such
that for each $i$, $1 <= i <= t$, $psi_i:overline(Lambda) arrow.r overline(K)$
is a $overline(K)$-homomorphism for which $psi_i lr((delta_j)) = overline(1)$ or
$overline(0)$ according to whether $j = i$ or $j != i$. Now let ${tilde(B)_i}$
denote the blocks of $overline(K) dot N lr((H))$, with block idempotents
${tilde(delta)_i}$ and linear characters ${tilde(psi)_i}$, where each
$tilde(psi)_i$ maps $overline(Lambda)_H$ into $overline(K)$.

Suppose that under the mapping
$overline(Lambda) arrow.r overline(Lambda)' subset overline(Lambda)_H$, the
idempotent $delta_i$ maps onto $delta'_i$. Since $overline(1) = sum delta_i$, we
have also $overline(1) = sum delta'_i$, and the ${delta'_i}$ are orthogonal
central idempotents in $overline(Lambda)_H$, except that some of the
${delta'_i}$ may be zero. Each non-zero idempotent $delta'_i$ is then uniquely
expressible as a sum of block idempotents ${tilde(delta)_j}$. We shall call
these ${tilde(delta)_j}$ the #idx("Subordinates")_subordinates_ of $delta_i$
(relative to the subgroup $H$ of $G$) and shall say that $delta_i$ _dominates_
each such $tilde(delta)_j$ (notation: $tilde(delta)_j < delta_i$ or
$delta_i > tilde(delta)_j$). Note that $delta'_i = 0$ if and only if
$delta_i in overline(T)$. Obviously we have $tilde(delta)_j < delta_i$ if and
only if $tilde(psi)_j lr((delta'_i)) = overline(1)$.

#lemma[
  $tilde(delta)_j < delta_i$ if and only if
  $tilde(psi)_j lr((C'_k)) = psi_i lr((C_k))$ for $1 <= k <= s$.
]<lem:subordinate-block-central-character-criterion>

#proof[
  If $tilde(psi)_j lr((C'_k)) = psi_i lr((C_k))$ for all $k$, then
  $tilde(psi)_j lr((delta'_i)) = psi_i lr((delta_i)) = overline(1)$, and so
  $tilde(delta)_j < delta_i$. Suppose conversely that
  $tilde(delta)_j < delta_i$, so that
  $tilde(psi)_j lr((delta'_i)) = overline(1)$, and consider the map
  $theta:overline(Lambda) arrow.r overline(K)$ defined by
  $
    overline(Lambda) arrow.r overline(Lambda) slash overline(T) ≅
    overline(Lambda)' arrow.r_(tilde(psi)_j) overline(K).
  $
  Then $theta$ is surely a linear character on $overline(Lambda)$, and thus
  $theta$ must coincide with a linear character $psi_l$ for some $l$. In that
  case
  $ psi_l lr((delta_i)) = tilde(psi)_j lr((delta'_i)) = overline(1), $
  proving that $l = i$ and establishing the fact that
  $psi_i lr((C_k)) = tilde(psi)_j lr((C'_k))$ for all $k$. Thus the proof is
  completed.
]

#corollary[
  $delta'_i = 0$ if and only if $psi_i lr((C_n)) != 0$ for some $n$ such that
  $C'_n = 0$.
]<cor:zero-block-projection-central-character-criterion>

#proof[
  If $delta'_i != 0$, then $delta_i > tilde(delta)_j$ for some $j$, and hence
  $psi_i lr((C_n)) = tilde(psi)_j lr((C'_n)) = 0$ whenever $C'_n = 0$. On the
  other hand, suppose $delta'_i = 0$; then (using
  @eq:block-idempotent-class-sum-coefficients)
  $ 0 = delta'_i = sum_(n=1)^s overline(b)_(i n) C'_n, $
  #source(637)
  and thus $overline(b)_(i n) = 0$ whenever $C'_n != 0$. This implies that
  $
    delta_i = sum_(n=1)^s overline(b)_(i n) C_n =
    sum_(1 <= n <= s \ C'_n=0) overline(b)_(i n) C_n,
  $
  and consequently
  $
    overline(1) = psi_i lr((delta_i)) =
    sum_(1 <= n <= s \ C'_n=0) overline(b)_(i n) psi_i lr((C_n)).
  $
  Therefore $psi_i lr((C_n)) != 0$ for at least one $n$ for which $C'_n = 0$,
  and the corollary is proved.
]

In @def:conjugate-class-defect-group we have defined defect groups of
$p$-regular classes of $G$. We are now ready to associate defect groups with the
blocks of $overline(K)G$.

#idx("Defect group of a block", target: [@def:block-defect-group])
#definition[
  To each block $B_j$ of defect $d_j$ there corresponds [because of
  @cor:block-nonzero-equal-defect-class-coefficient] a $p$-regular class
  $frak(C)_n$ of defect $d_j$ such that
  $ overline(b)_(j n) psi_j lr((C_n)) != 0, $
  <eq:block-defect-group-class-selection>
  where $b_(j n)$ is defined by @eq:block-idempotent-class-sum-coefficients, and
  where $psi_j$ is the linear character associated with the block $B_j$. Any
  defect group $H_n$ of the class $frak(C)_n$ is called a _defect group_ of the
  block $B_j$.
]<def:block-defect-group>

Although the defect group of a class is determined up to conjugacy, it is by no
means clear that the defect group of a block is unique up to conjugacy, since
@eq:block-defect-group-class-selection may hold for more than one $p$-regular
class $frak(C)_n$. The next result will imply (among other things) that the
defect groups of a block are uniquely determined up to conjugacy.

#theorem[
  Let $H_k$ be a defect group for the block $B_j$. Then $overline(b)_(j n) != 0$
  implies that $H_n scripts(subset)_c H_k$.
]<th:block-idempotent-support-defect-group-containment>

#proof[
  In @eq:centralizer-class-sum-projection through
  @lem:subordinate-block-central-character-criterion, take $H = H_n$, and
  suppose that $H_n scripts(subset)_c H_k$ is false. By Lemma
  @lem:centralizer-class-sum-projection-nonzero, we conclude that $C'_k = 0$.
  But by @cor:zero-block-projection-central-character-criterion we then deduce
  that $delta'_j = 0$ because $psi_j lr((C_k)) != 0$. As in the proof of
  @cor:zero-block-projection-central-character-criterion, from the fact that
  $delta'_j = 0$, we may conclude that $overline(b)_(j m) = 0$ whenever
  $C'_m != 0$. But by @lem:centralizer-class-sum-projection-nonzero we have
  $C'_n != 0$, and hence $overline(b)_(j n) = 0$. This completes the proof.
]

#corollary[
  The defect group of a block is uniquely determined up to conjugacy.
]<cor:block-defect-group-conjugacy-uniqueness>

#corollary[
  Let $H_k$ be a defect group of the block $B_j$. Then
  #source(638)
  $
    delta_j = sum_(1 <= n <= r \ H_n scripts(subset)_c H_k)
    overline(b)_(j n) C_n,
  $
  and
  $
    sum_(1 <= n <= r \ H_n scripts(=)_c H_k)
    overline(b)_(j n) psi_j lr((C_n)) = overline(1).
  $
]<cor:block-idempotent-defect-group-support>

#proof[
  From @eq:block-idempotent-class-sum-coefficients and
  @lem:block-idempotent-irregular-coefficients-zero, we have
  $ delta_j = overline(e)_j = sum_(n=1)^r overline(b)_(j n) C_n. $
  The first result now follows from Theorem
  @th:block-idempotent-support-defect-group-containment. Since
  $overline(1) = psi_j lr((delta_j))$, the second equality is a consequence of
  the first as soon as @lem:block-linear-character-low-class-defect is taken
  into account.
]

#corollary[
  Let $H_k$ be a defect group of the block $B_j$ of defect $d_j$, and let $B_i$
  be any block of defect $d_j$. If
  $
    sum_(1 <= n <= r \ H_n scripts(=)_c H_k)
    overline(b)_(j n) psi_i lr((C_n)) = overline(1),
  $
  then $i = j$.
]<cor:equal-defect-block-defect-group-character-test>

#proof[
  If $H_n$ has smaller order than $H_k$, then $psi_i lr((C_n)) = 0$ by
  @lem:block-linear-character-low-class-defect. We may thus rewrite the given
  equation as
  $
    sum_(1 <= n <= r \ H_n scripts(subset)_c H_k)
    overline(b)_(j n) psi_i lr((C_n)) = overline(1).
  $
  By Corollary @cor:block-idempotent-defect-group-support the left-hand side is
  just $psi_i lr((delta_j))$, and since $psi_i lr((delta_j)) = overline(1)$, we
  must have $i = j$. This completes the proof.
]

An obvious consequence is as follows:

#corollary[
  Let $Z_i$ and $Z_k$ belong to blocks with the same defect group $H$. Then they
  belong to the same block if and only if
  $overline(omega)^((i)) lr((C_n)) = overline(omega)^((k)) lr((C_n))$ for all
  $p$-regular classes $frak(C)_n$ whose defect group $H_n$ is conjugate to $H$.
]<cor:same-defect-group-block-central-character-criterion>

A bit less immediate is yet another implication of the preceding results.

#corollary[
  $psi_j lr((C_n)) != 0$ implies that $H_k scripts(subset)_c H_n$, where $H_k$
  is a defect group of $B_j$.
]<cor:nonzero-block-character-defect-group-containment>

#proof[
  Take $H = H_k$ in @eq:centralizer-class-sum-projection through
  @lem:subordinate-block-central-character-criterion, and suppose
  $H_k scripts(subset)_c H_n$ is false. Then by
  @lem:centralizer-class-sum-projection-nonzero we have $C'_n = 0$. By
  hypothesis, $psi_j lr((C_n)) != 0$, so we deduce that $delta'_j = 0$ [from
  Corollary @cor:zero-block-projection-central-character-criterion]. But
  #source(639)
  $delta'_j$ cannot be $0$ since $overline(b)_(j k) C'_k$ is a non-zero summand
  of $delta'_j$. This completes the proof.
]

We state now another preliminary result which is a special case of Theorem
@th:normal-p-subgroup-block-defect-bound of the next section. The proof is given
in the first two paragraphs of the proof of that theorem and may be read at this
point.

#lemma[
  Let $H triangle.l G$, $[H:1] = p^d$, $d > 0$. Then every block of
  $overline(K)G$ has defect $>= d$.
]<lem:normal-p-subgroup-block-defect-bound>

One last preliminary result is necessary before we can prove the main theorem.

#lemma[
  Let $B_j$ be a block of $overline(K)G$ with defect group $H_k$ and block
  idempotent $delta_j$. Suppose that $delta_j > tilde(delta)_i$, where
  $tilde(delta)_i$ is the block idempotent of a block $tilde(B)_i$ of
  $overline(K) dot N lr((H_k))$. Then $H_k$ is also a defect group for
  $tilde(B)_i$.
]<lem:subordinate-normalizer-block-defect-group>

#proof[
  In @eq:centralizer-class-sum-projection through
  @lem:subordinate-block-central-character-criterion, take $H = H_k$. Then we
  know from Lemma @lem:centralizer-class-sum-projection-nonzero that
  $C'_k != 0$. Since also $overline(b)_(j k) != 0$, we conclude that
  $delta'_j != 0$, and therefore there is at least one subordinate
  $tilde(delta)_i$ of $delta_j$. From
  @lem:subordinate-block-central-character-criterion we obtain
  $tilde(psi)_i lr((C'_k)) = psi_j lr((C_k)) != 0$, the latter because $H_k$ is
  a defect group for $B_j$.

  By Lemma @lem:centralizer-class-sum-projection-nonzero we know that $C'_k$ is
  the sum of all elements in some $p$-regular conjugate class $frak(C)'$ of
  $N lr((H))$. Let $x in frak(C)'$, and let $N' lr((x))$ be its normalizer in
  $N lr((H))$. Since $H$ is the defect group of $B_j$, we may assume that $H$ is
  a $p$-Sylow subgroup of $N lr((x))$. Then we have
  $ H subset N' lr((x)) subset N lr((x)), $
  and thus $H$ is also a $p$-Sylow subgroup of $N' lr((x))$. This shows that $H$
  is (up to conjugacy) a defect group of the class $frak(C)'$.

  Now let $H'_i$ be any defect group of the block $tilde(B)_i$. Since
  $tilde(psi)_i lr((C'_k)) != 0$, we conclude from
  @cor:nonzero-block-character-defect-group-containment that
  $H'_i scripts(subset)_c H$. On the other hand, $H triangle.l N lr((H))$, and
  $H$ is a $p$-group, and so by @lem:normal-p-subgroup-block-defect-bound we
  have $[H:1] divides [H'_i:1]$. This shows that $H'_i scripts(=)_c H$ and
  completes the proof.
]

#corollary[
  $H_k$ is a maximal normal $p$-subgroup of $N lr((H_k))$.
]<cor:block-defect-group-normalizer-p-core>

#proof[
  The preceding lemma shows that $H_k$ is a defect group of a block of
  $overline(K) dot N lr((H_k))$. By Lemma
  @lem:normal-p-subgroup-block-defect-bound we therefore know that the order of
  $H_k$ is a multiple of the order of any normal $p$-subgroup of $N lr((H_k))$,
  and this gives the result.
]

We may now prove the main result of this section.

#theorem(title: [Brauer [@bib:Brauer1944; @bib:Brauer1946; @bib:Brauer1956];
  Osima [@bib:Osima1955]])[
  There is a one-to-one correspondence between the blocks of $overline(K)G$ with
  defect
  #source(640)
  group $H$ and the blocks of $overline(K) dot N lr((H))$ with defect group $H$.
]<th:brauer-block-defect-group-normalizer-correspondence>

#proof[
  Let $B_1,dots,B_n$ be the blocks of $overline(K)G$ with defect group $H$. We
  showed in @lem:subordinate-normalizer-block-defect-group that for each
  $delta_j$, $1 <= j <= n$, there is at least one block $tilde(B)_i$ of
  $overline(K) dot N lr((H))$ such that $delta_j > tilde(delta)_i$ and such that
  $H$ is also the defect group of $tilde(B)_i$. On the other hand, let
  $tilde(B)$ be any block of $overline(K) dot N lr((H))$ with defect group $H$,
  and let $tilde(delta)$ be its block idempotent, $tilde(psi)$ its linear
  character. Since $overline(1) = delta'_1 + dots + delta'_t$, it follows that
  $tilde(delta)$ is a summand of some $delta'_i$, $1 <= i <= t$, and so
  $tilde(delta) < delta_i$ for some $i$, $1 <= i <= t$. Let us show that $B_i$
  has defect group $H$, so that $B_i$ is one of the blocks $B_1,dots,B_n$.
  Suppose that $B_i$ has defect group $D$, a $p$-Sylow subgroup in
  $N lr((x_l))$. Since $H$ is a defect group, we may write $H = p$-Sylow
  subgroup in $N lr((x_k))$, and we have shown in
  @lem:centralizer-class-sum-projection-nonzero that $C'_k$ is just a class sum
  in $N lr((H))$. We now have (since $H$ is a defect group for $tilde(B)$)
  $ psi_i lr((C_k)) = tilde(psi) lr((C'_k)) != 0, $
  so that by @cor:nonzero-block-character-defect-group-containment we have
  $D scripts(subset)_c H$. On the other hand, we have
  $ tilde(psi) lr((C'_l)) = psi_i lr((C_l)) != 0 $
  since $D$ is a defect group for $B_i$, and therefore [again using
  @cor:nonzero-block-character-defect-group-containment] the defect group $H$ of
  $tilde(B)$ is contained in a conjugate of the normalizer of $x_l$ in
  $N lr((H))$ for the above $x_l$. The normalizer of $x_l$ in $N lr((H))$ is
  just $N lr((x_l)) ∩ N lr((H))$, and since $D$ is a $p$-Sylow subgroup of
  $N lr((x_l))$, we deduce from $H scripts(subset)_c N lr((x_l)) ∩ N lr((H))$
  that $[H:1] divides [D:1]$. Hence $H scripts(=)_c D$, and so $B_i$ has defect
  group $H$.

  In order to complete the proof, we need show only that for each $delta_i$,
  $1 <= i <= n$, there is only one block idempotent of
  $overline(K) dot N lr((H))$ subordinate to $delta_i$. Suppose (to fix the
  notation) that both $tilde(delta)_1 < delta_1$ and $tilde(delta)_m < delta_1$.
  By Lemma @lem:subordinate-block-central-character-criterion we have
  $tilde(psi)_1 lr((C'_l)) = tilde(psi)_m lr((C'_l))$ for $1 <= l <= s$. Now let
  $frak(C)'$ be any $p$-regular class in $N lr((H))$ with defect group $H$. By
  @lem:centralizer-class-sum-projection-nonzero, we know that
  $frak(C)' = frak(C)_k ∩ C_G lr((H))$ for some $p$-regular class $frak(C)_k$ of
  defect group $H$, and that $C'_k$ is just a class sum in $N lr((H))$.
  Therefore we have shown that
  $tilde(psi)_1 lr((C'_k)) = tilde(psi)_m lr((C'_k))$, where $C'_k$ is the class
  sum in $N lr((H))$ of any $p$-regular class of $N lr((H))$ with defect group
  $H$. It follows from @cor:equal-defect-block-defect-group-character-test that
  $m = 1$, and the theorem is proved.
]

This result enables us to work with the group $N lr((H))$ rather than $G$ when
we are trying to determine the blocks of $overline(K)G$ with defect group $H$.
The advantage of this is that $H triangle.l N lr((H))$, and as we shall see in
§@sec:block-theory-for-groups-with-normal-p-subgroups, the determination of the
blocks of a group is considerably simplified by the existence of a normal
$p$-subgroup.

#source(641)
#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  If $x in C_G lr((H))$ and $y in N lr((H))$, prove that
  $y^(-1) x y in C_G lr((H))$. From this, deduce that
  $H dot C_G lr((H)) triangle.l N lr((H))$.
]<exc:centralizer-normalizer-conjugation>

#exercise[
  (Osima [@bib:Osima1955]). Prove that, for fixed $n$, the sum
  $ sum_(h_i <= n) overline(K) C_i $
  is an ideal in the center of $overline(K)G$. Furthermore, for fixed $j$ the
  sum
  $ sum_(1 <= i <= s \ H_i scripts(subset)_c H_j) overline(K) C_i $
  is an ideal in the center of $overline(K)G$.
]<exc:class-defect-group-supported-center-ideals>

#exercise[
  If $G$ is a $p$-group, show that $overline(K)G$ contains only one block.
]<exc:p-group-single-modular-block>
