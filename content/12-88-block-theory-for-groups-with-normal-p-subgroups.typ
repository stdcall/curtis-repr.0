#import "main-defs.typ": *
#import "statements.typ": *

== Block Theory for Groups with Normal $p$-Subgroups
<sec:block-theory-for-groups-with-normal-p-subgroups>
#idx(
  "Block theory for groups with normal $p$-subgroups",
  target: [@sec:block-theory-for-groups-with-normal-p-subgroups],
)

We have seen in §@sec:defect-groups how the problem of determining the blocks of
a group can be reduced to a corresponding problem for another group which has a
normal $p$-subgroup. We shall consider here what additional information is
obtainable from the existence of such normal $p$-subgroups. The results in this
section are due to Brauer [@bib:Brauer1956].

Throughout this section, we let $H triangle.l G$, $[H:1] = p^b$, $b >= 0$, and
we keep the notations of §@sec:blocks. Write $G^* = G slash H$, and let
$x^* in G^*$ denote the image of $x in G$. The mapping $G arrow.r G^*$ induces
an algebra homomorphism of $overline(K)G$ onto $overline(K)G^*$, and this
homomorphism maps the center $overline(Lambda)$ of $overline(K)G$ into the
center $Lambda^*$ of $overline(K)G^*$. We shall show how this permits us to
assign to each block $B$ of $overline(K)G$ a collection of blocks ${B_i^*}$ of
$overline(K)G^*$.

Let $z in overline(K)G$ map onto $hat(z) in overline(K)G^*$ under the
homomorphism induced by $G arrow.r G^*$. If
$overline(1) = delta_1 + dots + delta_t$ is the decomposition of $overline(1)$
into block idempotents of $overline(K)G$, then clearly
$ overline(1) = hat(delta)_1 + dots + hat(delta)_t, $
and these ${hat(delta)_i}$ are orthogonal central idempotents in
$overline(K)G^*$ (except that some of them may be zero). Let us show at once
that each $hat(delta)_i != 0$. For fixed $i$, let $F$ be an irreducible
$overline(K)G$-module belonging to the block $B_i$ of $overline(K)G$. By
@lem:irreducible-block-idempotent-test, we have $bold(F) lr((delta_i)) != 0$. By
Clifford's theorem @th:clifford-restriction and Theorem
@th:p-group-modular-radical, it follows that $bold(F) lr((h)) = bold(I)$ for
$h in H$, and so $bold(F)$ induces an irreducible $overline(K)$-representation
$bold(F)^*$ of $G^*$ by means of
$ bold(F)^* lr((x^*)) = bold(F) lr((x)), quad x in G. $
<eq:normal-p-quotient-modular-representation>
#source(642)
Then $bold(F)^* lr((hat(delta)_i)) = bold(F) lr((delta_i)) != 0$, which proves
that $hat(delta)_i != 0$.

It follows from the above that each $hat(delta)_i$ is a sum of block idempotents
${delta_j^*}$ of $overline(K)G^*$, called the #idx("Subordinates")_subordinates_
of $delta_i$. We shall say that $delta_i$ _dominates_ each of its subordinates
$delta_j^*$ and shall write $delta_i > delta_j^*$, $delta_j^* < delta_i$. (We
use a corresponding notation for the blocks themselves.) The preceding
discussion shows that $delta_i > delta_j^*$ if and only if
@eq:normal-p-quotient-modular-representation holds for some $F in B_i$ and some
$F^* in B_j^*$.

On the other hand, we may characterize the above connection between blocks of
$G$ and $G^*$ by means of the respective linear characters ${psi}$ and
${psi^*}$. It is clear that $delta_i > delta_j^*$ if and only if
$psi_j^* lr((hat(delta)_i)) = overline(1)$. We use this to prove

#lemma[
  Let $B$ be a block of $overline(K)G$ with linear character $psi$, let $B^*$ be
  a block of $overline(K)G^*$ with linear character $psi^*$, and let
  $tau:overline(Lambda) arrow.r Lambda^*$ be the homomorphism induced by
  $G arrow.r G^*$. Then $B > B^*$ if and only if $psi = psi^* tau$.
]<lem:normal-p-quotient-block-character-criterion>

#proof[
  Let $B^*$ be a block of $overline(K)G^*$, and suppose that $B^* < B_i$, so
  that $psi^* lr((hat(delta)_i)) != 0$. Now $psi^* tau$ is a non-zero algebra
  homomorphism of $overline(Lambda)$ into $overline(K)$, and by the results of
  §@sec:blocks, we must have $psi^* tau = psi_j$ for some $j$. Then
  $
    psi_j lr((delta_i)) = psi^* tau lr((delta_i)) =
    psi^* lr((hat(delta)_i)) != 0,
  $
  which implies that $i = j$. This proves that if $B^* < B_i$, then
  $psi^* tau = psi_i$.

  Conversely, $psi^* tau = psi_i$ implies
  $overline(1) = psi_i lr((delta_i)) = psi^* lr((hat(delta)_i))$, and so
  $B_i > B^*$. This completes the proof.
]

The first main result of this section gives a sharpened form of Lemma
@lem:normal-p-subgroup-block-defect-bound.

#theorem[
  The defect group of any block of $overline(K)G$ contains a conjugate of $H$,
  and so the defect of any block must be $>= b$. If $B$ and $B^*$ are blocks of
  $overline(K)G$ and $overline(K)G^*$ respectively, with defects $d$ and $d^*$
  and defect groups $D$ and $D^*$, and if $B > B^*$, then
  $D^* scripts(subset)_c D H slash H$ and $d^* <= d-b$. Furthermore, there
  exists at least one $B^*$ subordinate to $B$ for which $d^* = d-b$.
]<th:normal-p-subgroup-block-defect-bound>

#proof[
  Let $psi$ be the linear character defining the block $B$. Then we may take $D$
  to be a $p$-Sylow subgroup of $N lr((x_i))$, where $x_i in frak(C)_i$ and
  $psi lr((C_i)) != 0$, and we have $[D:1] = p^d$. Let $B > B^*$, and let
  $psi^*$ be the linear character associated with $B^*$, so that
  $psi^* lr((hat(C)_i)) = psi lr((C_i)) != 0$.

  Since $C_i$ is a sum of $g slash n_i$ conjugates of $x_i$, it is clear that
  $hat(C)_i$ is a sum of conjugates of $x_i^*$. Because $hat(C)_i in Lambda^*$,
  each conjugate of $x_i^*$
  #source(643)
  (in $G^*$) occurs with the same multiplicity in $hat(C)_i$. Now $x_i^*$ has
  $p^(-b) g slash n_i^*$ distinct conjugates where $n_i^* =$ order of
  $N lr((x_i^*))$, and their sum $C_i^*$ is the class sum for $x_i^*$. Therefore
  $ hat(C)_i = (g/n_i)/(g/(n_i^* p^b)) C_i^* = (n_i^* p^b)/n_i C_i^*, $
  which shows incidentally that $n_i^* p^b slash n_i in ZZ$. We now have
  $ 0 != psi^* lr((hat(C)_i)) = (n_i^* p^b)/n_i psi^* lr((C_i^*)) $
  where the coefficient is taken modulo $p$. This proves that
  $n_i^* p^b slash n_i$ is not divisible by $p$ and also that
  $psi^* lr((C_i^*)) != 0$.#footnote(numbering: _ => "†")[
    Since $n_i^* p^b slash n_i$ is not a multiple of $p$, we have
    $d = nu lr((n_i)) >= b$, and thus Lemma
    @lem:normal-p-subgroup-block-defect-bound is established.
  ]

  We observe next that $N lr((x_i)) H slash H$ is a subgroup of $N lr((x_i^*))$,
  and so its order divides $n_i^*$. If we set $m_i =$ order of
  $N lr((x_i)) ∩ H$, then
  $ [N lr((x_i)) H:H] = [N lr((x_i)):N lr((x_i)) ∩ H] = n_i slash m_i, $
  and furthermore $m_i divides p^b$ since $N lr((x_i)) ∩ H$ is a subgroup of
  $H$. But
  $ (n_i^* p^b)/n_i = p^b/m_i dot frac(n_i^*, n_i/m_i), $
  and the left-hand side is not a multiple of $p$, so that we must have
  $m_i = p^b$. This implies that $H subset N lr((x_i))$. Since $H$ is a
  $p$-group contained in $N lr((x_i))$, it follows from @prop:sylow-containment
  that $H scripts(subset)_c D$, which proves the first statement in the theorem.

  Continuing with the proof, we find from
  @cor:nonzero-block-character-defect-group-containment that since
  $psi^* lr((C_i^*)) != 0$, we have $D^* scripts(subset)_c H_i^*$ where $H_i^*$
  is a $p$-Sylow subgroup of $N lr((x_i^*))$. The preceding argument shows that
  any $p$-Sylow subgroup of $N lr((x_i)) slash H$ is also a $p$-Sylow subgroup
  of $N lr((x_i^*))$. Furthermore we have
  $
    [N lr((x_i)):H] / [D H:H] = [N lr((x_i)):1] / [D H:1] =
    [N lr((x_i)):D] / [D H:D];
  $
  since $p divides.not [N lr((x_i)):D]$, this proves that $D H slash H$ is a
  $p$-Sylow subgroup of $N lr((x_i)) slash H$. Therefore
  $D^* scripts(subset)_c D H slash H$, and from this, we find readily that
  $d^* <= d-b$.

  Finally, choose $F in B$ so that $nu lr((f)) = e-d$. Then $F^* in B^*$ for
  some subordinate $B^*$ of $B$, and so
  $d^* >= nu lr((p^(-b) g)) - nu lr((f)) = d-b$. But we already know that
  $d^* <= d-b$, and therefore $d^* = d-b$. This completes the proof.
]

#source(644)
We are now ready to improve the result of Corollary
@cor:block-idempotent-defect-group-support by taking advantage of the hypotheses
of this section.

#theorem[
  Let $B_j$ be a block of $overline(K)G$ with defect group $H$. Then its block
  idempotent $delta_j$ is given by
  $ delta_j = sum_(1 <= n <= r \ H_n=H) overline(b)_(j n) C_n. $
]<th:normal-defect-group-block-idempotent-support>

#proof[
  In @eq:centralizer-class-sum-projection through
  @lem:subordinate-block-central-character-criterion, choose $H$ to be the $H$
  of this section. Then $N lr((H)) = G$, and so for each $i$, $1 <= i <= s$,
  either $C'_i = C_i$ or $C'_i = 0$. By Lemma
  @lem:centralizer-class-sum-projection-nonzero we have $C'_i = C_i$ if and only
  if $H scripts(subset)_c H_i$.

  We show next that $delta'_j = delta_j$ for $1 <= j <= t$. By
  @cor:block-idempotent-defect-group-support, we may write
  $
    delta_j = sum_(H_n scripts(subset)_c H) overline(b)_(j n) C_n,
    quad delta'_j = sum_(H_n scripts(subset)_c H) overline(b)_(j n) C'_n
  $
  where $1 <= n <= r$ in each summation. Since $C'_n = 0$ unless
  $H scripts(subset)_c H_n$, we may rewrite the latter formula as
  $
    delta'_j = sum_(1 <= n <= r \ H_n scripts(=)_c H)
    overline(b)_(j n) C_n,
  $
  and so
  $
    psi_j lr((delta'_j)) = sum_(1 <= n <= r \ H_n scripts(=)_c H)
    overline(b)_(j n) psi_j lr((C_n)) = overline(1)
  $
  by @cor:block-idempotent-defect-group-support. But by Theorem
  @th:brauer-block-defect-group-normalizer-correspondence we know that
  $delta'_j$ is a block idempotent of $overline(K) dot N lr((H))$, that is, of
  $overline(K)G$. Then $psi_j lr((delta'_j)) = overline(1)$ shows that
  $delta_j = delta'_j$. Finally, since $H triangle.l G$, $H_n scripts(=)_c H$
  implies $H_n = H$, and the theorem is proved.
]

Next we shall show how the problem of finding the blocks of $overline(K)G$ with
defect group $H$ can be reduced to a problem involving the blocks of defect $0$
of $W^* = W slash H$ where $W = H dot C_G lr((H))$. Since $H triangle.l G$, it
is easily seen that also $W triangle.l G$. We shall now establish a one-to-one
correspondence between blocks of $overline(K)G$ with defect group $H$ and
collections of $G^*$-conjugate irreducible $K$-characters ${theta_i}$ of $W^*$,
each $theta_i$ belonging to a block of $overline(K)W^*$ of defect $0$, and the
number $n$ of distinct conjugates in each collection satisfying
$nu lr((n)) = nu lr(([G:W]))$.

To begin with, we recall some results from
§@sec:the-restriction-of-irreducible-modules-to-normal-subgroups. Let $theta$ be
any $K$-character of $W$. For fixed $y in G$ define
$ theta' lr((x)) = theta lr((y x y^(-1))), quad x in W. $
Then $theta'$ is a #idx("Conjugate character")_G-conjugate_ of $theta$, has the
same degree as $theta$, and is
#source(645)
again a $K$-character of $W$. The #idx("Inertia group")inertia group
$I_G lr((theta))$ consists of all $y in G$ for which $theta'$ coincides with
$theta$. Then $W subset I_G lr((theta)) subset G$, and the number of distinct
$G$-conjugates of $theta$ is $[G:I_G lr((theta))]$. If $theta$ belongs to a
block of defect $0$, so does each of its $G$-conjugates.

We note further that if the representation of $W$ whose character is $theta$
maps each $h in H$ onto $bold(I)$, this representation induces a representation
of $W^* = W slash H$, and so $theta$ may be viewed as a character of $W^*$. It
is easily found that the inertia group $I_(G^*) lr((theta))$ gotten from
considering $theta$ as a character of $W^*$ is given by
$I_(G^*) lr((theta)) = I_G lr((theta)) slash H$. This shows that
$ [G^*:I_(G^*) lr((theta))] = [G:I_G lr((theta))], $
and so in computing the distinct conjugates of $theta$, we may work equally well
in $G$ or in $G^*$. Finally we observe that this entire procedure could be
reversed if we started with a character $theta$ of $W^*$.

Suppose now that $B$ is a block of $overline(K)G$ with defect group $H$. By
Theorem @th:normal-p-subgroup-block-defect-bound we have $B > B^*$ for some
block $B^*$ of $overline(K)G^*$, and $B^*$ has defect $0$. Let $Z$ be the unique
irreducible $K$-representation of $G^*$ belonging to $B^*$: let $zeta$ be its
character and $z = zeta lr((1))$ its degree. Then
$ nu lr((z)) = nu lr(([G^*:1])) = e-b. $
<eq:normal-defect-quotient-character-degree-valuation>
The representation $bold(Z)$ induces a representation of $G$, also denoted by
$bold(Z)$, by setting
$ bold(Z) lr((x)) = bold(Z) lr((x^*)), quad x in G. $
By Exercise @exc:quotient-character-inflation-dominating-block, we know that
$Z in B$. Let $omega$ be defined as in
@eq:ordinary-central-character-trace-value, so that
$ omega lr((C_j)) = (g zeta lr((x_j))) / (z n_j), quad 1 <= j <= s. $
Since $H$ is the defect group of $B$, there exists a $p$-regular class
$frak(C)_j$ for which $overline(omega lr((C_j))) != 0$, such that $H$ is a
$p$-Sylow subgroup of $N lr((x_j))$. This latter condition implies that
$x_j in C_G lr((H)) subset W$.

By Theorem @th:clifford-equal-multiplicities we may write
$ zeta bar.v W = q(theta_1 + dots + theta_n) $
<eq:normal-defect-character-clifford-restriction>
where the ${theta_i}$ are mutually $G$-conjugate distinct irreducible
$K$-characters of $W$ and $n = [G:I_G lr((theta_1))]$. Since
$bold(Z) lr((h)) = bold(I)$ for each $h in H$, we see that the representations
of $W$ whose characters are the ${theta_i}$ also map each $h in H$ onto the
identity matrix and thus induce representations of $W^*$. Therefore each
$theta_i$ may also be viewed as an irreducible character of $W^*$. We shall show
now that $p divides.not q$,
#source(646)
$p divides.not [I_G lr((theta_1)):W]$, and that $theta_1$ (and hence $theta_i$)
belongs to a block of $W^*$ of defect $0$. We have
$overline(omega lr((C_j))) != 0$ and hence
$ nu lr((g)) + nu lr((zeta lr((x_j)))) = nu lr((z)) + nu lr((n_j)). $
Using @eq:normal-defect-quotient-character-degree-valuation and the fact that
$nu lr((n_j)) = b$, we obtain $nu lr((zeta lr((x_j)))) = 0$. But since
$zeta lr((x_j)) = q sum theta_i lr((x_j))$, we conclude that $p divides.not q$.
Next we observe that $theta_1$ is a character on $W^*$, and so, setting
$m = theta_1 lr((1))$, we have $nu lr((m)) <= nu lr((w)) - b$, where
$w = [W:1]$. But also
$ z = zeta lr((1)) = q n theta_1 lr((1)) = q n m, $
which yields
$ nu lr((m)) = nu lr((z)) - nu lr((n)) = e-b-nu lr((n)). $
These relations imply that $e <= nu lr((w)) + nu lr((n))$, and therefore
$e = nu lr((w)) + nu lr((n))$. This shows first that
$nu lr((n)) = nu lr(([G:W]))$, and second that $nu lr((m)) = nu lr((w)) - b$.
From the latter equation, we may deduce at once that $theta_1$ belongs to a
block of $W^*$ of defect $0$.

Conversely, let $theta$ be a $K$-character of $W^*$ belonging to a block of
defect $0$, and let $n = [G^*:I_(G^*) lr((theta))]$ be the number of distinct
$G^*$-conjugates of $theta$. We assume that
$nu lr((n)) = nu lr(([G^*:W^*])) = nu lr(([G:W]))$. Setting $m = theta lr((1))$,
we have $nu lr((m)) = nu lr((w)) - b$. We now view $theta$ as a $K$-character of
$W$ afforded by a representation which maps each $h in H$ onto the identity
matrix. If $theta_1 (= theta)$, $theta_2,dots,theta_n$ are the distinct
$G^*$-conjugates of $theta$, they are also the distinct $G$-conjugates of
$theta$.

Form the induced character $theta^G$ [see @eq:induced-character-class-function]
defined by
$
  theta^G lr((x)) = w^(-1) sum_(y in G) dot(theta) lr((y x y^(-1))),
  quad x in G,
$
where $dot(theta)$ coincides with $theta$ on $W$ and vanishes outside $W$. For
$x in W$, the above may be rewritten as
$
  theta^G lr((x)) = [I_G lr((theta)):W]
  {theta_1 lr((x)) + dots + theta_n lr((x))}, quad x in W.
$
If $zeta$ is any irreducible $K$-character of $G$ which occurs in $theta^G$,
then in the decomposition @eq:normal-defect-character-clifford-restriction the
same ${theta_i}$ occur as those given above. Since the representations which
afford the characters ${theta_i}$ map each $h in H$ onto the identity matrix,
the same is true for the representations affording $theta^G$ and $zeta$, and so
$zeta$ may be viewed as a character on $G^*$. If $z = zeta lr((1))$, this proves
that $nu lr((z)) <= e-b$. An easy calculation shows then that $nu lr((z)) = e-b$
and $nu lr((q)) = 0$. Thus $zeta$ (as character of $G^*$) belongs to a block
$B^*$ of defect $0$.

Now let $B$ be the block of $overline(K)G$ which dominates $B^*$, so that $zeta$
(as character of $G$) belongs to $B$. In order to prove that $B$ has defect
#source(647)
group $H$, it suffices to show that the defect of $B$ is $<= b$, since we
already know that the defect group of $B$ must contain $H$. By
@cor:nonzero-central-character-block-defect-bound, we need exhibit only a
$p$-regular class $frak(C)_i$ of defect $b$ such that
$overline(omega lr((C_i))) != 0$, where $omega$ is the linear character
associated with $zeta$.

The characters $theta_1,dots,theta_n$ of $W^*$ belong to blocks of defect $0$,
hence to distinct blocks. It follows from Exercise
@exc:distinct-block-character-minor-unimodular that there exist $p$-regular
elements $hat(a)_1,dots,hat(a)_n in W^*$ such that the determinant
$ abs(theta_i lr((hat(a)_j)))_(1 <= i,j <= n) $
is a unit in $R_P$. Let us fix $i$, $1 <= i <= n$, and choose $alpha in ZZ$ such
that $hat(a)_i^alpha = 1$, $p divides.not alpha$. If we choose $b_i in W$ so
that its image in $W^*$ is $hat(a)_i$, we have $b_i^alpha in H$. Let
$beta in ZZ$ satisfy $alpha beta equiv 1 (mod p^b)$, and set
$a_i = b_i dot b_i^(-alpha beta)$. Then it is not difficult to see that
$a_i^alpha = 1$, that $hat(a)_i$ is the image of $a_i$, and finally that
$N_G lr((a_i)) slash H = N_(G^*) lr((hat(a)_i))$. Therefore the class of each
$a_i$ has defect $>= b$.

If $frak(C)_j$ is the class of $G$ containing $a_j$, we have (since
$z q^(-1) = n m$)
$
  omega lr((C_j)) & = (g zeta lr((a_j)))/(z n_j) =
                    (g q)/(z n_j)
                    {theta_1 lr((a_j)) + dots + theta_n lr((a_j))} \
                  & = g/(n m n_j){theta_1 lr((a_j)) + dots + theta_n lr((a_j))},
                    quad 1 <= j <= n.
$
<eq:normal-defect-block-central-character-orbit-sum>
Next we observe that
$nu lr((n m n_j slash g)) = nu lr((m)) + nu lr((n)) - nu lr((g slash n_j)) >=
(e-b) - (e-b) = 0$, so each $n m n_j slash g$ lies in $R_P$. Now
$
  sum_(i=1)^n theta_i lr((a_j)) =
  (n m n_j slash g) omega lr((C_j)), quad 1 <= j <= n,
$
and the determinant $abs(theta_i lr((a_j)))$ equals the determinant
$abs(theta_i lr((hat(a)_j)))$, and thus is a unit in $R_P$. This implies that
for at least one $j$, $1 <= j <= n$, the expression
$(n m n_j slash g) omega lr((C_j))$ is a unit in $R_P$. For this particular $j$,
we have $nu lr((n_j)) = b$ and $overline(omega lr((C_j))) != 0$. Thus there
exists an $a_j in G$ whose class $frak(C)_j$ has defect $b$ and such that
$overline(omega lr((C_j))) != 0$. This completes the proof that $B$ has defect
$b$ and defect group $H$.

We have now obtained a correspondence $B arrow.l.r {theta_i}$ between blocks $B$
of $overline(K)G$ with defect group $H$ and collections of $G^*$-conjugate
characters ${theta_i}$ of $W^*$ belonging to blocks of defect $0$, such that
$nu lr((n)) = nu lr(([G:W]))$, where $n =$ number of distinct conjugates of
$theta_1$. Next we prove that another block $B'$ of $overline(K)G$ with defect
group $H$ cannot give rise to the same collection ${theta_i}$ as does $B$. If it
did, then by @eq:normal-defect-block-central-character-orbit-sum (with $x_j$
replacing $a_j$, where $x_j in W$) we would have
$overline(omega) lr((C_j)) = overline(omega)' lr((C_j))$ for all classes
$frak(C)_j$ such that $x_j in W$. (Here $omega'$ has the same significance for
$B'$ as $omega$ does for $B$.) Let $frak(C)_k$ be a $p$-regular class such that
#source(648)
$H_k scripts(=)_c H$. Since $H triangle.l G$, we must have $H_k = H$, and
therefore $x_k in C_G lr((H)) subset W$. Consequently
$overline(omega) lr((C_k)) = overline(omega)' lr((C_k))$ for each $p$-regular
class $frak(C)_k$ such that $H_k scripts(=)_c H$, which implies [by
@cor:same-defect-group-block-central-character-criterion] that $B = B'$.

Finally, let $theta'$ be a character of $W^*$ belonging to a block of defect
$0$, having $n'$ $G$-conjugates, where $nu lr((n')) = nu lr(([G:W]))$; let $B'$
be the block of $overline(K)G$ which $theta'$ determines. We must show that if
$theta' != theta_i$, $1 <= i <= n$, then $B' != B$. Let
$theta'_1,dots,theta'_(n')$ denote the conjugates of $theta'$; the analogue of
@eq:normal-defect-block-central-character-orbit-sum holds for $omega'$. From
§@sec:block-distribution-of-classes, we may find $n+n'$ $p$-regular elements
${hat(a)_i}$ in $W^*$ such that the $(n+n') times (n+n')$ determinant
$
  abs(theta_i lr((hat(a)_k)) thin theta'_(i') lr((hat(a)_k)))_(
  1 <= i <= n\, 1 <= i' <= n' \ 1 <= k <= n+n'
  )
$
is a unit in $R_P$. Using @eq:normal-defect-block-central-character-orbit-sum
for $omega$ and $omega'$, we conclude that
$overline(omega) != overline(omega)'$, and so $B != B'$. We have thus proved
that $B arrow.l.r {theta_i}$ is a one-to-one correspondence, thereby completing
the proof of the statement made after Theorem
@th:normal-defect-group-block-idempotent-support.

By combining the results just obtained with the methods of §@sec:defect-groups,
it is not difficult to establish the following result:

#theorem[
  Let $D$ be a $p$-subgroup of $G$, say $[D:1] = p^d$, and let ${theta_j}$ be a
  full system of characters of $D dot C_G lr((D)) slash D$ belonging to blocks
  of defect $0$, and such that $p divides.not [I_j:D C_G lr((D))]$ for each $j$,
  where $I_j slash D$ is the inertia group of $theta_j$ in $N lr((D)) slash D$.
  From this system ${theta_j}$, choose a complete subsystem ${theta_i}$ no two
  characters of which are conjugate relative to $N lr((D)) slash D$. To each
  $theta_i$ in the subsystem, there corresponds a block $B_i$ of $overline(K)G$
  with defect group $D$, and these give all blocks of $overline(K)G$ with defect
  group $D$. Different $theta$'s in the subsystem give different blocks.
]<th:normalizer-defect-zero-character-block-classification>

#proof[
  We refer the reader to Brauer [@bib:Brauer1956, I, pp. 437–439] for details.
]

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  If $C_G lr((H))$ is a $p$-group, then $overline(K)G$ has only one block.
  #hint[@exc:p-centralizer-single-modular-block][
    Using the notation of the proof of Theorem
    @th:normal-defect-group-block-idempotent-support, show that each $C'_i$ lies
    in $overline(K) dot C_G lr((H))$, and so each $delta'_m$ is an idempotent in
    the center of $overline(K) dot C_G lr((H))$. Since $C_G lr((H))$ is a
    $p$-group, there is only one non-zero central idempotent in
    $overline(K) dot C_G lr((H))$.
  ]<hint:p-centralizer-single-modular-block>
]<exc:p-centralizer-single-modular-block>

#exercise[
  Let $bold(W)$ be an irreducible $K$-representation of $G^*$ belonging to the
  block $B^*$ of $overline(K)G^*$, and let $bold(Z)$ be the $K$-representation
  of $G$ defined by $bold(Z) lr((x)) = bold(W) lr((x^*))$, $x in G$. Show that
  $Z$ belongs to a block $B$ of $overline(K)G$ such that $B > B^*$.
]<exc:quotient-character-inflation-dominating-block>
