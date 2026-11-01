#import "main-defs.typ": *
#import "statements.typ": *

== Introduction <sec:introduction-induced-characters>

#source(277)
Throughout this section, let $K$ be the complex field and $G$ any finite group.
We have seen in § @ss:induced-modules that for $H$ a subgroup of $G$, to each
$K H$-module $M$ there corresponds an induced $K G$-module $M^G$ given by

$ M^G = K G⊗_(K H) M. $<eq:induced-character-module>

(We consider always left modules having finite $K$-bases.) If $mu$ is the
character afforded by $M$ and $mu^G$ that of $M^G$, we call $mu^G$ an _induced
character_ and say that $mu^G$ is _induced from_ $mu$.
#idx("Characters, induced")
#idx("Induced characters")
#idx("Induced characters", "definition of $mu^G$")

In this chapter we shall be concerned mainly with characters, reserving until
Chapter @ch:induced-representations our discussion of induced modules. Let
$cal(S)$ be some collection of subgroups of $G$, such as the set of all cyclic
subgroups of $G$. We may then form the set of characters of $G$ which are
induced from characters of $K H$-modules as $H$ ranges over all subgroups in the
collection $cal(S)$. Our object, roughly speaking, is to compare this set of
induced characters of $G$ with the set of all characters of $G$. Many
significant results can be obtained from these considerations.

We shall assume familiarity with the results of § @sec:tensor-products on tensor
products. We shall also make use of some elementary facts on algebraic integers
and cyclotomic fields. As in Chapter @ch:algebraic-number-theory, we use
$op("alg. int."){E}$ to denote the ring of all algebraic integers in an
extension field $E$ of the rational field $Q$. For $epsilon$ a root of unity, we
showed in § @sec:cyclotomic-fields that
$op("alg. int."){Q(epsilon)} = Z[epsilon]$, but we do not need this relatively
deep result here and shall use instead the trivial observation that every
element of $Z[epsilon]$ is an algebraic integer. From Chapter
@ch:semi-simple-rings-and-group-algebras, we shall use the results of §
@sec:theorems-of-burnside-frobenius-and-schur. In the application to splitting
fields in § @sec:applications, familiarity with parts of §
@sec:extension-of-the-ground-field will be essential.

Let us recall briefly some of the properties of the induction process; the
details have been worked out in § @ss:induced-modules, and we shall not repeat
them here. Let $H$ be a subgroup of $G$, and let
#source(278)
$ G = g_1 H union dots union g_n H, quad n = [G:H], $
be the decomposition of $G$ into left cosets with respect to $H$. If the
$K H$-module $M$ affords a matrix representation $bold(M)$, we extend the domain
of definition of $bold(M)$ to $G$ by letting $bold(M)$ vanish outside $H$.
Specifically we set
$
  dot(bold(M))(y) = cases(bold(M)(y) quad y in H, 0 quad y in.not H).
$
Then relative to a suitable basis, $M^G$ affords a matrix representation
$bold(M)^G$ given by
$
  bold(M)^G lr((x)) =
  (dot(bold(M))(g_j^(-1) x g_i))_(1 <= i,j <= n), quad x in G.
$<eq:induced-character-matrix>
The induced character $mu^G$ obtained from this satisfies
$ mu^G lr((x)) = sum_(i=1)^n dot(mu)(g_i^(-1) x g_i), quad x in G, $
where $dot(mu)$ coincides with $mu$ on $H$ and vanishes outside $H$. Since
$ dot(mu)(h^(-1) y h) = dot(mu)(y), quad h in H, y in G, $
we deduce that
$
  mu^G lr((x)) = frac(1, [H:1]) sum_(t in G) dot(mu)(t^(-1) x t),
  quad x in G.
$<eq:induced-character-class-function>

It will be convenient to use the above formula under slightly more general
circumstances. We had called (§ @sec:introduction-group-characters) a map
$theta: G -> K$ a _class function_ if
#idx("Class function")
$ theta(t^(-1) g t) = theta(g), quad g,t in G. $
Since class functions can be added and multiplied, it is clear that the set
$cf(G)$ of all class functions on $G$ forms an algebra over $K$ of dimension
equal to $s$, the number of conjugate classes in $G$. We have seen that
$ cf(G) = K zeta^((1)) ⊕ dots ⊕ K zeta^((s)) $
where $zeta^((1)), dots, zeta^((s))$ are the characters of the non-isomorphic
irreducible $K G$-modules. Formula @eq:induced-character-class-function then
provides a method for obtaining from each $mu in cf(H)$ an induced class
function $mu^G in cf(G)$.

In the following, we shall prove a number of basic results on induced characters
and induced modules. Since the character of a module determines the module up to
isomorphism (because $K$ has
#source(279)
characteristic $0$), it is clear that each result on characters will imply the
corresponding result for modules, and vice versa. Nevertheless, we feel it will
be instructive to give two separate proofs of some results, one by using
@eq:induced-character-class-function, the other by use of Definition
@eq:induced-character-module.

#idx(
  "Induction, transitivity of",
  target: [@th:transitivity-of-character-induction],
)
#idx(
  "Transitivity of induction",
  target: [@th:transitivity-of-character-induction],
)
#theorem(title: [Transitivity of Induction])[
  Let $E subset H subset G$ be groups, and $M$ a $K E$-module affording the
  character $mu$. Then
  #enum(numbering: "(i)", [$(mu^H)^G = mu^G$.], [$(M^H)^G ≅ M^G$.])
]<th:transitivity-of-character-induction>

#proof[
  #enum(
    numbering: "(i)",
    [
      Let $dot(mu)$ coincide with $mu$ on $E$ and vanish on all other elements
      of $G$. If we set $lambda = mu^H$, we have
      $ lambda(h) = [E:1]^(-1) sum_(t in H) dot(mu)(t^(-1) h t), quad h in H. $
      Let $dot(lambda)$ coincide with $lambda$ on $H$ and vanish outside $H$.
      Then we claim that
      $
        dot(lambda)(g) = [E:1]^(-1) sum_(t in H)
        dot(mu)(t^(-1) g t), quad g in G.
      $
      This is clear for $g in H$, and also holds when $g in.not H$ because then
      both sides vanish.

      By @eq:induced-character-class-function we have, for $g in G$,
      $ lambda^G lr((g)) = [H:1]^(-1) sum_(x in G) dot(lambda)(x^(-1) g x), $
      and therefore
      $
        lambda^G lr((g))
        = [H:1]^(-1) [E:1]^(-1)
        sum_(x in G) sum_(t in H) dot(mu)(t^(-1) x^(-1) g x t).
      $
      For fixed $t in H$, let $y = x t$; as $x$ ranges over all elements of $G$,
      so does $y$. Therefore for $g in G$ we have
      $
        lambda^G lr((g))
        &= [H:1]^(-1) [E:1]^(-1)
        sum_(y in G) sum_(t in H) dot(mu)(y^(-1) g y) \
        &= [E:1]^(-1) sum_(y in G) dot(mu)(y^(-1) g y) = mu^G lr((g)).
      $

      This proves the theorem.

    ],
    [
      We must show that
      $ K G⊗_(K H) (K H⊗_(K E) M) ≅ K G⊗_(K E) M $
      But this follows at once from the associativity of the tensor product
      together with Theorem @th:tensor-regular-module.
    ],
  )
]

We turn next to a consideration of product modules. Let $M$
#source(280)
and $N$ be $K G$-modules with characters $mu$, $nu$, respectively. We may form
the product module $M⊗_K N$ which is a vector space over $K$ of dimension
$(M:K)(N:K)$, and upon which the elements of $G$ act according to the rule
$ g lr((sum m_i⊗n_i)) = sum g m_i⊗g n_i, quad g in G. $
As we have seen (§ @sec:introduction-group-characters), the character $tau$ of
$M⊗_K N$ is just $mu nu$; that is,
$ tau(g) = mu(g) nu(g), quad g in G. $

A basic result due to Frobenius relates the processes of induction and product
formation, as follows.

#theorem[
  Let $H$ be a subgroup of $G$, $M$ a $K H$-module with character $mu$, and $N$
  a $K G$-module with character $nu$. Then
  #enum(
    numbering: "(i)",
    [$mu^G nu = {mu(nu|H)}^G$, where $nu|H$ denotes the restriction of $nu$ to
      $H$.],
    [$M^G⊗_K N ≅ (M⊗_K N)^G$ as $K G$-modules, where on the right $N$ is viewed
      as the $K H$-module obtained by restriction of the operator domain.],
  )
]<th:induction-tensor-product>

_Remark._ As mentioned before, (i) and (ii) are equivalent statements, but we
shall give proofs of each. Furthermore, we note that since (i) holds for
characters, it also holds for $mu in cf(H)$, $nu in cf(G)$.

#proof[
  #enum(
    numbering: "(i)",
    [
      Set $nu_1 = nu|H$, and define $dot(mu)$ and $dot(nu)_1$ by making them
      vanish outside $H$. Then we have
      $ (mu nu_1)^dot.op = dot(mu) nu $
      since both sides vanish outside $H$ and coincide on $H$. Therefore for
      each $g in G$,
      $
        (mu nu_1)^G lr((g))
        = [H:1]^(-1) sum_(x in G) dot(mu)(x^(-1) g x) nu(x^(-1) g x).
      $
      But $nu$ is a class function on $G$, and so the above becomes
      $
        (mu nu_1)^G lr((g))
        = nu(g) [H:1]^(-1) sum_(x in G) dot(mu)(x^(-1) g x)
        = nu(g) mu^G lr((g))
      $
      which proves (i).

    ],
    [
      The proof of the second conclusion of the theorem is somewhat more
      difficult. We wish to show that
      $ (K G⊗_(K H) M)⊗_K N ≅ K G⊗_(K H) (M⊗_K N). $
      [This does not follow from the associativity of the tensor product!
      #source(281)
      To apply Theorem @th:tensor-associativity, we would have to view $M⊗_K N$
      as a left $K H$-module by letting $K H$ act only on the elements of $M$,
      whereas in the above formula $M⊗_K N$ is made into a left $K H$-module by
      defining
      $ h(m⊗n) = h m⊗h n, quad h in H, m in M, n in N, $
      and extending the definition by linearity.] Both $(K G⊗M)⊗N$ and
      $K G⊗(M⊗N)$ have $K$-dimension $[G:H](M:K)(N:K)$, so that any
      $K$-homomorphism of one onto the other must be a $K$-isomorphism.

      Let us regard all $K$-modules as two-sided, and let us omit the subscripts
      $K H$ and $K$ under the $⊗$, since it will be clear from the context which
      is meant.

      For each $g in G$, the map
      $ M times N -> (K G⊗M)⊗N $
      defined by
      $ (m,n) mapsto (g⊗m)⊗g n $
      is a balanced map of $K$-modules, and thus there exists a $K$-homomorphism
      $ phi_g: M⊗N -> (K G⊗M)⊗N $
      for which
      $ phi_g lr((m⊗n)) = (g⊗m)⊗g n. $
      Next we define a map
      $ K G times (M⊗N) -> (K G⊗M)⊗N $
      by means of
      $ (sum_(x in G) alpha_x x, u) mapsto sum_(x in G) alpha_x phi_x lr((u)), $
      where the $alpha$'s are in $K$, and $u in M⊗N$. To verify that this is a
      balanced map of $K H$-modules, it suffices to check that for each
      $x in G$, $h in H$, and $m⊗n in M⊗N$, the pairs
      $ (x h,m⊗n) quad "and" quad (x,h(m⊗n)) $
      have the same image. The image of the former pair is
      $ phi_(x h) lr((m⊗n)) = (x h⊗m)⊗x h n $
      whereas the image of the latter pair is
      $ phi_x lr((h(m⊗n))) = phi_x lr((h m⊗h n)) = (x⊗h m)⊗x(h n). $
      #source(282)
      These images coincide because
      $ x h⊗m = x⊗h m $
      in $K G⊗_(K H) M$.

      We may now conclude that there exists a $K$-homomorphism
      $ theta: K G⊗_(K H) (M⊗N) -> (K G⊗_(K H) M)⊗N $
      given by
      $ g⊗(m⊗n) mapsto (g⊗m)⊗g n. $
      Since the elements ${(g⊗m)⊗g n: g in G, m in M, n in N}$ contain a
      $K$-basis for $(K G⊗M)⊗N$, the map is onto and thus is a $K$-isomorphism.

      Finally, we shall show that $theta$ is a $K G$-isomorphism, and for this
      it is enough to verify that for $x in G$ we have
      $ theta(x g⊗(m⊗n)) = x{(g⊗m)⊗g n}, $
      The left-hand side is $(x g⊗m)⊗(x g)n$; the right is (by the way in which
      a product module is defined)
      $ {x(g⊗m)}⊗x(g n) = (x g⊗m)⊗(x g)n. $
      This completes the proof.
    ],
  )
]

As in Exercise @exc:coordinate-function-expansion, we define an inner product
$(theta,eta)$ of two functions $theta,eta in cf(G)$ by means of
$ (theta,eta) = frac(1, [G:1]) sum_(x in G) theta(x) overline(eta(x)). $
in which, as usual, the bar denotes complex conjugate. Then
$ (zeta^((i)),zeta^((j))) = delta_(i j), quad 1 <= i,j <= s, $
by @eq:complex-character-row-orthogonality, and
$
  (sum_i a_i zeta^((i)), sum_j b_j zeta^((j)))
  = sum_i a_i overline(b_i).
$<eq:character-inner-product-coefficients>

In particular, we have

#claim[
  Let $zeta^((i))$ be the character of the irreducible $K G$-module $Z_i$, and
  let $mu$ be the character of an arbitrary $K G$-module $M$. Then the inner
  product $(mu,zeta^((i)))$ is equal to the number of composition factors of $M$
  which are isomorphic to $Z_i$.
]<prop:character-inner-product-multiplicity>

We shall often say that $(mu,zeta^((i)))$ is the “multiplicity with which $M$
contains $Z_i$” (or the “multiplicity with which $mu$ contains $zeta^((i))$”).

Possibly the most often used result on induced characters is the following:

#source(283)
#idx(
  "Frobenius reciprocity theorem",
  target: [@th:frobenius-character-reciprocity],
)
#theorem(title: [Frobenius Reciprocity Theorem])[
  Let $H$ be a subgroup of $G$, and let $zeta in cf(G)$, $phi in cf(H)$. Then
  $ (phi,zeta|H) = (phi^G,zeta). $<eq:frobenius-character-reciprocity>
  In particular, if $zeta$ and $phi$ are characters of irreducible $K G$- and
  $K H$-modules, respectively, the multiplicity of $phi$ in $zeta|H$ is the same
  as the multiplicity of $zeta$ in $phi^G$. In other words, if ${zeta^((i))}$
  are characters of irreducible $K G$-modules and ${phi^((j))}$ those of
  irreducible $K H$-modules, then
  $ zeta^((i))|H = sum_j a_(i j) phi^((j)), quad a_(i j) in Z, $
  is equivalent to
  $ phi^((j) G) = sum_i a_(i j) zeta^((i)). $
]<th:frobenius-character-reciprocity>

#proof[
  We need only prove @eq:frobenius-character-reciprocity, since it implies the
  rest of the theorem. Define $dot(phi)$ to coincide with $phi$ on $H$ and
  vanish outside $H$. Then
  $
    (phi^G,zeta) & = [G:1]^(-1) sum_(g in G) phi^G lr((g)) overline(zeta(g)) \
                 & = [G:1]^(-1) [H:1]^(-1)
                   sum_(x,g in G) dot(phi)(x^(-1) g x)
                   overline(zeta(x^(-1) g x)).
  $
  For fixed $x in G$, as $g$ ranges over all elements of $G$, so does
  $x^(-1) g x$. Thus
  $
    (phi^G,zeta) & = [G:1]^(-1) [H:1]^(-1)
                   sum_(x in G) sum_(y in G) dot(phi)(y) overline(zeta(y)) \
                 & = [H:1]^(-1) sum_(y in G) dot(phi)(y) overline(zeta(y)) \
                 & = [H:1]^(-1) sum_(y in H) phi(y) overline((zeta|H)(y))
  $
  since $dot(phi)$ vanishes outside $H$. This proves the theorem.
]

An algebra-theoretic interpretation of the preceding theorem may be found in
Nakayama [@bib:Nakayama1938a]. The result also follows from Exercise
@exc:frobenius-reciprocity-homomorphisms.

In order to familiarize the reader with the manner in which these theorems are
used, as well as to derive results which will be needed later, we shall give a
few immediate applications of Theorems @th:transitivity-of-character-induction
and @th:frobenius-character-reciprocity.

#source(284)
A character of $G$ shall mean here the character afforded by some $K G$-module.
If the character $mu$ is afforded by the module $M$, the dimension $(M:K)$ is
called the _degree_ of $mu$. Characters of degree $1$ are usually referred to as
_linear characters_ or _one-dimensional characters_.
#idx("Characters, generalized", "linear")
#idx("Characters, generalized", "one-dimensional")
#idx("Linear character")
#idx("One-dimensional characters")
The character of the $1$-representation of $G$ we denote by $1_G$ in this
discussion.

We have seen that the set of characters of $G$ is closed under addition and
multiplication. It is often convenient to consider also the difference of two
characters, which we call a _generalized character_. Thus the set of
#idx("Characters, generalized")
#idx("Ring of generalized characters")
generalized characters of $G$ is precisely
$ char(G) = Z zeta^((1)) ⊕ dots ⊕ Z zeta^((s)), $
where $Z$ is the ring of rational integers. Obviously $char(G)$ is a subring of
$cf(G)$.

In order to simplify the following discussion, let $T(G)$ denote the set of all
linear combinations (with coefficients from $Z$) of characters of $G$ induced
from $1$-characters of cyclic subgroups of $G$. We now show

#claim[
  Let $H$ be a cyclic group, and define the class function $f_H: H -> Z$ by
  means of
  $
    f_H lr((x)) = cases(
      [H:1] quad "if" x "generates" H,
      0 quad "otherwise".
    )
  $<eq:cyclic-generator-class-function>
  Then we have $f_H in T(H)$.
]<prop:cyclic-generator-trivial-induction>

#proof[
  When $H = {1}$, we see that $f_H$ is just the $1$-character and hence lies in
  $T(H)$. We now use induction on the order of $H$, supposing the result
  established for proper subgroups of $H$. We show first that
  $ sum_(E subset H) (f_E)^H = [H:1] 1_H $<eq:cyclic-subgroup-induction-sum>
  where $E$ ranges over all subgroups of $H$. For each $x in H$ we have
  $ sum_E (f_E)^H lr((x)) = sum_E [E:1]^(-1) [H:1] dot(f)_E lr((x)). $
  However $dot(f)_E lr((x)) = 0$ except when $E$ is the subgroup generated by
  $x$, and for that one subgroup we have $dot(f)_E lr((x)) = [E:1]$. Therefore
  $ sum_E (f_E)^H lr((x)) = [H:1] quad "for all" x in H, $
  #source(285)
  which proves @eq:cyclic-subgroup-induction-sum.

  To complete the proof of @prop:cyclic-generator-trivial-induction, we may now
  write
  $ f_H = [H:1] 1_H - sum'_E (f_E)^H, $
  where $E$ now ranges over all proper subgroups of $H$. For each such $E$, we
  know by the induction hypothesis that $f_E in T(E)$, and therefore [by Theorem
  @th:transitivity-of-character-induction] $(f_E)^H in T(H)$. The above equation
  then implies that also $f_H in T(H)$, and so we are finished.
]

We shall make use of this theorem in the next section, but we leave it now to
take up a more difficult result of the same general nature, due to Blichfeldt
[@bib:Blichfeldt1905]. The proof given is due to Brauer [@bib:Brauer1947c].

#theorem[
  Let $p$ be a prime, and let $H = [a] times B$ be the direct product of a
  cyclic group $[a]$, whose order is relatively prime to $p$, and a $p$-group
  $B$. Let $theta$ be the character of an irreducible $K H$-module. Then there
  exists a subgroup $B_0 subset B$ and a linear character $phi_0$ of
  $[a] times B_0$ such that $theta = phi_0^H$.
]<th:elementary-group-character-linear-induction>

#proof[
  From Exercise @exc:direct-product-irreducibles-tensor, we know that the
  irreducible $K H$-module whose character is $theta$ must be of the form $M⊗N$,
  where $M$ is an irreducible $K[a]$-module, $N$ an irreducible $K B$-module,
  and the action of $H$ given by
  $ (a^r b)(m⊗n) = a^r m⊗b n. $
  Thus there exist irreducible characters $theta_1$ of $[a]$, $theta_2$ of $B$,
  such that
  $ theta(a^r b) = theta_1 lr((a^r)) theta_2 lr((b)), quad r in Z, b in B. $
  But $[a]$ is an abelian group, so each irreducible $K[a]$-module is
  one-dimensional, and thus $theta_1$ is a linear character. If $deg theta$
  denotes the degree of the character $theta$, it follows that
  $deg theta = deg theta_2$. Moreover, we know that $deg theta_2 divides [B:1]$
  by Theorem @th:irreducible-degree-divides-group-order, and so
  $deg theta = p^n$ for some non-negative integer $n$.

  We now proceed to prove the theorem by using induction on $n$. When $n = 0$,
  we see that $theta$ is already a linear character, and so we may take
  $B_0 = B$ and $phi_0 = theta$. Suppose the result has been established for
  irreducible characters of degree $p^nu$, where $nu <= n - 1$, and let
  $deg theta = p^n$. Let $lambda$ be any linear character on $H$. Then of course
  $lambda$ is an irreducible character of $H$, and the multiplicity $m$ with
  which $lambda$ occurs when we express the character $theta overline(theta)$ of
  $H$ as a sum of irreducible characters, is given by the inner product
  $(theta overline(theta),lambda)$. Using the definition of inner products, we
  find readily that
  #source(286)
  $ (theta overline(theta),lambda) = (theta,theta lambda), $
  and so $m$ is also the multiplicity with which $theta$ occurs when we express
  the character $theta lambda$ as a sum of irreducible characters. However,
  $theta$ is irreducible and $deg theta = deg theta lambda$, so that $m = 1$ if
  $theta = theta lambda$, and $m = 0$ if $theta != theta lambda$.

  Let $Lambda$ be the set of all linear characters $lambda$ on $H$ such that
  $theta lambda = theta$. Then $Lambda$ is a multiplicative group, and we have
  $ theta overline(theta) = sum_(lambda in Lambda) lambda + sum_i psi_i $
  where the ${psi_i}$ are non-linear irreducible characters on $H$. By the
  discussion at the beginning of this proof, we deduce that
  $p divides deg psi_i$ for each $i$; also
  $p divides deg theta overline(theta) = (deg theta)(deg overline(theta))$, and
  consequently the above equality implies that $p divides [Lambda:1]$. Hence
  $Lambda$ contains an element $lambda_1$ of order $p$. Then $lambda_1 != 1_H$,
  and $lambda_1^p = 1_H$. It follows readily that
  $ H_1 = {h in H: lambda_1 lr((h)) = 1} $
  is a normal subgroup of $H$ for which $[H:H_1] = p$. Since
  $p divides.not "order of" [a]$ and ${lambda_1 lr((a))}^p = 1$, we deduce that
  $lambda_1 lr((a)) = 1$, and thus $a in H_1$. Therefore (see Exercise
  @exc:coprime-direct-product-subgroups)
  $ H_1 = [a] times B_1 $
  for some subgroup $B_1 subset B$.

  Now we note that $lambda_1|H_1 = 1$. On the other hand,
  $
    (theta overline(theta))|H_1
    = sum_(lambda in Lambda) (lambda|H_1) + sum_i (psi_i|H_1),
  $
  and in the first sum $1|H_1$ also occurs. Thus the $1$-representation of $H_1$
  occurs in $(theta overline(theta))|H_1$ with multiplicity at least $2$, and so
  $ (theta|H_1,theta|H_1) >= 2, $
  which implies that $theta|H_1$ is the character of a reducible representation.

  Let $phi$ be an irreducible character of $H_1$ which occurs with multiplicity
  at least $1$ in $theta|H_1$. Then $deg phi < deg theta$ since $theta|H_1$ is
  reducible. By the Frobenius reciprocity theorem
  @th:frobenius-character-reciprocity, we have
  $ (theta|H_1,phi) = (theta,phi^H) $
  so that $theta$ occurs in $phi^H$ with non-zero multiplicity. Therefore
  #source(287)
  $ deg theta <= deg phi^H = [H:H_1] deg phi = p deg phi. $

  Since we already know that $deg phi < deg theta$, and that both degrees are
  powers of $p$, we may conclude that $deg phi^H = deg theta$, and thus that
  $phi^H = theta$.

  Now we observe that $phi$ is an irreducible character on $H_1$ of degree
  $p^nu$, where $nu < n$. By the induction hypothesis, we deduce the existence
  of a subgroup $B_0 subset B_1$ and a linear character $phi_0$ on
  $[a] times B_0$ such that $phi$ is the character induced from $phi_0$. The
  transitivity of induction [Theorem @th:transitivity-of-character-induction]
  then implies that $theta = phi_0^H$ and completes the proof.
]

As we shall see in § @sec:applications-induced-representations, the above
theorem is a special case of a much more general result which states that every
irreducible character of a nilpotent group $G$ is induced from a linear
character of some subgroup of $G$. Since the group $[a] times B$ considered in
Theorem @th:elementary-group-character-linear-induction is nilpotent, and since
each subgroup thereof is of the form $[a^l] times B_0$ for some $l$ and some
subgroup $B_0$ of $B$, it is an easy task to deduce the conclusion of Theorem
@th:elementary-group-character-linear-induction from the more general Theorem
@th:nilpotent-irreducible-character-linear-induction.

As a final application, we shall give a method due to Brauer and Suzuki (Suzuki
[@bib:Suzuki1955]) for constructing _irreducible_ characters of $G$ once one
knows some irreducible characters of a subgroup of $G$, provided that certain
hypotheses are fulfilled. The importance of this method of “exceptional
characters,” as they are called, stems from the fact that they
#idx("Characters, exceptional")
#idx("Exceptional characters")
are indeed irreducible and hence yield information about the character table of
$G$.

Let $S$ be a subset of the finite group $G$ containing $1$. For $s in S$ and
$x in G$, we set $s^x = x^(-1) s x$, and then define
$ S^x = {s^x: s in S}. $
If we write
$ H = {x in G: S^x = S}, $
then $H$ is a subgroup of $G$. We assume now that $S subset H$, a hypothesis
which is satisfied when $S$ is a subgroup of $G$ but which might fail to hold
otherwise. Assume further that
$ S inter S^x = {1} quad "for" x in G - H, $<eq:exceptional-character-subset>
where $G - H$ denotes the set of elements in $G$ which are not in $H$.

#lemma[
  If $alpha in char(H)$ vanishes outside $S$, then $alpha^G$ and
  #source(288)
  $alpha$ coincide on $S - {1}$. If furthermore $alpha(1) = 0$, and if
  $beta in char(H)$ also vanishes outside $S$, we have
  $ (alpha,beta) = (alpha^G,beta^G). $
]<lem:exceptional-character-induction-isometry>

#proof[
  Let $dot(alpha)$ coincide with $alpha$ on $H$ and vanish outside $H$. Then for
  $x in G$ we have
  $ alpha^G lr((x)) = [H:1]^(-1) sum_(t in G) dot(alpha)(t^(-1) x t). $

  Now let $x in S - {1}$. If $t in G - H$, then $S inter S^t = {1}$, and so
  $t^(-1) x t in.not S$; that is, $dot(alpha)(t^(-1) x t) = 0$. On the other
  hand, for $t in H$ we have
  $ dot(alpha)(t^(-1) x t) = alpha(t^(-1) x t) = alpha(x). $
  This shows that
  $ alpha^G lr((x)) = alpha(x), quad x in S - {1}. $

  For the second part of the lemma, assume that $alpha(1) = 0$. The number of
  distinct conjugates $S^x$ of $S$ is exactly $[G:H]$, and each pair has only
  the identity element in common, by @eq:exceptional-character-subset. Now we
  have
  $
    (alpha^G,beta^G) = [G:1]^(-1) sum_(x != 1) alpha^G lr((x))
    overline(beta^G lr((x))),
  $
  and furthermore $alpha^G lr((x)) = 0$ unless $x$ is conjugate to some element
  of $S$. Since $alpha^G$ and $beta^G$ are class functions, it follows that
  $
    (alpha^G,beta^G)
    &= [G:1]^(-1) [G:H] sum_(x in S) alpha(x) overline(beta(x)) \
    &= [H:1]^(-1) sum_(x in H) alpha(x) overline(beta(x)) = (alpha,beta),
  $
  using here the fact that $alpha$ vanishes on $H - S$. This completes the
  proof.
]

#theorem(title: [Brauer, Suzuki [@bib:Suzuki1955]])[
  Keeping the above notation, we let $lambda_1, dots, lambda_n$ be a set of
  distinct irreducible characters of $H$ vanishing outside $S$, such that
  $lambda_1 lr((1)) = dots = lambda_n lr((1))$ and $n >= 2$. Then there exists
  an $epsilon = ±1$, and distinct irreducible characters $zeta_1, dots,
  zeta_n$ of $G$, such that
  $
    lambda_i^G - lambda_j^G = epsilon(zeta_i - zeta_j),
    quad 1 <= i,j <= n.
  $
]<th:brauer-suzuki-exceptional-characters>

#proof[
  Set $alpha = lambda_1 - lambda_2 in char(H)$, so that $alpha$ satisfies the
  hypotheses of the preceding lemma, and $alpha(1) = 0$. Therefore
  $ (alpha,alpha) = (alpha^G,alpha^G). $
  #source(289)
  But by @eq:character-inner-product-coefficients, $alpha = lambda_1 -
  lambda_2$ implies that $(alpha,alpha) = 2$, and therefore
  $ alpha^G = ±zeta_1 ± zeta_2 $
  for some irreducible characters $zeta_1,zeta_2$ of $G$. (Here $zeta_1$ is just
  some irreducible character, not necessarily the $1$-character.) Because
  $alpha^G lr((1)) = 0$, it follows that the signs do not agree, and so
  $ alpha^G = zeta_1 - zeta_2, quad "say". $
  The relations
  $
    (lambda_1 - lambda_3,lambda_1 - lambda_2) = 1, quad
    (lambda_1 - lambda_3,lambda_1 - lambda_3) = 2
  $
  now imply that either
  $ (lambda_1 - lambda_3)^G = zeta_1 - zeta_3 $
  or
  $ (lambda_1 - lambda_3)^G = zeta_3 - zeta_2 $
  for some irreducible character $zeta_3$. If the former alternative holds, we
  conclude readily that
  $ (lambda_1 - lambda_j)^G = zeta_1 - zeta_j, quad j = 2,dots,n, $
  for suitable irreducible characters ${zeta_j}$, and in this case we may choose
  $epsilon = +1$. If the latter alternative holds, the result is valid with
  $epsilon = -1$. This proves the theorem.
]

This theorem has been generalized by Feit [@bib:Feit1960a] as follows:

Keeping the notation preceding Lemma
@lem:exceptional-character-induction-isometry, let
${lambda_(i s): s = 1,dots,n_i; i = 1,dots,k}$ be a collection of distinct
irreducible characters of $H$ vanishing outside $S$, so indexed that all
characters with the same first index have the same degree, and such that
$ lambda_(i s) lr((1)) = u_i lambda_(1 1) lr((1)), $
where $u_1, dots, u_k$ are integers such that
$ 1 = u_1 < u_2 < dots < u_k. $
Suppose $n_1 >= 2$ and that
$ sum_(i=1)^(m-1) n_i u_i^2 > 2 u_m, quad 2 <= m <= k. $
Then there exists a sign $epsilon = ±1$ and distinct irreducible characters
${zeta_(i j)}$ of $G$ such that for each set of rational integers ${a_(i j)}$
satisfying $sum_(i,j) a_(i j) lambda_(i j) lr((1)) = 0$, we have
#source(290)
$ sum_(i,j) a_(i j) lambda_(i j)^G = epsilon sum_(i,j) a_(i j) zeta_(i j). $
The characters ${zeta_(i j)}$ are called the _exceptional characters_ associated
with the set ${lambda_(i j)}$.

For further results on exceptional characters, see Feit and Thompson
[@bib:Feit1960d].

#heading(level: 3, numbering: none, outlined: false)[Exercises]

#exercise[
  Let $H$ be a subgroup of $G$. For each irreducible character $psi$ of $H$,
  express $psi^G$ in terms of irreducible characters of $G$, in each of the
  following cases:
  #enum(
    numbering: "(a)",
    [$H = S_2$, $G = S_3$],
    [$H = S_3$, $G = S_4$],
    [$H = {(1),(12)(34),(13)(24),(14)(23)}$, $G = A_4$],
    [$G =$ dihedral group of order $2 p$, $p$ prime, $H =$ cyclic subgroup of
      order $p$.],
  )
]<exc:small-group-induced-characters>

#exercise[
  For $lambda,mu,nu in cf(G)$, prove that
  $(lambda,mu nu) = (lambda overline(mu),nu)$.
]<exc:character-inner-product-product>

#exercise[
  Let $g = [G:1]$, $omega =$ primitive $g$th root of $1$ over $Q$, and let
  $sigma$ be any automorphism of $Q(omega)$ over $Q$. If $zeta$ is any
  irreducible character of $G$, define $zeta^sigma$ on $G$ by
  $ zeta^sigma lr((x)) = {zeta(x)}^sigma, quad x in G. $
  Show that the map $zeta -> zeta^sigma$ permutes the irreducible characters of
  $G$. Which characters are fixed under all such permutations?
]<exc:galois-action-irreducible-characters>

#exercise[
  Let ${zeta^((1)), dots, zeta^((s))}$ be a full set of irreducible complex
  characters of $G$, and let $lambda in cf(G)$. Prove that $lambda in char(G)$
  if and only if $(lambda,zeta^((i))) in Z$ for all $i$. Further, show that
  $lambda$ is a character of $G$ if and only if $(lambda,zeta^((i)))$ is a
  non-negative rational integer for each $i$.
]<exc:generalized-character-inner-product-criterion>

#exercise[
  Let $H$ be a subgroup of $G$, and set $H_1 = g^(-1) H g$. For
  $theta in cf(H)$, define $theta_1 in cf(H_1)$ by means of
  $ theta_1 lr((x)) = theta(g x g^(-1)), quad x in H_1. $
  Prove that $theta^G = theta_1^G$. If $theta in char(H)$, prove that
  $theta_1 in char(H_1)$.
]<exc:conjugate-subgroup-induced-character>

#exercise[
  Let $H △ G$, and let ${g_1, dots, g_n}$ be a set of left coset representatives
  of $G$ modulo $H$. For $theta in char(H)$, define $theta_i in char(H)$ by
  $ theta_i lr((x)) = theta(g_i x g_i^(-1)), quad x in H. $
  We may refer to $theta_i$ as a $G$-conjugate of $theta$. Show that
  $ theta^G|H = theta_1 + dots + theta_n. $
  If $r$ is the number of distinct characters among $theta_1, dots, theta_n$,
  show that $r divides n$ and that each character among the ${theta_i}$ occurs
  $n/r$ times in the set ${theta_1, dots, theta_n}$. Thus
  #source(291)
  $ theta^G|H = (n/r)(theta_1 + dots + theta_r) $
  after renumbering the ${theta_i}$ if need be. (See §
  @sec:the-restriction-of-irreducible-modules-to-normal-subgroups.)
]<exc:normal-subgroup-induced-character-restriction>

#exercise[
  Let $H △ G$ and let $theta$ be an irreducible character on $G$. Then there
  exists an irreducible character $psi$ on $H$ such that $theta = psi^G$ if and
  only if $theta$ vanishes outside $H$, and $theta|H$ is a sum of _distinct_
  irreducible characters of $H$.
  #hint[@exc:irreducible-induction-normal-subgroup][
    #enum(
      numbering: "(i)",
      [Let $theta = 0$ outside $H$, and let $theta|H = psi_1 + dots + psi_r$
        where the ${psi_i}$ are distinct irreducible characters numbered so that
        $deg psi_1 <= deg psi_i$, $i >= 1$. Then $deg theta >= r deg psi_1$. But
        $psi_1^G$ contains $theta$, so $[G:H] deg psi_1 >= deg theta$. Finally,
        we find by computing $(theta,theta)$ that $[G:H] = r$. This shows that
        $psi_1^G = theta$, and shows incidentally that all the ${psi_i}$ have
        the same degree.],
      [Let $theta = psi^G$ where $psi$ is irreducible on $H$. Clearly
        $theta = 0$ outside $H$. By the Frobenius reciprocity theorem, $theta|H$
        contains $psi$ with multiplicity $1$. Now use Exercise
        @exc:normal-subgroup-induced-character-restriction.],
    )
  ]<hint:irreducible-induction-normal-subgroup>
]<exc:irreducible-induction-normal-subgroup>

#exercise[
  Let $H$ be an abelian subgroup of $G$, and let $zeta$ be an irreducible
  character of $G$. Then $deg zeta <= [G:H]$.
  #hint[@exc:irreducible-character-degree-abelian-index][
    Let $psi$ be any irreducible character of $H$ contained in $zeta|H$; then
    $deg psi = 1$. But $zeta$ is contained in $psi^G$, so
    $deg zeta <= deg psi^G = [G:H] deg psi$.
  ]<hint:irreducible-character-degree-abelian-index>
]<exc:irreducible-character-degree-abelian-index>

#exercise[
  A representation $T: G -> GL(M)$ is _faithful_ if $T$ is an isomorphism.
  #idx(
    "Faithful representation",
    target: [@exc:faithful-linear-character-cyclic],
  )
  The character $tau$ of this representation is also called _faithful_. Show
  that, if $tau$ is a faithful linear character of $G$, then $G$ is cyclic.
]<exc:faithful-linear-character-cyclic>
