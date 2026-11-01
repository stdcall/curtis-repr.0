#import "main-defs.typ": *
#import "statements.typ": *

== Burnside's Criterion for Solvable Groups
<sec:burnsides-criterion-for-solvable-groups>

We can now give our first deep application of the theory of group characters to
group theory. In the proof, we shall assume that $K$ is an algebraic number
field which is a splitting field for $G$, and shall use the notation and results
of the preceding section.

#theorem(title: [Burnside [@bib:Burnside1911]])[
  If $[G:1]=p^a q^b$ where $p$ and $q$ are distinct primes, then $G$ is
  solvable.
  #idx(
    "Burnside's criterion for solvable groups",
    target: [@th:burnside-two-prime-solvability],
  )
]<th:burnside-two-prime-solvability>
#idx(
  "Solvable groups, Burnside's criterion for",
  target: [@th:burnside-two-prime-solvability],
)
#proof[
  From §@sec:solvable-nilpotent we know that $G$ is solvable if either $a=0$ or
  $b=0$, and also that each abelian group is solvable. We shall use induction on
  the order of $G$, and need only prove that a non-abelian group $G$ of order
  $p^a q^b$, $a>0$, $b>0$, contains a proper normal subgroup $N != {1}$. Then
  both $N$ and $G slash N$ have orders of the form $p^a q^b$. Thus $N$ and
  $G slash N$ are solvable by the induction hypothesis, whence also $G$ is
  solvable.
  #enum(
    numbering: n => [Step #n.],
    [Let $H$ be a $p$-Sylow subgroup of $G$ (see §@sec:sylow). Since $H$ has a
      non-trivial center [Theorem~@th:p-group-center], we may choose an element
      $h != 1$ in the center of $H$. Then
      $ H subset C(h) = "centralizer of" h "in" G, $
      and so $p divides.not [G:C(h)]$. Therefore $[G:C(h)]$ is a power of $q$.
      If $[G:C(h)]=1$, then $h in C(G)="center of" G$, so $G$ has a non-trivial
      normal subgroup $C(G)$ in this case.],
    [We are left with the more difficult case where
      $ [G:C(h)]=q^d, quad d>0. $
      Keeping our earlier notation, we have from
      @eq:complex-character-column-orthogonality with $i=j=1$ [or from
      @eq:group-order-sum-square-degrees]
      #source(252)
      $ sum_(j=1)^s z_j^2 = [G:1] ≡ 0 (mod q). $
      But $z_1=1$, where $Z_1$ is the 1-representation, and thus
      $q divides.not z_j$ for at least one index $j>1$. For the remainder of the
      proof, we fix the subscript $i$ by letting $frak(C)_i$ denote the
      conjugate class to which $h$ belongs. Then $frak(C)_i$ contains $h_i$
      elements, where
      $ h_i=[G:C(h)]=q^d. $
      Since $z_j divides [G:1]$ for each $j$, and since $[G:1]=p^a q^b$,
      $q divides.not z_j$ implies that $(h_i,z_j)=1$.],
    [We now show that $zeta_i^((j)) != 0$ for at least one $j != 1$ such that
      $q divides.not z_j$. Suppose otherwise that $zeta_i^((j))=0$ whenever
      $j != 1$ and $q divides.not z_j$. Let $R=op("alg. int."){K}$. We have from
      @eq:complex-character-column-orthogonality,
      $
        0=sum_(n=1)^s zeta_1^((n)) zeta_i^((n))=1+sum_(j=2)^s z_j zeta_i^((j)).
      $
      But each term $z_j zeta_i^((j))$ ($j >= 2$) lies in $q R$ since either
      $q divides z_j$ or else $zeta_i^((j))=0$. This gives
      $ 0 ≡ 1 (mod q R), $
      which is impossible.],
    [We have shown that there is at least one index $j>1$ such that
      $q divides.not z_j$ and such that $zeta_i^((j)) != 0$. We have shown
      earlier in the preceding section that
      $ omega_i^((j))=frac(h_i zeta_i^((j)), z_j) in R. $
      Since $(z_j,h_i)=1$, this implies that $zeta_i^((j)) slash z_j in R$, and
      thus the norm
      $ N(zeta_i^((j)) slash z_j) $
      is a non-zero rational integer. By @cor:character-bound-scalar-matrix, we
      know that
      $ abs(zeta_i^((j)) slash z_j) <= 1, $
      with equality if and only if $bold(Z)_j lr((h))="scalar matrix"$. If
      $abs(zeta_i^((j)) slash z_j)<1$, the same inequality would hold for each
      algebraic conjugate of $zeta_i^((j)) slash z_j$ (see
      Exercise~@exc:roots-unity-sum-conjugates), and we would have (by
      §@ss:norm-algebraic-number)
      $ abs(N(zeta_i^((j)) slash z_j))<1, $
      which is impossible.

      We have therefore proved that $bold(Z)_j lr((h))="scalar matrix"$, and so
      the group
      #source(253)
      $ G_1={g in G: bold(Z)_j lr((g))="scalar matrix"} $
      is a normal subgroup of $G$ containing $1$ and $h$. We shall conclude from
      this that $G$ is not simple. For if $G$ is simple then $G_1=G$, and so we
      may set
      $ bold(Z)_j lr((g))=u(g) I, quad g in G, u(g) in K. $
      Then $u:G -> K$ is a one-dimensional representation distinct from $Z_1$
      (since $j != 1$), and thus $u$ induces a representation
      $ u:G slash G' -> K $
      where $G'$ is the commutator subgroup of $G$. Thus $G slash G'$ has two
      distinct one-dimensional representations, so that $G' != G$. However,
      $G' △ G$, and since we are assuming that $G$ is simple, we deduce that
      $G'={1}$. Therefore $G$ is abelian, contrary to our original hypothesis.
      This completes the proof of the theorem.],
  )
]

#heading(level: 3, numbering: none, outlined: false)[Exercise]

#exercise[
  If the number of elements in some conjugate class of $G$ is a positive power
  of a prime, then $G$ is not simple.
]<exc:prime-power-conjugacy-class-not-simple>
