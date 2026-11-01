#import "main-defs.typ": *
#import "statements.typ": *
#import "diagrams/07-46-tetrahedron-in-cube.typ": *

== Examples: The Tetrahedral and Octahedral Groups
<sec:examples-the-tetrahedral-and-octahedral-groups>

As a first illustration of the practical uses of induced representations, we
shall construct the irreducible representations in the field of complex numbers
of the group of rotations of the tetrahedron and the cube. In contrast with the
following section, the elaborate machinery of the last two sections is not
needed.
#idx(
  "Tetrahedral groups",
  target: [@sec:examples-the-tetrahedral-and-octahedral-groups],
)
#idx(
  "Octahedral groups",
  target: [@sec:examples-the-tetrahedral-and-octahedral-groups],
)

The groups we have chosen are finite subgroups of the rotation group $O_3^+$ in
three-dimensional Euclidean space, where $O_3^+$ may be defined algebraically as
the group of orthogonal transformations of determinant $+1$. These groups are
perhaps the main subject in Weyl's fascinating book on symmetry (Weyl
[@bib:Weyl1952]), and the complete list of finite subgroups of $O_3^+$ is as
follows:
#idx(
  "Finite subgroups of rotation group $O_3$"
    + " in three-dimensional Euclidean space",
)
#table(
  columns: 2,
  align: (right, left),
  stroke: none,
  $C_m$, [the cyclic group of order $m$, $m=1,2,dots$,],
  $D_m$, [the dihedral group of order $2 m$, $m=1,2,dots$,],
  $T$, [the tetrahedral group of order $12$,],
  $O$, [#source(342)the octahedral group of order $24$,],
  $I$, [the icosahedral group of order $60$.],
)
The irreducible representations of $C_m$ have already been determined in
Example~@exm:one-dimensional-representations of
§@sec:definitions-and-examples-of-representations; those of $D_m$ are given in
the next section as an application of some more general results. We shall give
here a sketch of the representations of $T$ and $O$, whereas the characters of
the icosahedral group, which is isomorphic to the alternating group $A_5$ of
order $60$, are worked out in Speiser [@bib:Speiser1937], for example.

#illustration(title: [The Tetrahedral Group])[
  We leave it to the reader to verify $T ≅ A_4$, the alternating group of order
  $12$. The characters of $T$ were already determined in
  Chapter~@ch:group-characters, and we shall add only a few remarks on the
  actual construction of the representations. We recall that the conjugate
  classes of $A_4$ are:
  #table(
    columns: 2,
    align: left,
    stroke: none,
    $frak(C)_1$, ${1}$,
    $frak(C)_2$, ${(12)(34),(13)(24),(14)(23)}$,
    $frak(C)_3$, ${(123),(214),(341),(432)}$,
    $frak(C)_4$, [${(132),(241),(314),(423)}$.],
  )
  #numbered-table(introduction: [The character table of $A_4$ is given by])[
    #table(
      columns: 5,
      align: center,
      stroke: none,
      table.header([], $frak(C)_1$, $frak(C)_2$, $frak(C)_3$, $frak(C)_4$),
      table.hline(start: 1),
      table.vline(x: 1, start: 1),
      $zeta^((1))$, $1$, $1$, $1$, $1$,
      $zeta^((2))$, $1$, $1$, $omega$, $omega^2$,
      $zeta^((3))$, $1$, $1$, $omega^2$, $omega$,
      $zeta^((4))$, $3$, $-1$, $0$, $0$,
    )
  ]<eq:tetrahedral-character-table>
  where $zeta^((1)),zeta^((2)),zeta^((3))$ are characters of the three
  one-dimensional representations of $T$. We indicate two ways to construct the
  representation $U_4$ whose character is $zeta^((4))$, although we shall not
  actually write down the matrices.

  Because of the geometrical interpretation of $T$, there is a one-to-one
  representation $U_4:T -> O_3^+$ of degree $3$. If we extend the base field to
  the field of complex numbers, then $U_4$ cannot split up as the direct sum of
  the one-dimensional representations previously obtained, since the group $T$
  is not abelian. Therefore $U_4$ must have an irreducible component of degree
  $2$ or $3$, and this component must be $U_4$ itself, otherwise we violate the
  formula for the sum of squares of the degrees of the irreducible
  representations. We conclude that #source(343)$U_4$ is absolutely irreducible,
  and it must be the representation whose character is $zeta^((4))$.

  The representation $U_4$ can also be given as an induced representation. Let
  $H$ be the subgroup of $T$ consisting of the identity element and the elements
  of order $2$. Let $S$ be the representation of $H$ such that
  $ S((12)(34))=-1, quad S((13)(24))=-1. $
  Then the induced monomial representation $S^T$ has degree $3$. Since none of
  the irreducible one-dimensional representations $(zeta^((i)))_H$, $i=1,2,3$,
  contains $S$, the Frobenius reciprocity theorem implies that $S^T$ cannot
  contain $zeta^((1)),zeta^((2))$, or $zeta^((3))$ as a component, and therefore
  is irreducible.
]<exm:tetrahedral-induced-representations>

#illustration(title: [The Group of Rotations of the Cube])[
  The octahedral group $O$ of order $24$ is isomorphic to the group of rotations
  of the cube, as is easily seen from the fact that the centroids of the six
  faces of a cube form the vertices of an octahedron. We shall use this
  geometrical description of the group $O$ as a basis for our calculation of the
  representations. It can be shown that the octahedral group is isomorphic to
  the symmetric group $S_4$, so the results in this section give another
  approach to the calculation of the character table of $S_4$ given in
  §@sec:simple-applications-of-the-orthogonality-relations.
  #idx(
    "Rotations of the cube, group of",
    target: [@exm:cube-rotation-representations],
  )
  #idx(
    "Group of rotations of the cube",
    target: [@exm:cube-rotation-representations],
  )

  $ #tetrahedron-in-cube() $<eq:tetrahedron-in-cube>

  In Figure~@eq:tetrahedron-in-cube, it is clear that the vertices ${1,2,3,4}$
  form the vertices of a regular tetrahedron; it follows that the subgroup of
  $O$ consisting of those rotations which permute the vertices ${1,2,3,4}$ is a
  subgroup $T$ of $O$ isomorphic to the tetrahedral group of the previous
  example. Since $T$ has order $12$, $[O:T]=2$, and $T △ O$. Our next step is to
  list the classes of $O$. We shall describe the #source(344)classes
  geometrically and merely give a representative of each class.
  #table(
    columns: 2,
    align: left,
    stroke: none,
    $frak(C)_1={1}$, [],
    $frak(C)_2={(12)(34)(56)(78)}$,
    [the elements of order $2$ each of which is obtained by rotating a face
      through an angle of $pi$;],

    $frak(C)_3={(123)(756)}$, [all elements of order $3$;],
    $frak(C)_4={(2817)(5364)}$, [all elements of order $4$;],
    $frak(C)_5={(28)(46)(37)(51)}$,
    [the rotations through an angle $pi$ about an axis which bisects each of two
      opposite edges. (An easy geometrical argument shows that the classes
      $frak(C)_2$ and $frak(C)_5$ are distinct.)],
  )
  Note that $frak(C)_1,frak(C)_2,frak(C)_3$ all have representatives in the
  subgroup $T$, whereas $frak(C)_4$ and $frak(C)_5$ do not.

  There are five irreducible representations altogether, and the sum of the
  squares of their degrees must equal $24$.

  Since $O slash T$ has order $2$, there are two one-dimensional
  representations, which we may identify with their characters $zeta^((1))$ and
  $zeta^((2))$, where $zeta^((1))$ is the 1-representation. The part of the
  character table involving $zeta^((1))$ and $zeta^((2))$ is given by
  #table(
    columns: 6,
    align: center,
    stroke: none,
    table.header(
      [], $frak(C)_1$, $frak(C)_2$, $frak(C)_3$, $frak(C)_4$, $frak(C)_5$
    ),
    table.hline(start: 1),
    table.vline(x: 1, start: 1),
    $zeta^((1))$, $1$, $1$, $1$, $1$, $1$,
    $zeta^((2))$, $1$, $1$, $1$, $-1$, $-1$,
  )
  where the $-1$'s occur since the representatives of $frak(C)_4$ and
  $frak(C)_5$ do not belong to $T$.

  As in Example~@exm:tetrahedral-induced-representations, $O$ has a one-to-one
  representation $U$ of degree $3$ by orthogonal transformations in Euclidean
  3-space. Since the restriction of $U$ to the subgroup $T$ is irreducible by
  Example~@exm:tetrahedral-induced-representations, $U$ is irreducible. Using
  the character table for $T$, we find for the character $zeta^((3))$ of $U$
  #table(
    columns: 6,
    align: center,
    stroke: none,
    table.header(
      [], $frak(C)_1$, $frak(C)_2$, $frak(C)_3$, $frak(C)_4$, $frak(C)_5$
    ),
    table.hline(start: 1),
    table.vline(x: 1, start: 1),
    $zeta^((3))$, $3$, $-1$, $0$, $1$, $-1$,
  )
  where the last two entries are obtained by observing that the representatives
  of those classes are represented (in suitable coordinate systems) by the
  matrices
  $
    mat(1, 0, 0; 0, 0, -1; 0, 1, 0) quad "and" quad
    mat(1, 0, 0; 0, -1, 0; 0, 0, -1),
  $
  respectively.

  #source(345)At this point we see by counting sums of squares that we must have
  a three-dimensional representation and a two-dimensional one left; in
  particular $zeta^((1))$ and $zeta^((2))$ are the only two one-dimensional
  representations. Let $F$ be the one-dimensional representation of the subgroup
  $T$ whose character is given by
  $ {1,1,omega,omega^2} $
  in Table~@eq:tetrahedral-character-table. The induced representation
  $ S=F^O $
  has degree $2$, and, from the Frobenius reciprocity theorem we see that
  neither $zeta^((1))$ nor $zeta^((2))$ is a component of $S$. Therefore $S$ is
  irreducible. The induced character $zeta^((4))$ of $S$ is given by
  $ zeta^((4)) lr((g))=chi(g)+chi(sigma g sigma^(-1)) $
  where $chi$ is the character of $F$, extended to $O$ by setting it equal to
  zero outside $T$ and where $sigma$ is some element not in $T$. An easy
  calculation, using Table~@eq:tetrahedral-character-table and the fact that
  $T △ O$, yields, for the values of $zeta^((4))$
  #table(
    columns: 6,
    align: center,
    stroke: none,
    table.header(
      [], $frak(C)_1$, $frak(C)_2$, $frak(C)_3$, $frak(C)_4$, $frak(C)_5$
    ),
    table.hline(start: 1),
    table.vline(x: 1, start: 1),
    $zeta^((4))$, $2$, $2$, $-1$, $0$, $0$,
  )
  Using the orthogonality relations on the columns of the character table, it is
  easily seen that the character of the remaining representation is given by
  #table(
    columns: 6,
    align: center,
    stroke: none,
    table.header(
      [], $frak(C)_1$, $frak(C)_2$, $frak(C)_3$, $frak(C)_4$, $frak(C)_5$
    ),
    table.hline(start: 1),
    table.vline(x: 1, start: 1),
    $zeta^((5))$, $3$, $-1$, $0$, $-1$, $1$,
  )
  Since $zeta^((5))=zeta^((2)) zeta^((3))$, it follows that the irreducible
  representation whose character is $zeta^((5))$ is given by $zeta^((2)) ⊗ U$.
  This completes our discussion of the examples. The reader will note that the
  theory of induced representations played a role only in combination with
  various other special devices, one of the most important being the observation
  in Example~@exm:cube-rotation-representations that the tensor product of two
  of the irreducible representations sometimes gives us a third one.
]<exm:cube-rotation-representations>
