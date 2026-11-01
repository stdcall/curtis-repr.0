#import "main-defs.typ": *
#import "statements.typ": *

== The Jordan-Zassenhaus Theorem <sec:the-jordan-zassenhaus-theorem>

Throughout this section, we shall let $A$ be a semi-simple algebra over $Q$ with
$(A:Q)$ finite. Let $G$ be a fixed $Z$-order in $A$ [see Definition
@def:order-in-finite-dimensional-algebra]; the reader may keep in mind the
example in which $G=Z H$, the group ring of a finite group $H$, which is a
$Z$-order in #source(573)$A=Q H$. #idx("G-module", "definition of")By a
_$G$-module_ we mean (as before) a left $G$-module having a finite $Z$-basis;
the number of elements in a $Z$-basis of the module is called the $Z$-rank of
the module. In §@sec:introduction-integral-representations we had agreed to call
two $G$-modules $M$ and $N$ $Z$-equivalent (notation: $M∼_Z N$) if $M≅N$ as
$G$-modules. On the other hand, we called them $Q$-equivalent $(M∼_Q N)$ if
$Q M≅Q N$ as $A$-modules.

#illustration(numbered: false)[
  Let $K$ be an algebraic number field, and set $A=K$, $G="alg. int."{K}$. Then
  $G$ is a $Z$-order in $A$. If $M$ and $N$ are non-zero $G$-ideals in $K$ (that
  is, non-zero $G$-modules contained in $K$), it follows at once from Chapter
  @ch:algebraic-number-theory that $M∼_Z N$ if and only if $M$ and $N$ are in
  the same ideal class. On the other hand, $M∼_Q N$ always holds since
  $Q M=Q N=K$.
]<exm:number-field-lattice-ideal-classes>

Returning to the general situation, let $L^*$ be a fixed $A$-module, and let
$sigma(L^*)$ be the set of all $G$-modules $L$ contained in $L^*$ such that
$Q L=L^*$. From §@sec:introduction-integral-representations we know that any
$G$-module $M$ for which $Q M≅L^*$ is in fact $G$-isomorphic to some $L$ in
$sigma(L^*)$.

In this section we shall prove the following result:

#theorem[
  (Jordan; Zassenhaus [@bib:Zassenhaus1938]). The set $sigma(L^*)$ splits into a
  finite number of classes under $Z$-equivalence.
]<th:jordan-zassenhaus-lattice-finiteness>
#idx(
  "Jordan-Zassenhaus theorem",
  target: [@th:jordan-zassenhaus-lattice-finiteness],
)

As is evident from the above example, the Jordan-Zassenhaus theorem is a
sweeping generalization of the theorem on the finiteness of the number of ideal
classes in an algebraic number field. In fact, the proof will make use of the
generalization of this already obtained in Theorem
@th:finite-ideal-class-number.
#idx(
  "Jordan-Zassenhaus theorem",
  "proof of",
  target: [@case:jordan-zassenhaus-division-component],
)

#case-list(
  numbering: "Step 1.",
  [#case[
    Let us begin with the special case in which $L^*$ is an irreducible
    $A$-module. Since $A$ is semi-simple, it is expressible as a direct sum of
    simple components. In that case, $L^*$ may be taken to be a minimal left
    ideal in some one of these simple components, say in $B$. The simple
    component $B$ may in turn be written as a full matrix algebra
    $ B=D_f, quad (D:Q)=n, $<eq:jordan-zassenhaus-simple-component>
    where $D$ is a skewfield of dimension $n$ over $Q$. Then
    $ (B:Q)=f^2 n, quad (L^*:Q)=f n. $
    <eq:jordan-zassenhaus-simple-dimensions>
    We may view $D$ as embedded in $A$; now define
    $ D_0=D∩G. $<eq:jordan-zassenhaus-division-order>
    Then $D_0$ is a $Z$-submodule of $G$ and hence has finite $Z$-rank. Further,
    #source(574)$ Q D_0=Q D∩Q G=D∩A=D, $
    so, in fact, $D_0$ has $Z$-rank $n$.

    Assume first that $f=1$, so that $D=L^*=B$. For each $X∈sigma(L^*)$, we have
    $Q X=L^*=D$, and thus $X$ is a $Z$-submodule of $D$ of $Z$-rank $n$.
    Furthermore,
    $ D_0 X⊂G X⊂X, $
    so that $X$ is a $D_0$-ideal in $D$ (see
    §@sec:norms-of-ideals-ideal-classes). When are two modules $X,X'$ in
    $sigma(L^*)$ $G$-isomorphic? Any $G$-isomorphism of $X$ onto $X'$ can be
    extended to an $A$-isomorphism of $Q X$ onto $Q X'$, and hence is given by a
    right multiplication by a non-zero element of $D$. Conversely, $X'=X b$,
    $b∈D$, $b≠0$, implies that $X'∼_Z X$. Therefore the number of classes into
    which $sigma(L^*)$ splits under $Z$-equivalence is at most the number of
    classes of $D_0$-ideals in $D$. By virtue of Theorem
    @th:finite-ideal-class-number, this number is finite. Hence our theorem is
    proved for the case $f=1$.
  ]<case:jordan-zassenhaus-division-component>],
  [#case[
    Assume now that $f>1$, and keep the notation of equations
    @eq:jordan-zassenhaus-simple-component–@eq:jordan-zassenhaus-division-order.
    Let ${e_(i j):1≤i,j≤f}$ be a full set of matrix units in $B$. These units
    form a $D$-basis for $B$, commute with all the elements of $D$, and satisfy
    $
      e_(i j)e_(k l)=delta_(j k)e_(i l), quad
      sum_(i=1)^f e_(i i)="identity element of" B.
    $
    <eq:jordan-zassenhaus-matrix-unit-identities>
    Since $L^*$ is any minimal left ideal in $B$, we may in fact choose
    $ L^*=e_(1 1)D⊕e_(2 1)D⊕…⊕e_(f 1)D. $
    <eq:jordan-zassenhaus-column-ideal>
    Let the element $l∈L^*$ be expressed as $sum e_(i 1)alpha_i$, ${alpha_i}∈D$,
    and define $theta_i:L^*->D$ by $theta_i lr((l))=alpha_i$, $1≤i≤f$. We shall
    use the linear functions ${theta_i}$ in a moment.

    Now suppose that $X∈sigma(L^*)$. Then $X$ is a $G$-module, and its $Z$-rank
    is given by
    $ (X:Z)=(Q X:Q)=(L^*:Q)=f n. $
    <eq:jordan-zassenhaus-lattice-rank>
    Define
    $ X_i=X∩(e_(1 1)D⊕…⊕e_(i 1)D). $
    <eq:jordan-zassenhaus-column-filtration>
    Then
    $ 0=X_0⊂X_1⊂…⊂X_f=X, $
    and if we set $phi_i=theta_i |_(X_i)$, the map $phi_i:X_i->D$ is a
    $Z$-homomorphism with kernel $X_(i-1)$. Therefore $X_i\/X_(i-1)$ is
    isomorphic (as additive group) #source(575)to some additive subgroup
    $psi_i lr((X))$ of $D$. An element $alpha∈D$ lies in $psi_i lr((X))$ if and
    only if there exists an element $x∈X$ of the form
    $
      x=alpha_1 e_(1 1)+…+alpha_(i-1)e_(i-1,1)+alpha e_(i 1), \
      alpha_1,…,alpha_(i-1)∈D.
    $
    <eq:jordan-zassenhaus-coordinate-image>
    Since $X_i$ is a finitely generated $Z$-module, so is $psi_i lr((X))$. Also
    $psi_i lr((X))$ lies in a vector space over $Q$, and hence is
    $Z$-torsion-free. Together, these show that $psi_i lr((X))$ has a finite
    $Z$-basis. We claim that in fact each $psi_i lr((X))$ is a $D_0$-ideal in
    $D$, where $D_0$ is given by @eq:jordan-zassenhaus-division-order. For let
    $alpha∈psi_i lr((X))$, and let @eq:jordan-zassenhaus-coordinate-image hold
    for some $x∈X$. If $r∈D_0$, we have
    $
      r x=(r alpha_1)e_(1 1)+…+(r alpha_(i-1))e_(i-1,1)
      +(r alpha)e_(i 1),
    $
    and $r x∈X$ since $r∈G$; therefore $r alpha∈psi_i lr((X))$. [We must still
    check that $psi_i lr((X))≠0$. However, $Q X=L^*$ implies that for some
    $a∈Z$, $a≠0$, we have $a e_(i 1)∈X$, and so $a∈psi_i lr((X))$.]

    The above shows that with each $X∈sigma(L^*)$ is associated a set of
    $D_0$-ideals (in $D$), namely $psi_1 lr((X)),…,psi_f lr((X))$. Obviously if
    $X,X'∈sigma(L^*)$ and $X'⊂X$, then $psi_i lr((X'))⊂psi_i lr((X))$, $1≤i≤f$.
    On the other hand, $a X⊂X'⊂X$ for some positive $a∈Z$, and so the index
    $[X:X']$ is finite; this also shows that each
    $[psi_i lr((X)):psi_i lr((X'))]$ is finite. One easily verifies that
    $ [X:X']=product_(i=1)^f [psi_i lr((X)):psi_i lr((X'))]. $
    <eq:jordan-zassenhaus-index-product>

    We know from @case:jordan-zassenhaus-division-component that there exist a
    finite number of $D_0$-ideals in $D$, say $E_1,…,E_t$, such that every
    $D_0$-ideal is a right multiple of some $E_i$. Set
    $ Y_i=G E_i e_(1 1), quad 1≤i≤t. $
    It is easily seen that each $Y_i∈sigma(L^*)$.

    We are now ready to show the existence of a finite set of modules in
    $sigma(L^*)$ such that each module in $sigma(L^*)$ is $G$-isomorphic to some
    module in the finite set. Let $X∈sigma(L^*)$ be arbitrary, and define
    $psi_1 lr((X)),…,psi_f lr((X))$ as above. Then for some non-zero $xi∈D$ and
    some $E$ chosen from $E_1,…,E_t$, we have $psi_1 lr((X))=E xi$. For the
    moment, set $tilde(X)_1=X xi^(-1)$. Then $tilde(X)_1∈sigma(L^*)$,
    $tilde(X)_1≅X$ as $G$-modules, and
    $ psi_1 lr((tilde(X)_1))=psi_1 lr((X))xi^(-1)=E. $
    Replacing $X$ by $tilde(X)_1$ and calling the new module $X$ once again, we
    may henceforth assume that $psi_1 lr((X))=E$. For fixed $E$, we shall show
    that there are only a finite number of possible $X$'s, and this will
    complete the proof of @case:jordan-zassenhaus-matrix-component.

    #source(576)We note first that $E e_(1 1)=psi_1 lr((X))e_(1 1)⊂X$, so
    $Y=G E e_(1 1)⊂G X⊂X$. By @eq:jordan-zassenhaus-index-product, we have
    $ [X:Y]=product_(j=1)^f [psi_j lr((X)):psi_j lr((Y))]. $
    Let us choose positive rational integers ${a_j}$, ${b_j}$ (independently of
    $X$) such that
    $ a_j e_(j 1)∈G, quad b_j e_(1 j)∈G, quad 1≤j≤f. $
    For each $alpha∈psi_j lr((X))$, there is an $x∈X$ such that
    @eq:jordan-zassenhaus-coordinate-image holds (with $i$ replaced by $j$).
    Then $X$ also contains $b_j e_(1 j)x=b_j alpha e_(1 1)$, so
    $b_j alpha∈psi_1 lr((X))$. We have thus shown that
    $ b_j psi_j lr((X))⊂E, quad 1≤j≤f. $
    A similar argument shows that $a_j E⊂psi_j lr((X))$, $1≤j≤f$, and so
    $a_j E⊂psi_j lr((X))⊂b_j^(-1)E$. Further, $E e_(1 1)⊂Y$ implies
    $a_j e_(j 1) dot E e_(1 1)⊂Y$, and so $a_j E⊂psi_j lr((Y))$. We therefore
    have
    $ a_j E⊂psi_j lr((Y))⊂psi_j lr((X))⊂b_j^(-1)E, quad 1≤j≤f. $
    Therefore the index $[psi_j lr((X)):psi_j lr((Y))]$ is bounded by
    $abs(a_j b_j)^(Z"-rank of "E)$, and so $[X:Y]$ is also bounded
    (independently of $X$), say $[X:Y]≤C$. Hence for some $a∈Z$, where $0<a≤C$,
    we conclude that $a X⊂Y$, and so $Y⊂X⊂a^(-1)Y$. For fixed $Y$, the above
    shows that there are only finitely many possible $X$'s. But there are just
    $t$ possible $Y$'s, and so @case:jordan-zassenhaus-matrix-component is
    completed.
  ]<case:jordan-zassenhaus-matrix-component>],
  [#case[
    In the preceding two steps, we have established the theorem whenever $L^*$
    is irreducible. Suppose now that $L^*$ is a reducible $A$-module with $k$
    composition factors, $k>1$, and that the theorem has been proved for
    $A$-modules having $k-1$ composition factors. Let $M^*$ be an irreducible
    $A$-submodule of $L^*$, and set $N^*=L^*\/M^*$. Then $N^*$ has $k-1$
    composition factors, and so by the induction hypothesis we may choose a
    finite set of modules $N_1,…,N_r$ which are a complete set of
    representatives of the classes into which $sigma(N^*)$ splits under
    $G$-isomorphism. In the same manner, choose representatives $M_1,…,M_s$ of
    the classes in $sigma(M^*)$. We have shown in
    §@sec:introduction-integral-representations that each $X∈sigma(L^*)$ is
    $G$-isomorphic to a module
    $ (N_i,M_j;F) $<eq:jordan-zassenhaus-extension-module>
    for some $F∈B(N_i,M_j)$ and some $i$ and $j$, $1≤i≤r$, $1≤j≤s$. On the other
    hand, the number of non-isomorphic modules given by
    @eq:jordan-zassenhaus-extension-module is at most equal to the number of
    elements in the $1$-#source(577)cohomology group $C(N_i,M_j)$. Since $A$ is
    a separable algebra over $Q$ (because $Q$ has characteristic $0$), the
    results of §@sec:modules-over-orders show the existence of a positive
    integer $a$ (depending only upon $G$ and $A$) such that
    $ a dot C(N_i,M_j)=0, quad 1≤i≤r, 1≤j≤s. $
    Using the fact that $C(N_i,M_j)$ is a finitely generated $Z$-module, we find
    the above implies that $C(N_i,M_j)$ is finite. This completes the proof of
    Theorem @th:jordan-zassenhaus-lattice-finiteness.
  ]<case:jordan-zassenhaus-composition-induction>],
)

Since there are only a finite number of non-isomorphic $A$-modules of some fixed
$Q$-dimension, we have

#corollary[
  For each $n≥1$, the set of all $G$-modules of $Z$-rank $n$ splits into a
  finite number of classes under $Z$-equivalence.
]<cor:jordan-zassenhaus-fixed-rank-finiteness>

In order to generalize this corollary, we take $K$ to be an algebraic number
field, $R$ a $Z$-order in $K$, $overline(A)$ a finite-dimensional algebra over
$K$ which is semi-simple, and $overline(G)$ an $R$-order in $overline(A)$. By a
$overline(G)$-module, we shall mean a left $overline(G)$-module $M$ which, as
$R$-module, is finitely generated and torsion-free, the action of $R$ on $M$
being given by the embedding of $R$ in $overline(G)$. Let us now show

#theorem[
  (Zassenhaus). For each $n≥1$, the set of all $overline(G)$-modules of $R$-rank
  $n$ splits into a finite number of classes under $overline(G)$-isomorphism.
]<th:zassenhaus-number-field-order-lattice-finiteness>
#idx(
  "Zassenhaus theorem",
  target: [@th:zassenhaus-number-field-order-lattice-finiteness],
)
#proof[
  Obviously $overline(A)$ is also a semi-simple algebra over $Q$; considered as
  an algebra over $Q$, we shall denote it by $A$. Similarly, $overline(G)$ is a
  $Z$-order in $A$, and we shall denote it by $G$. Each $overline(G)$-module $M$
  is then a $G$-module, and
  $ Z"-rank of" M=(Z"-rank of" R)(R"-rank of" M). $
  By the preceding corollary, for fixed $n≥1$, the set of $overline(G)$-modules
  of $R$-rank $n$ splits into a finite number of classes under $G$-isomorphism.
  However, $G$-isomorphism of $overline(G)$-modules implies
  $overline(G)$-isomorphism of the modules, which implies the result.
]
