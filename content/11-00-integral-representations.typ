#import "main-defs.typ": *
#import "statements.typ": *

#source(505)
= Integral Representations
<ch:integral-representations>

#idx(
  "Integral representations, theory of",
  target: [@ch:integral-representations],
)

Most of the theory of group representations so far developed in this book has
dealt with the representations of some finite group $G$ by matrices with entries
in a field. In this chapter, on the other hand, we turn our attention to
representations of $G$ by matrices with entries in a ring $R$. The theory of
such representations is greatly complicated by the fact that the group ring
$R G$ usually fails to satisfy the minimum condition, and as a consequence,
several of the most useful theorems on representations in a field no longer
hold. In particular, the Jordan-Hölder and Krull-Schmidt theorems both fail for
$R G$-modules, and Maschke's theorem also breaks down. As a result, the entire
theory of $R G$-modules has remained a vast area of unsolved problems and
conjectures, and only recently have some general theorems and methods begun to
emerge. It is our purpose here to give the main results so far obtained.

The first section will introduce for the special case of $Z$-representations of
a finite group $G$, those ideas which play a basic role throughout the remainder
of the chapter. The results of this section carry over unchanged to the case of
$R$-representations of $G$, where $R$ is a principal ideal domain, but only in
one place [Theorem @th:principal-ideal-domain-integral-lattice] have we stated
the corresponding results explicitly.

In the second section, we shall work out explicitly a full set of inequivalent
$Z$-representations of a cyclic group of prime order. Indeed, one of the
outstanding problems in the theory of integral representations is to do the same
for more complicated groups.

The framework for the rest of the chapter is established in
§@sec:modules-over-orders. In it we pass from the group ring $R H$ of a finite
group $H$ to an operator domain which is an $R$-order in an algebra $A$ over the
quotient field $K$ of $R$, and we show that when $A$ is a separable algebra over
$K$, there is an ideal in $R$ which plays the same role as does the group order
$[H:1]$ in the group ring case.

Maranda's theory of $P$-integral equivalence occupies our attention in
§@sec:p-integral-equivalence. His results are applied in the next section, where
we obtain Swan's theorems on projective $R G$-modules, $R$ a valuation ring.
Swan's global theory of projective $R G$-modules ($R = op("alg. int."){K}$,
#source(506)$K = "algebraic number field"$) is taken up in
§@sec:projective-modules-global-theory.

Finally, #idx("Jordan-Zassenhaus theorem")§@sec:the-jordan-zassenhaus-theorem is
devoted to proving the Jordan-Zassenhaus theorem. The chapter concludes with
Maranda's theory of genus and related results. A brief appendix deals with the
problem of the finiteness of the number of indecomposable $Z$-representations of
a finite group.

This chapter has been written in a somewhat simpler style than the immediately
preceding chapters, in order that it may be read independently of them. The
results of Chapter~@ch:representations-and-modules and
@ch:algebraic-number-theory are used freely here, those of
Chapter~@ch:semi-simple-rings-and-group-algebras occasionally, and those of
Chapter~@ch:group-characters–@ch:splitting-fields-and-separable-algebras almost
not at all. However, in
§§@sec:projective-modules-local-theory–@sec:projective-modules-global-theory we
shall need some of the elementary facts on projective modules obtained in
§@sec:projective-modules.
