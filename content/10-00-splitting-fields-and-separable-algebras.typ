#import "main-defs.typ": *
#import "statements.typ": *

= Splitting Fields and Separable Algebras
<ch:splitting-fields-and-separable-algebras>

#idx("Splitting fields", target: [@ch:splitting-fields-and-separable-algebras])
#idx(
  "Separable algebras",
  target: [@ch:splitting-fields-and-separable-algebras],
)
#source(465)This chapter begins with two introductory sections, one on splitting
fields for simple algebras, and one on the behavior of a semi-simple algebra
upon extension of the base field. These results are applied in
§~@sec:the-schur-index to study the concept of the Schur index in the theory of
group representations and in particular to establish the result already used in
§~@sec:applications to prove Brauer's theorem that the absolutely irreducible
representations of a finite group $G$ are all realizable in the field of $n$th
roots of unity, where $n$ is the exponent of $G$. The work of
§~@sec:separable-extensions-of-the-base-field leads also to the concept of a
separable algebra, and in §~@sec:separable-algebras we derive a useful
characterization of separable algebras due to D. G. Higman which will be needed
in Chapter~@ch:integral-representations. The chapter concludes with a proof
(along the lines of the Gaschütz-Ikeda-Higman theory of
Chapter~@ch:frobenius-algebras) of the Wedderburn Principal Theorem for algebras
$A$ such that $A slash rad A$ is separable.
#idx("Gaschütz-Ikeda-Higman theory")

For
§§~@sec:splitting-fields-for-simple-algebras-and-division-algebras–@sec:the-schur-index,
we assume familiarity only with Chapter~@ch:semi-simple-rings-and-group-algebras
and especially §~@sec:extension-of-the-ground-field, where the concept of
splitting field was introduced. In
§§~@sec:separable-extensions-of-the-base-field and @sec:separable-algebras, some
knowledge of the first few sections of Chapter~@ch:frobenius-algebras is needed.
