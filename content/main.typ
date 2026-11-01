#set document(
  title: "Representation Theory of Finite Groups and Associative Algebras",
  author: ("Charles W. Curtis", "Irving Reiner"),
  date: none,
)
#import "book-style.typ": book-style
#import "frontmatter/cover.typ": cover
#cover()
#show: book-style
#set page(numbering: "i")
#counter(page).update(3)
#import "frontmatter/title.typ": title-page
#title-page()
#import "frontmatter/publication.typ": publication-page
#publication-page()
#include "00-preface.typ"
#heading(level: 1, numbering: none, outlined: false)[Contents]
#outline(title: none, depth: 3)
#include "frontmatter/notation.typ"
#set page(numbering: "1")
#counter(page).update(1)
#include "01-00-background.typ"
#import "numbering.typ": continue-sections
#continue-sections()
#include "01-01-permutation-groups.typ"
#include "01-02-subgroups-factor-groups.typ"
#include "01-03-conjugate-classes.typ"
#include "01-04-abelian-groups.typ"
#include "01-05-solvable-nilpotent.typ"
#include "01-06-sylow.typ"
#include "01-07-semidirect-products.typ"
#include "02-00-representations-and-modules.typ"
#continue-sections()
#include "02-08-linear-transformations.typ"
#include "02-09-definitions-and-examples-of-representations.typ"
#include "02-10-representations-of-groups-and-algebras.typ"
#include "02-11-modules.typ"
#include "02-12-tensor-products.typ"
#include "02-13-composition-series.typ"
#include "02-14-indecomposable-modules.typ"
#include "02-15-completely-reducible-modules.typ"
#include "03-00-algebraic-number-theory.typ"
#continue-sections()
#include "03-16-modules-over-principal-ideal-domains.typ"
#include "03-17-algebraic-integers.typ"
#include "03-18-ideals.typ"
#include "03-19-valuations-p-adic-numbers.typ"
#include "03-20-norms-of-ideals-ideal-classes.typ"
#include "03-21-cyclotomic-fields.typ"
#include "03-22-modules-over-dedekind-domains.typ"
#include "04-00-semi-simple-rings-and-group-algebras.typ"
#continue-sections()
#include "04-23-preliminary-remarks.typ"
#include "04-24-the-radical-of-a-ring-with-minimum-condition.typ"
#include "04-25-semi-simple-rings-and-completely-reducible-modules.typ"
#include "04-26-the-structure-of-simple-rings.typ"
#include "04-27-theorems-of-burnside-frobenius-and-schur.typ"
#include "04-28-irreducible-representations-of-the-symmetric-group.typ"
#include "04-29-extension-of-the-ground-field.typ"
#include "05-00-group-characters.typ"
#continue-sections()
#include "05-30-introduction-group-characters.typ"
#include "05-31-orthogonality-relations.typ"
#include "05-32-simple-applications-of-the-orthogonality-relations.typ"
#include "05-33-central-idempotents.typ"
#include "05-34-burnsides-criterion-for-solvable-groups.typ"
#include "05-35-frobenius-wielandt-normal-subgroups.typ"
#include "05-36-theorems-of-jordan-burnside-and-schur-on-linear-groups.typ"
#include "05-37-units-in-a-group-ring.typ"
#include "06-00-induced-characters.typ"
#continue-sections()
#include "06-38-introduction-induced-characters.typ"
#include "06-39-rational-characters.typ"
#include "06-40-brauers-theorem-on-induced-characters.typ"
#include "06-41-applications.typ"
#include "06-42-the-generalized-induction-theorem.typ"
#include "07-00-induced-representations.typ"
#continue-sections()
#include "07-43-induced-representations-and-modules.typ"
#include "07-44-tensor-product-and-intertwining-number-theorems.typ"
#include "07-45-irreducibility-and-equivalence-of-induced-modules.typ"
#include "07-46-examples-the-tetrahedral-and-octahedral-groups.typ"
#include "07-47-applications-representations-of-metacyclic-groups.typ"
#include "07-48-a-second-application-multiplicity-free-representations.typ"
#include "07-49-the-restriction-of-irreducible-modules-to-normal-subgroups.typ"
#include "07-50-imprimitive-modules.typ"
#include "07-51-projective-representations.typ"
#include "07-52-applications.typ"
#include "07-53-schurs-theory-of-projective-representations.typ"
#include "08-00-non-semi-simple-rings.typ"
#continue-sections()
#include "08-54-principal-indecomposable-modules.typ"
#include "08-55-blocks-of-principal-indecomposable-modules.typ"
#include "08-56-projective-modules.typ"
#include "08-57-injective-modules.typ"
#include "08-58-quasi-frobenius-rings.typ"
#include "08-59-modules-over-quasi-frobenius-rings.typ"
#include "09-00-frobenius-algebras.typ"
#continue-sections()
#include "09-60-injective-modules-for-a-finite-dimensional-algebra.typ"
#include "09-61-frobenius-and-quasi-frobenius-algebras.typ"
#include "09-62-projective-and-injective-modules-for-a-frobenius-algebra.typ"
#include "09-63-relative-projective-and-injective-modules.typ"
#include "09-64-group-algebras-of-finite-representation-type.typ"
#include "09-65-the-vertex-and-source-of-an-indecomposable-module.typ"
#include "09-66-centralizers-of-modules-over-symmetric-algebras.typ"
#include "09-67-irreducible-tensor-representations-of-gl-v.typ"
#include "10-00-splitting-fields-and-separable-algebras.typ"
#continue-sections()
#include "10-68-splitting-fields-for-simple-algebras-and-division-algebras.typ"
#include "10-69-separable-extensions-of-the-base-field.typ"
#include "10-70-the-schur-index.typ"
#include "10-71-separable-algebras.typ"
#include "10-72-the-wedderburn-malcev-theorem.typ"
#include "11-00-integral-representations.typ"
#continue-sections()
#include "11-73-introduction-integral-representations.typ"
#include "11-74-the-cyclic-group-of-prime-order.typ"
#include "11-75-modules-over-orders.typ"
#include "11-76-p-integral-equivalence.typ"
#include "11-77-projective-modules-local-theory.typ"
#include "11-78-projective-modules-global-theory.typ"
#include "11-79-the-jordan-zassenhaus-theorem.typ"
#include "11-80-order-ideals.typ"
#include "11-81-genus.typ"
#include "12-00-modular-representations.typ"
#continue-sections()
#include "12-82-introduction-modular-representations.typ"
#include "12-83-cartan-invariants-and-decomposition-numbers.typ"
#include "12-84-orthogonality-relations.typ"
#include "12-85-blocks.typ"
#include "12-86-the-defect-of-a-block.typ"
#include "12-87-defect-groups.typ"
#include "12-88-block-theory-for-groups-with-normal-p-subgroups.typ"
#include "12-89-block-distribution-of-classes.typ"
#include "12-90-miscellaneous-topics.typ"
#include "12-91-examples.typ"
#include "12-92-literature-on-applications-to-group-theory.typ"
#include "80-bibliography.typ"
#include "90-index.typ"
