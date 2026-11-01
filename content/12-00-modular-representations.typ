#import "main-defs.typ": *
#import "statements.typ": *

= Modular Representations <ch:modular-representations>
#idx("Modular representation", target: [@ch:modular-representations])

#source(597)
Throughout this chapter, let $G$ be a finite group of order $g$, and
$overline(K)$ a field of characteristic $p$. We shall be concerned with
$overline(K)$-representations of $G$, and most of the interest will center in
the case where $p divides g$. The main results are due to Brauer, who has
obtained many striking and important theorems on this subject in a long series
of papers during the last 35 years. It has not been possible to include all of
Brauer's work, but we have attempted to give those major results which could be
fitted into a unified treatment and which do not require many specialized
preliminaries from algebraic number theory or group theory. In
§@sec:miscellaneous-topics, we have sketched briefly some of the results which
we were unable to treat in detail and have given references there for further
reading. As general references for this chapter, we may cite the semi-expository
papers by Brauer and Nesbitt [@bib:Brauer1941e] and Brauer [@bib:Brauer1956].

The theory of modular representations establishes deeper connections between the
structure of the group and the properties of the representations than the theory
presented in Chapters @ch:semi-simple-rings-and-group-algebras through
@ch:induced-characters, and for this reason it is to be hoped that modular
representations will find many applications to group theory. We have not
attempted to include in the book the applications which have been obtained so
far. We do present in §@sec:literature-on-applications-to-group-theory, however,
a brief guide to the literature on these questions, which should serve as a
starting point for further study.

We shall assume that the reader is familiar with some of the earlier theorems in
this book, and in particular, we shall need results from the following sections:

Chapter @ch:algebraic-number-theory, §§@sec:modules-over-principal-ideal-domains
through @sec:cyclotomic-fields; Chapter @ch:group-characters,
§§@sec:introduction-group-characters through @sec:orthogonality-relations,
§@sec:central-idempotents; Chapter @ch:induced-characters,
§@sec:introduction-induced-characters,
§@sec:brauers-theorem-on-induced-characters; Chapter @ch:non-semi-simple-rings,
§§@sec:principal-indecomposable-modules through
@sec:blocks-principal-indecomposable-modules; Chapter @ch:frobenius-algebras,
§§@sec:injective-modules-for-a-finite-dimensional-algebra through
@sec:relative-projective-and-injective-modules; Chapter
@ch:splitting-fields-and-separable-algebras,
§§@sec:splitting-fields-for-simple-algebras-and-division-algebras through
@sec:the-schur-index; Chapter @ch:integral-representations, beginning of
§@sec:introduction-integral-representations, part of
§@sec:projective-modules-local-theory.

Some simple examples are worked out in §@sec:examples, and the reader is urged
to refer ahead to this section to see examples of the main concepts as he
proceeds through the chapter.

A great deal of notation will be fixed once and for all for the purposes of this
chapter. We list some of it here, and the rest in
#source(598)
some of the subsequent sections.

#table(
  columns: (auto, 1fr),
  align: (right, left),
  stroke: none,
  $G =$, [finite group of order $g$],
  $K =$, [algebraic number field, $R = "alg. int." {K}$],
  $P =$, [prime ideal in $R$, $p =$ unique rational prime in $P$],
  $nu =$,
  [“additive” valuation on $K$ associated with the prime ideal $P$, multiplied
    by a factor to make $nu(p) = 1$ (see §@sec:valuations-p-adic-numbers)],

  $pi =$, [element of $R$ with smallest positive $nu(pi)$],
  $R_P =$,
  [ring of $P$-integral elements of
    $K = {alpha in K: nu(alpha) >= 0}$],

  $pi R_P =$, [unique maximal ideal in $R_P$],
  $overline(K) =$,
  [$R \/ P ≅ R_P \/ pi R_P =$ residue class field $=$ finite field of
    characteristic
    $p$],

  $K^* =$, [$P$-adic completion of $K$, $R^* =$ $P$-adic integers in $K^*$],
  $P^* =$, [$pi R^*$, $overline(K) ≅ R^* \/ P^*$],
)

$
  alpha in R ("or" alpha in R_P "or" alpha in R^*)
  arrow.r overline(alpha) in overline(K).
$
For $bold(X) = (alpha_(i j))$, ${alpha_(i j)} in R$, let
$overline(bold(X)) = (overline(alpha)_(i j)) =$ matrix over $overline(K)$. Let
$abs(bold(X)) = det bold(X) =$ determinant of $bold(X)$.

$
  overline(overline(alpha)) = "complex conjugate of the complex number"
  alpha
$

Let $x in G$ have order $n$; call $x$ #idx("$p$-regular")_$p$-regular_ if
$p ∤ n$, #idx("$p$-irregular")_$p$-irregular_ if $p divides n$, #idx(
  "$p$-singular",
)_$p$-singular_ if $n =$ power of $p$. (Caution: this represents a change from
the terminology used in the literature.)
