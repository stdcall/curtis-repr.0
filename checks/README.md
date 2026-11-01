# Mathematical checks

`just check-lean` compiles the declarations listed in `lean-proofs.json`
with the pinned Lean and mathlib versions. The manifest names the passages
covered and the limits of each proof. `check_axioms.py` rejects compiler
warnings, missing declarations and axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.

The dihedral example includes an explicit inverse and both conjugation
identities over any field where 2 is nonzero, together with the obstruction
over the field with two elements. The completion checks isolate the metric
estimates needed by the selected diagonal argument. These declarations cover
those statements only.

For an existing mathlib checkout at the pinned revision, set
`LEAN_MATHLIB` in an untracked `.env` file. This uses its existing modules
without fetching or updating dependencies. Otherwise build `checks/lean`
with Lake before running the checker. CI builds that package and audits the
same declarations.

`just check-sage` checks the finite groups discussed in section 92. It
computes the order of M11 and verifies a faithful complex irreducible
character of degree 2 for SL(2,5), whose order differs from PSL(2,5).
These computations concern those groups only; they do not prove the
general theorem on complex linear groups.
The executed version, exact parameters and scope are recorded in
`sage-results.json`.
