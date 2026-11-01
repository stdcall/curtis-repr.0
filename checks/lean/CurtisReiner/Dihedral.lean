import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CurtisReiner.Dihedral

abbrev Mat (K : Type*) := Matrix (Fin 4) (Fin 4) K

def va (K : Type*) [Field K] : Mat K :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

def vb (K : Type*) [Field K] : Mat K :=
  !![0, 1, 1, 0; 1, 0, 0, -1; 0, 0, 0, 1; 0, 0, 1, 0]

def targetA (K : Type*) [Field K] : Mat K :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

def targetB (K : Type*) [Field K] : Mat K :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

def s (K : Type*) [Field K] : Mat K :=
  !![1, 0, 0, -(1 / 2); 0, 1, 1 / 2, 0; 0, 0, 1, 0; 0, 0, 0, 1]

def w (K : Type*) [Field K] : Mat K :=
  !![1, 0, 0, 1 / 2; 0, 1, -(1 / 2), 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem split_when_two_ne_zero (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    s K * w K = 1 ∧ w K * s K = 1 ∧
    s K * va K * w K = targetA K ∧ s K * vb K * w K = targetB K := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [s, w, va, vb, targetA, targetB,
      Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp [h2] <;> ring

theorem targets_coincide_in_characteristic_two :
    targetA (ZMod 2) = targetB (ZMod 2) := by decide

theorem matrices_distinct_in_characteristic_two :
    va (ZMod 2) ≠ vb (ZMod 2) := by decide

theorem no_simultaneous_split_in_characteristic_two :
    ¬ ∃ S W : Mat (ZMod 2), W * S = 1 ∧
      S * va (ZMod 2) * W = targetA (ZMod 2) ∧
      S * vb (ZMod 2) * W = targetB (ZMod 2) := by
  rintro ⟨S, W, hWS, hA, hB⟩
  have equal : S * va (ZMod 2) * W = S * vb (ZMod 2) * W :=
    hA.trans (targets_coincide_in_characteristic_two.trans hB.symm)
  have left := congrArg (fun X => W * X) equal
  simp only [← mul_assoc, hWS, one_mul] at left
  have both := congrArg (fun X => X * S) left
  simp only [mul_assoc, hWS, mul_one] at both
  exact matrices_distinct_in_characteristic_two both

#print axioms split_when_two_ne_zero
#print axioms targets_coincide_in_characteristic_two
#print axioms matrices_distinct_in_characteristic_two
#print axioms no_simultaneous_split_in_characteristic_two

end CurtisReiner.Dihedral
