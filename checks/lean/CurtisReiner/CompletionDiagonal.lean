import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

open Filter

namespace CurtisReiner.CompletionDiagonal

theorem cauchy_of_vanishing_error {M : Type*} [PseudoMetricSpace M]
    (a x : ℕ → M) (error : ℕ → ℝ)
    (ha : CauchySeq a) (he : Tendsto error atTop (nhds 0))
    (bound : ∀ n, dist (x n) (a n) ≤ error n) : CauchySeq x := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have third : 0 < ε / 3 := by linarith
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha (ε / 3) third
  obtain ⟨L, hL⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds third))
  refine ⟨max N L, ?_⟩
  intro m hm n hn
  have hmN : N ≤ m := (le_max_left N L).trans hm
  have hnN : N ≤ n := (le_max_left N L).trans hn
  have hmL : L ≤ m := (le_max_right N L).trans hm
  have hnL : L ≤ n := (le_max_right N L).trans hn
  have first := lt_of_le_of_lt (bound m) (hL m hmL)
  have last : dist (a n) (x n) < ε / 3 := by
    rw [dist_comm]
    exact lt_of_le_of_lt (bound n) (hL n hnL)
  have middle := hN m hmN n hnN
  have one := dist_triangle (x m) (a m) (x n)
  have two := dist_triangle (a m) (a n) (x n)
  linarith

theorem same_limit_of_vanishing_error {M : Type*} [PseudoMetricSpace M]
    (a x : ℕ → M) (error : ℕ → ℝ) (z : M)
    (ha : Tendsto a atTop (nhds z)) (he : Tendsto error atTop (nhds 0))
    (bound : ∀ n, dist (x n) (a n) ≤ error n) :
    Tendsto x atTop (nhds z) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have half : 0 < ε / 2 := by linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (ε / 2) half
  obtain ⟨L, hL⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds half))
  refine ⟨max N L, ?_⟩
  intro n hn
  have hnN : N ≤ n := (le_max_left N L).trans hn
  have hnL : L ≤ n := (le_max_right N L).trans hn
  have first := lt_of_le_of_lt (bound n) (hL n hnL)
  have second := hN n hnN
  have triangle := dist_triangle (x n) (a n) z
  linarith

#print axioms cauchy_of_vanishing_error
#print axioms same_limit_of_vanishing_error

end CurtisReiner.CompletionDiagonal
