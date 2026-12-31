module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Tactic.Linarith

/-! # Soft upper bounds -/

namespace OAI.Optimization.Langlands

open NumberTheory.Langlands

public theorem soft_upper {M : Type*} [Lattice M] [Ranked M] {f : M → EReal}
    (hu : letI := Ranked.metricSpace M; UpperSemicontinuous f)
    (bd : ∃ C : ℝ, ∀ y, f y ≤ C) {a : M} {b : ℝ} (hb : f a < b) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ y, f y < ↑(b + k*rdist y a) := by
  let := Ranked.metricSpace M
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (hu a _ hb)
  obtain ⟨C,c⟩ := bd
  let k := (|C-b|+1)/r
  have hk : 0 ≤ k := by unfold k; positivity
  have hz (y) : f y < ↑(b + k*rdist y a) := by
    by_cases h : rdist y a < r
    · exact (hball h).trans_le (EReal.coe_le_coe_iff.mpr
        (le_add_of_nonneg_right (mul_nonneg hk (rdist_nonneg ..))))
    apply (c y).trans_lt
    rw [EReal.coe_lt_coe_iff]
    have e : k*r = |C-b|+1 := div_mul_cancel₀ _ hr.ne'
    linarith [le_abs_self (C-b), mul_le_mul_of_nonneg_left (not_lt.mp h) hk]
  exact ⟨k,hk,hz⟩

end OAI.Optimization.Langlands
