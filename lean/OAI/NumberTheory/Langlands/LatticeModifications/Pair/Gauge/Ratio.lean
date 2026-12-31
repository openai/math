module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From statements in all gauges to linear bounds
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge

open Filter Topology

variable {I : Type} (g : Gauge I)

lemma squeeze {x y : I → ℝ} (n : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i)
    (z : g.bar y = 0) : g.bar x = 0 :=
  le_antisymm ((g.le h).trans_eq z) (g.nonneg n)

/-- In every gauge, if the input error vanishes then the output error
is nonpositive. Hence there is uniform linear control. -/
lemma ratio {T : Type*} (e r : T → ℝ) (he : ∀ t, 0 ≤ e t)
    (h : ∀ (g : Gauge ℕ) (x : ℕ → T), g.bar (fun n => e (x n)) = 0 →
      g.bar (fun n => r (x n)) ≤ 0) :
    ∀ᶠ M in atTop, ∀ t, r t ≤ M * e t := by
  suffices ∃ M, ∀ t, r t ≤ M * e t by
    obtain ⟨M,b⟩ := this
    filter_upwards [eventually_ge_atTop M] with n l t
    exact (b t).trans (mul_le_mul_of_nonneg_right l (he t))
  by_contra! b
  choose x f using fun n : ℕ => b (n+1)
  have p n : 0 < r (x n) := (mul_nonneg (by positivity) (he _)).trans_lt (f n)
  let g : Gauge ℕ :=
    ⟨⟨Ultrafilter.of atTop⟩, fun n => (r (x n))⁻¹, fun n => inv_pos.mpr (p n)⟩
  have a : g.bar (fun n => e (x n)) = 0 := by
    rw [bar_eq_zero]
    refine Tendsto.mono_left ?_ (Ultrafilter.of_le _)
    apply squeeze_zero (fun n => mul_nonneg (g.pos n).le (he _)) _
      tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm (e _)]
    exact (mul_le_mul_of_nonneg_left (f n).le (g.pos n).le).trans_eq (inv_mul_cancel₀ (p n).ne')
  have v : g.bar (fun n => r (x n)) = 1 :=
    (bar_tendsto g _ 1).mpr (tendsto_const_nhds.congr fun n => (inv_mul_cancel₀ (p n).ne').symm)
  exact not_le_of_gt (by rw [v]; exact zero_lt_one) (h g x a)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge
