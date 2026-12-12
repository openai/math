module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Presentations

/-!
# Costs: rounding and bounding

`blot`: exponentiate with rounding uncertainty ≤ 1 in log, exact
at infinity and normalized at zero. Values in the chosen subfield.

Also some helpers, including one taken from Schanuel.Pairing.Layout. See source for
further credits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Schanuel.Presentation.PortLayout

open Tensor

-- Adapted from Can.Lay.
lemma card_sites_prodAB (m n : PortLayout) :
    (m.prod n).sites.card ≤ m.sites.card + n.sites.card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le m.sites n.sites)
  intro z hz
  rcases (PortLayout.mem_sites ..).mp hz with rfl | hz
  · simp
  rw [Finset.mem_union, PortLayout.mem_sites, PortLayout.mem_sites]
  exact (Layout.supp_prod _ _ hz).imp Or.inr Or.inr

end Schanuel.Presentation.PortLayout

namespace PeriodBounds

open Filter Topology

lemma Cap.bothMax {ι : Type} {U : Filter ι} {α : Type*} [SemilatticeSup α] {a b : ι → α}
    (ha : Cap U a) (hb : Cap U b) : Cap U (fun i => max (a i) (b i)) :=
  IsBoundedUnder.sup ha hb

namespace ValuationType

/-- Scalar with controlled log absolute value. -/
def blot (f : ValuationType) (x : ℝ) : ℂ :=
  match f with
  | .arch => Real.exp x
  | @ValuationType.frost _ k =>
    if x = 0 then 1 else
      ((frost k).round _ _ (lt_add_one x)).choose

@[simp] lemma blot_arch (x : ℝ) : arch.blot x = Real.exp x := rfl

variable (f : ValuationType)

@[simp] lemma blot_zero : f.blot 0 = 1 := by
  cases f <;> simp [blot]

lemma blot_spec (x : ℝ) :
    f.blot x ∈ f.K ∧ Real.exp x ≤ f.v (f.blot x) ∧ f.v (f.blot x) ≤ Real.exp (x+1) := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [Real.one_le_exp_iff]
  cases f with
  | arch =>
    have : arch.v (arch.blot x) = Real.exp x := Complex.norm_of_nonneg (Real.exp_pos x).le
    rw [this]
    exact ⟨trivial, le_rfl, Real.exp_le_exp.mpr (lt_add_one x).le⟩
  | frost k =>
    simpa [blot, h] using ((frost k).round _ _ (lt_add_one x)).choose_spec

lemma blot_mem (x : ℝ) : f.blot x ∈ f.K := (f.blot_spec x).1

lemma v_blot_pos (x : ℝ) : 0 < f.v (f.blot x) := (Real.exp_pos x).trans_le (f.blot_spec x).2.1

lemma blot_ne (x : ℝ) : f.blot x ≠ 0 := by
  intro e
  have := f.v_blot_pos x
  rw [e, map_zero] at this
  exact lt_irrefl _ this

lemma le_log_blot (x : ℝ) : x ≤ Real.log (f.v (f.blot x)) :=
  (Real.le_log_iff_exp_le (f.v_blot_pos x)).mpr (f.blot_spec x).2.1

lemma log_blot_le (x : ℝ) : Real.log (f.v (f.blot x)) ≤ x+1 :=
  (Real.log_le_iff_le_exp (f.v_blot_pos x)).mpr (f.blot_spec x).2.2

end ValuationType

lemma ValuedScale.blot_tendsto {ι : Type} (m : ValuedScale ι) (s : ι → ℝ) :
    Tendsto (fun i => m.t i * Real.log (m.v (m.fire.blot (s i / m.t i))) - s i) m.U (𝓝 0) := by
  refine squeeze_zero (fun i => ?_) (fun i => ?_) m.t_zero
  · exact sub_nonneg.mpr ((div_le_iff₀' (m.t_pos i)).mp (m.fire.le_log_blot _))
  · apply sub_le_iff_le_add'.mpr
    exact le_trans (mul_le_mul_of_nonneg_left (m.fire.log_blot_le _) (m.t_pos i).le)
      (by rw [mul_add, mul_one, mul_div_cancel₀ _ (m.t_pos i).ne'])

end PeriodBounds
end OAI.NumberTheory.Transcendence
