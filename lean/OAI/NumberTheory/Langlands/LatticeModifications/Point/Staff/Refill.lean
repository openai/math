module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink.InkZoom

/-! Ink bound. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter Topology Rates

private lemma dominate (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (100*x) + Real.log 2 ≤ x ^ (1.5:ℝ) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (Real.log 2),
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.5)).eventually
        (eventually_ge_atTop (100*C + 1))] with x hx h k
  have : 0 < x := by linarith
  rw [show (1.5:ℝ) = 0.5 + 1 by norm_num, Real.rpow_add this, Real.rpow_one]
  calc
    _ ≤ C * (100*x) + x := by gcongr
    _ = (100*C + 1) * x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right k this.le

lemma refill {ι : Type} [Finite ι] (κ : ι → Type) [∀ i, Fintype (κ i)] (t : Tuner) :
    ∀ᶠ x in atTop, ∀ i,
      Real.log (Nat.card (Ink.label t (κ i) x)) ≤ x ^ (1.5:ℝ) := by
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_ge_atTop 1, dominate (t.width (κ i)).C] with x hx h
  exact (Ink.size t (κ i) hx).trans h

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
