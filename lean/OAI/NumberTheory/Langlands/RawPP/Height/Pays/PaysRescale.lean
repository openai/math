module

public import OAI.NumberTheory.Langlands.RankPP.Window.WindowRescale
public import OAI.NumberTheory.Langlands.RawPP.Height.HeightRescale
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.Real

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Height

variable {C : Ac} {S : RankPP C ℝ} {h : S.Height}
  {ι : Type*} [Fintype ι] {w : ι → ℝ} {W : ι → S.Window}

theorem Pays.rescale (hh : h.Pays w W) (r : ℝ) (hr : 0 < r) :
    (h.rescale r).Pays w (fun i => (W i).rescale r hr) := by
  intro X p q
  simp only [rescale_val, RankPP.Window.bonus_rescale]
  have e : (∑ i, w i * (r * (W i).bonus p q)) = r * (∑ i, w i * (W i).bonus p q) := by
    simp [Finset.mul_sum, mul_left_comm r]
  rw [e, ENNReal.ofReal_mul hr.le, ← mul_add, ← mul_add, ← mul_add]
  exact mul_le_mul' le_rfl (hh p q)

end OAI.NumberTheory.Langlands.RawPP.Height
