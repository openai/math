module

public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Elementary calculus utilities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {f : X → ℝ} {d : X →L[ℝ] ℝ} {z : X}

lemma slope_forward (h : HasFDerivAt f d z) (v : X) :
    Tendsto (fun s : ℝ => (f (z + s • v) - f z)/s) (𝓝[>] 0) (𝓝 (d v)) := by
  have hd : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have hf : HasFDerivAt f d (z + (0 : ℝ) • v) := by simpa
  have hl := hasDerivAt_iff_tendsto_slope.mp (hf.comp_hasDerivAt _ hd)
  refine (hl.mono_left (nhdsWithin_mono _ fun s hs => (show 0 < s from hs).ne')).congr ?_
  exact fun s => by simp [slope_def_field]

lemma slope_backward (h : HasFDerivAt f d z) (v : X) :
    Tendsto (fun s : ℝ => (f z - f (z - s • v))/s) (𝓝[>] 0) (𝓝 (d v)) := by
  simpa only [map_neg, neg_neg, ← neg_div, neg_sub, smul_neg, ← sub_eq_add_neg]
    using (slope_forward h (-v)).neg

lemma ends_eq {a b} (hab : a ≤ b) {g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt g 0 x) :
    g b = g a := by
  rcases hab.eq_or_lt with he|he
  · rw [he]
  obtain ⟨_,_,h⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) he hc hd
  rw [eq_div_iff (sub_ne_zero.mpr he.ne'), zero_mul] at h
  exact sub_eq_zero.mp h.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
