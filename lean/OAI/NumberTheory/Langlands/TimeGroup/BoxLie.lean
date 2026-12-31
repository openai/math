module

public import OAI.NumberTheory.Langlands.TimeGroup.Box
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import OAI.NumberTheory.Langlands.LieCompact
import OAI.NumberTheory.Langlands.LieAlg.LieProd

public section

namespace OAI.NumberTheory.Langlands.TimeGroup
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]

lemma conj_mem_expBox (z x : TimeGroup G) (r : ℝ) :
    z * x * z⁻¹ ∈ expBox r ↔ x ∈ expBox r := by
  have h (z x : TimeGroup G) (hx : x ∈ expBox r) : z * x * z⁻¹ ∈ expBox r := by
    obtain ⟨ht,X,hX,he⟩ := hx
    refine ⟨?_, LieAlg.Ad z.2 X, (LieAlg.norm_Ad ..).le.trans hX,
      by rw [LieAlg.exp_Ad, he]; rfl⟩
    rw [show (z * x * z⁻¹).1 = x.1 by change _ * _ * _ = _; simp [mul_comm z.1]]
    exact ht
  exact ⟨fun hx ↦ by simpa [mul_assoc] using h z⁻¹ _ hx, h z x⟩

open Real in
private lemma arg_bound (z : Circle) : |(z : ℂ).arg| ≤ π * dist z 1 := by
  have h := cos_le_one_sub_mul_cos_sq (Complex.abs_arg_le_pi (z : ℂ))
  have h0 : (z : ℂ) ≠ 0 := by simp
  rw [Complex.cos_arg h0, Circle.norm_coe, div_one] at h
  have hd : dist z 1 ^ 2 = 1 + 1 - 2 * (z : ℂ).re := by
    change dist (z : ℂ) 1 ^ 2 = _
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm]
    simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, hd]
  field_simp at h
  nlinarith

local notation "R" => Multiplicative ℝ

private def polarPair : (R × R) →ₜ* TimeGroup Circle where
  toFun z := (z.1, Circle.exp z.2.toAdd)
  map_one' := Prod.ext rfl Circle.exp_zero
  map_mul' _ _ := Prod.ext rfl (Circle.exp_add ..)

open Real in
lemma circle_exp_box (f : TimeGroup Circle →ₜ* G) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : TimeGroup Circle, ∀ δ : ℝ, |z.1.toAdd| ≤ δ → dist z.2 1 ≤ δ →
      ∃ X : LieAlg G, ‖X‖ ≤ C * δ ∧ LieAlg.exp X = f z := by
  obtain ⟨u,hu⟩ := LieAlg.exists_exp_smul (ContinuousMonoidHom.id R)
  let g := f.comp polarPair
  let e := LieAlg.prodEquiv R R
  let L := ((LieAlg.map g).comp e.symm.toLieHom).toLinearMap.toContinuousLinearMap
  let C := max 1 (‖L‖ * π * ‖u‖)
  refine ⟨C, le_max_left .., ?_⟩
  intro z δ ht hd
  let X := (z.1.toAdd • u, (z.2 : ℂ).arg • u)
  refine ⟨L X, ?_, ?_⟩
  · have hδ := dist_nonneg.trans hd
    calc
      _ ≤ ‖L‖ * ‖X‖ := L.le_opNorm ..
      _ ≤ ‖L‖ * ((π * δ) * ‖u‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg L)
        simp only [Prod.norm_def, X]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        apply max_le <;> refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        · exact ht.trans (le_mul_of_one_le_left hδ (by linarith [two_le_pi]))
        · exact (arg_bound _).trans (mul_le_mul_of_nonneg_left hd pi_pos.le)
      _ = (‖L‖ * π * ‖u‖) * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hδ
  · change (LieAlg.map g (e.symm X)).exp = _
    rw [LieAlg.exp_map, LieAlg.exp_prod, LieEquiv.apply_symm_apply]
    simp only [X, ← hu]
    exact congrArg f (Prod.ext rfl (Circle.exp_arg z.2))

end
end OAI.NumberTheory.Langlands.TimeGroup
