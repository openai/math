module

public import OAI.NumberTheory.Langlands.SU2.Torus
import OAI.NumberTheory.Langlands.SU2.Classification
import OAI.NumberTheory.Langlands.Param.Sp
import OAI.NumberTheory.Langlands.ParamRestriction
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Automorphisms are inner. Via the classification to show trace-preservation,
then computing with the images of i, j. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.SU2

open scoped Quaternion
open Function

variable (f : SU2 →ₜ* SU2)

private theorem re_map (hf : Surjective f) (x) : (f x).re = x.re := by
  obtain ⟨h, he⟩ : ∃ h, (Param.sym 1).comp f = Param.sym h := by
    apply Param.Simple.exists_sym
    rw [Param.simple_comp_of_denseRange _ _ hf.denseRange]
    exact Param.simple_sym _
  have : h = 1 := by
    have hd := congrArg Param.dim he
    simpa using hd.symm
  subst h
  have hc := congrArg (fun p => p.char x) he
  simpa [char_sym_one] using hc

private theorem re_ext {x y : SU2} (h : x.re = y.re)
    (hi : (i * x).re = (i * y).re) (hj : (j * x).re = (j * y).re)
    (hk : (i * j*x).re = (i * j*y).re) : x = y := by
  apply ext
  ext
  · exact h
  · simpa [re, coe_i] using hi
  · simpa [re, coe_j] using hj
  · simpa [re, coe_i, coe_j] using hk

set_option backward.isDefEq.respectTransparency.types false in
private theorem exists_j (x : SU2) (h : x.re = 0) (hi : (i * x).re = 0) :
    ∃ b : SU2, b * i * b⁻¹ = i ∧ b * j * b⁻¹ = x := by
  change (x : ℍ).re = 0 at h
  have hi' : (x : ℍ).imI = 0 := by simpa [re, coe_i] using hi
  let c : ℂ := ⟨(x : ℍ).imJ, (x : ℍ).imK⟩
  have hc : ‖c‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simpa [c, sq, Quaternion.normSq_def', h, hi', Complex.normSq_apply] using x.normSq_coe
  let z : Circle := ⟨c, by
    change dist c 0 = 1
    rw [dist_zero_right]
    nlinarith [norm_nonneg c]⟩
  have hz : torus z * j = x := by
    apply ext
    ext <;> simp [z, c, coe_j, h, hi']
  obtain ⟨t, ht⟩ := Circle.exp_surjective z
  let w := Circle.exp (t/2)
  have hw : w * w = z := by rw [← ht, ← Circle.exp_add, add_halves]
  refine ⟨torus w, mul_inv_eq_iff_eq_mul.mpr (ext ?_), ?_⟩
  · ext <;> simp [coe_i]
  · rw [mul_assoc, ← map_inv, j_mul_torus, map_inv, inv_inv, ← mul_assoc, ← map_mul, hw, hz]

private theorem exists_pair (hf : Surjective f) :
    ∃ a, a * i * a⁻¹ = f i ∧ a * j * a⁻¹ = f j := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_iff_re.mpr (re_map f hf i).symm)
  let x := c⁻¹ * f j * (c⁻¹)⁻¹
  have h : x.re = 0 := by rw [re_conj, re_map f hf, re_j]
  have hi : (i * x).re = 0 := by
    have e : i * x = c⁻¹ * f (i * j) * (c⁻¹)⁻¹ := by
      rw [map_mul, ← hc]
      dsimp [x]
      group
    rw [e, re_conj, re_map f hf]
    simp [re, coe_i, coe_j]
  obtain ⟨b, hbi, hbj⟩ := exists_j x h hi
  refine ⟨c * b, ?_, ?_⟩
  · rw [mul_inv_rev, mul_assoc c b, ← mul_assoc _ _ c⁻¹, mul_assoc c, hbi, hc]
  · rw [mul_inv_rev, mul_assoc c b, ← mul_assoc _ _ c⁻¹, mul_assoc c, hbj]
    dsimp [x]
    group

/-- Surjective endomorphisms are inner. -/
theorem inner_of_surjective (hf : Surjective f) :
    ∃ a, ∀ x, f x = a * x * a⁻¹ := by
  obtain ⟨a, hi, hj⟩ := exists_pair f hf
  refine ⟨a, fun x => ?_⟩
  let y := a⁻¹ * f x * (a⁻¹)⁻¹
  suffices y = x by
    calc
      f x = a * y * a⁻¹ := by dsimp [y]; group
      _ = _ := by rw [this]
  have h u (hu : a * u * a⁻¹ = f u) : (u * y).re = (u * x).re := by
    have e : u * y = a⁻¹ * f (u * x) * (a⁻¹)⁻¹ := by
      rw [map_mul, ← hu]
      dsimp [y]
      group
    rw [e, re_conj, re_map f hf]
  refine re_ext ?_ (h i hi) (h j hj) (h _ ?_)
  · rw [re_conj, re_map f hf]
  · rw [map_mul, ← hi, ← hj]
    group

end OAI.NumberTheory.Langlands.SU2
