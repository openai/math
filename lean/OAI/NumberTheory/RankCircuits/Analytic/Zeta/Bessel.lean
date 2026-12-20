module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import OAI.NumberTheory.RankCircuits.Cash

/-! Bessel inequality for an orthogonal family of waves. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma bessel_abstract {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq I] {V : ℝ} (hV : 0 < V) (w : I → E)
    (hw : ∀ i j, ⟪w i, w j⟫_ℂ = if i = j then (V:ℂ) else 0) (p : E) :
    ∑' i, ‖⟪w i, p⟫_ℂ‖^2 ≤ V * ‖p‖^2 := by
  have ho : Orthonormal ℂ (fun i ↦ (↑(√V) : ℂ)⁻¹ • w i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_smul_left, inner_smul_right, hw, map_inv₀, Complex.conj_ofReal]
    split
    · exact_mod_cast show (√V)⁻¹ * ((√V)⁻¹ * V) = 1 by cash
    · simp
  have h := ho.tsum_inner_products_le p
  simp_rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hV.le,
    tsum_mul_left] at h
  exact (inv_mul_le_iff₀ hV).mp h

lemma inner_two {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp _, hg.toLp _⟫_ℂ = ∫ x, g x * conj (f x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hx'
  rw [hx, hx', RCLike.inner_apply]

lemma norm_two {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp _‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← Complex.ofReal_inj, Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp _)).symm.trans ?_
  rw [inner_two,
    ← integral_complex_ofReal]
  simp_rw [Complex.mul_conj, Complex.sq_norm]

lemma bessel [DecidableEq I] {V : ℝ} (hV : 0 < V)
    (w : I → X → ℂ) (hw : ∀ i, MemLp (w i) 2 μ)
    (ho : ∀ i j, (∫ x, w j x * conj (w i x) ∂μ) = if i = j then (V:ℂ) else 0)
    (f : X → ℂ) (hf : MemLp f 2 μ) :
    ∑' i, ‖∫ x, f x * conj (w i x) ∂μ‖^2 ≤ V * ∫ x, ‖f x‖^2 ∂μ := by
  have h := bessel_abstract hV (fun i ↦ (hw i).toLp _)
    (fun i j ↦ (inner_two ..).trans (ho i j)) (hf.toLp _)
  simpa only [inner_two, norm_two] using h

end OAI.NumberTheory.RankCircuits.Zeta
