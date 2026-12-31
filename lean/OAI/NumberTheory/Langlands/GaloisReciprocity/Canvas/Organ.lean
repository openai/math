module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Realize
public import Mathlib.Analysis.Complex.Basic

/-!
# The arch harmonic calibration

Given vectors v on the circle with Gram kernel a sum of Fourier characters,
realize the vectors themselves as sums of vectors times these characters.
Only the real part of the Gram kernel matters, so use real vectors for v.
On every other copy satisfying the same Gram relation, the calibration
will work up to a rotation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Matrix
open scoped ComplexConjugate

open scoped RealInnerProductSpace

variable {n r : ℕ}

def spectrum (m : Fin n → ℤ) (z : ℂ) : ℝ :=
  (∑ k, z ^ m k).re

lemma spectrum_one (m : Fin n → ℤ) : spectrum m 1 = n := by simp [spectrum]

structure Organ (r : ℕ) (m : Fin n → ℤ) where
  ω : Fin n → Fin r → ℂ
  wave : ℂ → Point r
  coord {z} : ‖z‖ = 1 → ∀ i, wave z i = ∑ k, (z ^ m k * ω k i).re
  dot {z w} : ‖z‖ = 1 → ‖w‖ = 1 → ⟪wave z, wave w⟫ = spectrum m (z⁻¹ * w)

namespace Organ

private abbrev C (n : ℕ) := EuclideanSpace ℂ (Fin n)
private def pipe (m : Fin n → ℤ) (z : ℂ) : C n :=
  WithLp.toLp 2 (fun k => z ^ m k)

variable {m : Fin n → ℤ} {z w : ℂ}

private lemma gram (m : Fin n → ℤ) {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) :
    ⟪pipe m z, pipe m w⟫ = spectrum m (z⁻¹ * w) := by
  rw [pipe, pipe, complex_gram, spectrum, Complex.inv_eq_conj hz]
  simp_rw [mul_zpow, map_zpow₀]

private lemma matrix (L : C n →ₗ[ℝ] Point r) :
    ∃ ω : Fin n → Fin r → ℂ, ∀ v i, L v i = ∑ k, (v k * ω k i).re := by
  let ξ (i : Fin r) : C n →L[ℝ] ℝ :=
    (PiLp.proj 2 _ i).comp L.toContinuousLinearMap
  let a i := (InnerProductSpace.toDual ℝ _).symm (ξ i)
  refine ⟨fun k i => conj (a i k), fun v i => ?_⟩
  calc
    L v i = ⟪a i, v⟫ := by change ξ i v = _; rw [← InnerProductSpace.toDual_symm_apply]
    _ = (∑ k, conj (a i k) * v k).re := complex_gram _ _
    _ = _ := by simp [mul_comm]

/-- Calibrate real target directions from their restriction along a single
archimedean orbit parametrizing the unit circle. -/
lemma exists_of_orbit {ι : Type} (c : ι → ℂ) (v : ι → Point r)
    (hc : ∀ i, ‖c i‖ = 1) (hs : ∀ z : ℂ, ‖z‖ = 1 → ∃ i, c i = z)
    (h : ∀ i j, ⟪v i, v j⟫ = spectrum m ((c i)⁻¹ * c j)) :
    Nonempty (Organ r m) := by
  obtain ⟨L, hL⟩ := gram_linear (x := pipe m ∘ c) (y := v)
    (fun i j => (gram m (hc i) _).trans (h _ _).symm)
  obtain ⟨ω, hω⟩ := matrix L
  replace hL : ∀ i, L (pipe m (c i)) = v i := hL
  refine ⟨⟨ω, fun z => L (pipe m z), fun {_} _ => hω _, ?_⟩⟩
  intro z w hz hw
  obtain ⟨i, rfl⟩ := hs z hz
  obtain ⟨j, rfl⟩ := hs w hw
  rw [hL, hL, h]

variable (O : Organ r m)

lemma wave_norm (hz : ‖z‖ = 1) : ‖O.wave z‖ = Real.sqrt n := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  rw [norm_eq_sqrt_real_inner, O.dot hz hz, inv_mul_cancel₀ hn, spectrum_one]

lemma wave_move (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ k, ‖z ^ m k - w ^ m k‖ ≤ δ) :
    ‖O.wave z - O.wave w‖ ≤ Real.sqrt n * δ := by
  suffices ‖pipe m z - pipe m w‖ ≤ Real.sqrt n * δ by
    simpa only [norm_eq_sqrt_real_inner, inner_sub_left, inner_sub_right, O.dot hz hz,
      O.dot hw hw, O.dot hz hw, O.dot hw hz, gram m hz, gram m hw] using this
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ Real.sqrt (∑ _k : Fin n, δ ^ 2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (h k) _)
    _ = _ := by
      simp [Real.sqrt_mul, Real.sqrt_sq hδ]

lemma scaled (s : ℝ) (hz : ‖z‖ = 1) (i : Fin r) :
    (s • O.wave z) i = ∑ k, ((s : ℂ) * z ^ m k * O.ω k i).re := by
  change s * O.wave z i = _
  rw [O.coord hz, Finset.mul_sum]
  simp [mul_assoc]

lemma scaled_inv (s : ℝ) (hz : ‖z‖ = 1) (i : Fin r) :
    (s⁻¹ • O.wave z) i = ∑ k, (((s : ℂ) * z ^ m k)⁻¹ * conj (O.ω k i)).re := by
  rw [O.scaled _ hz]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.conj_re, map_mul, map_mul, map_zpow₀, Complex.conj_ofReal,
    Complex.ofReal_inv, mul_inv, ← Complex.inv_eq_conj hz, inv_zpow]

lemma rotation {ι : Type} (c : ι → ℂ) (v : ι → Point r)
    (hc : ∀ i, ‖c i‖ = 1)
    (h : ∀ i j, ⟪v i, v j⟫ = spectrum m ((c i)⁻¹ * c j)) :
    ∃ U : Point r →ₗᵢ[ℝ] Point r, ∀ i, U (O.wave (c i)) = v i := by
  exact gram_rotate (by intro i j; rw [O.dot (hc _) (hc _), h])

lemma rotation_perturb (U : Point r →ₗᵢ[ℝ] Point r)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ k, ‖z ^ m k - w ^ m k‖ ≤ δ)
    {v v' : Point r} (hv : ‖v - v'‖ ≤ δ) (hU : U (O.wave w) = v')
    (s : ℝ) :
    ‖U (s • O.wave z) - s • v‖ ≤ |s| * ((Real.sqrt n + 1) * δ) := by
  rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ v' _).trans ?_
  rw [norm_sub_rev v' v, add_mul, one_mul]
  refine add_le_add ?_ hv
  rw [← hU, ← map_sub, U.norm_map]
  exact O.wave_move hz hw hδ h

end Organ

end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
