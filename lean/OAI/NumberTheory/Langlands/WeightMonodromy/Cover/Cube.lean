module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Cover.Tail
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Fourier covering for rings of integers

Use integral-basis coordinates to pass to a torus. Dual coordinates are
the embeddings of combinations of the trace-dual basis. Product separation
is deduced directly by taking a determinant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Cover

open NumberField Module
open scoped Classical ComplexConjugate

variable (K : Type*) [Field K] [NumberField K]
local notation "E" => (K →+* ℂ)
local notation "D" => rootDiscr K

lemma rd_nonneg : 0 ≤ D := by rw [rootDiscr_def]; positivity

def bas : Basis E ℚ K := (integralBasis K).reindex (equivReindex K).symm

def intBas : Basis E ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex (equivReindex K).symm

variable {K}

lemma coe_intBas (i : E) : (intBas K i : K) = bas K i := by
  simp [intBas, bas, integralBasis_apply]

lemma mat_entry (i σ : E) : basisMatrix K i σ = σ (bas K i) := by
  simp [basisMatrix, bas]

lemma trace_sum (x : K) : (∑ σ : E, σ x) = algebraMap ℚ ℂ (Algebra.trace ℚ K x) := by
  rw [trace_eq_sum_embeddings]
  exact (RingHom.equivRatAlgHom K ℂ).sum_comp (fun σ => σ x)

lemma duality (σ τ : E) :
    (∑ i, σ (bas K i) * τ ((bas K).traceDual i)) = if τ = σ then 1 else 0 := by
  let n : Matrix E E ℂ := Matrix.of (fun τ i => τ ((bas K).traceDual i))
  have h : basisMatrix K * n = 1 := by
    ext i j
    simp only [Matrix.mul_apply, mat_entry]
    simp only [n, Matrix.of_apply, ← map_mul, trace_sum, Matrix.one_apply,
      Basis.trace_mul_traceDual, apply_ite (algebraMap ℚ ℂ), map_one, map_zero]
  have h' := congrArg (fun m : Matrix E E ℂ => m τ σ) (mul_eq_one_comm.mp h)
  simp only [Matrix.mul_apply, mat_entry] at h'
  simpa only [n, Matrix.of_apply, Matrix.one_apply, mul_comm] using h'

def dual (k : E → ℤ) : K := ∑ i, k i • (bas K).traceDual i

lemma trace_dual (k : E → ℤ) (i : E) :
    Algebra.trace ℚ K (dual k * bas K i) = k i := by
  simp only [dual, Finset.sum_mul, smul_mul_assoc, map_sum, map_zsmul,
    Basis.trace_traceDual_mul]
  simp

lemma integral_pair (k : E → ℤ) (x : 𝓞 K) :
    ∃ z : ℤ, Algebra.trace ℚ K (dual k * (x : K)) = z := by
  let r := (intBas K).repr x
  have ex : (x : K) = ∑ i, r i • bas K i := by
    simpa only [map_sum, map_zsmul, coe_intBas] using
      (congrArg (algebraMap (𝓞 K) K) ((intBas K).sum_repr x).symm)
  refine ⟨∑ i, r i * k i, ?_⟩
  simp only [ex, Finset.mul_sum, mul_smul_comm, map_sum, map_zsmul,
    trace_dual, Int.cast_sum, Int.cast_mul]
  simp


open scoped Matrix

lemma integral_det (k : E → ℤ) :
    ∃ z : ℤ, (discr K : ℂ) * (∏ σ : E, σ (dual k)) = z := by
  let m := basisMatrix K * Matrix.diagonal (fun σ : E => σ (dual k)) * (basisMatrix K)ᵀ
  have hm (i j : E) : ∃ z : ℤ, m i j = z := by
    obtain ⟨z, hz⟩ := integral_pair k (intBas K i * intBas K j)
    change Algebra.trace ℚ K (dual k * ((intBas K i : K) * intBas K j)) = z at hz
    rw [coe_intBas, coe_intBas] at hz
    refine ⟨z, ?_⟩
    unfold m
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, mat_entry]
    rw [← map_intCast (algebraMap ℚ ℂ) z, ← hz, ← trace_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_mul]
    ring
  choose z hz using hm
  have he : m = (Int.castRingHom ℂ).mapMatrix (Matrix.of z) := Matrix.ext hz
  refine ⟨(Matrix.of z).det, ?_⟩
  calc
    _ = m.det := by
      simp only [m, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
        discr_eq_basisMatrix_det_sq]
      ring
    _ = _ := by rw [he, ← RingHom.map_det]; rfl

def freq (k : E → ℤ) (σ : E) : ℂ := (D : ℂ) * σ (dual k)

lemma scale_pow :
    ‖(D : ℂ)‖ ^ Fintype.card E = ‖(discr K : ℂ)‖ := by
  rw [Complex.norm_real, Real.norm_of_nonneg (rd_nonneg _),
      Embeddings.card, rootDiscr_def,
      Real.rpow_inv_natCast_pow (by positivity) Module.finrank_pos.ne']
  simp

lemma sep_zero {k : E → ℤ} (hk : k ≠ 0) : 1 ≤ ∏ σ, ‖freq k σ‖ := by
  obtain ⟨z, hz⟩ := integral_det k
  have hd : dual k ≠ 0 := by
    intro h
    apply hk
    ext i
    simpa [h] using (trace_dual k i).symm
  have hn : z ≠ 0 := by
    have : (z : ℂ) ≠ 0 := by
      rw [← hz]
      exact mul_ne_zero (Int.cast_ne_zero.mpr (discr_ne_zero K))
        (Finset.prod_ne_zero_iff.mpr fun σ _ => (map_ne_zero σ).mpr hd)
    exact Int.cast_ne_zero.mp this
  simp only [freq, norm_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [scale_pow, ← norm_prod, ← norm_mul, hz, Complex.norm_intCast]
  exact_mod_cast (show (1 : ℤ) ≤ |z| from abs_pos.mpr hn)

lemma sep {k k' : E → ℤ} (ne : k ≠ k') : 1 ≤ ∏ σ, ‖freq k σ - freq k' σ‖ := by
  refine (sep_zero (sub_ne_zero.mpr ne)).trans_eq (Finset.prod_congr rfl fun σ _ => ?_)
  have hd : dual (k - k') = dual k - dual k' := by
    simp only [dual, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [freq, freq, freq, hd, map_sub, mul_sub]

def segments (K : Type*) [Field K] [NumberField K] (j : Slots (K →+* ℂ)) (i : K →+* ℂ) : ℝ :=
  B * rootDiscr K * part (j.1.1 ((bas K).traceDual i)) j.1.2

lemma dot (k : E → ℤ) (j : Slots E) :
    (∑ i, k i * segments K j i) = B * part (freq k j.1.1) j.1.2 := by
  rcases j with ⟨⟨σ, b⟩, h⟩
  cases b <;> simp [segments, freq, part, dual, Complex.re_sum, Complex.im_sum, Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma raw_cover (r : E → ℝ) :
    ∃ t : Slots E → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i, ∃ k : ℤ, r i - k = ∑ j, t j * segments K j i := by
  obtain ⟨t, ht, he⟩ := covers freq (segments K) (by ext; simp [freq, dual])
    (fun _ _ => sep) dot (fun i => ↑(r i))
  refine ⟨t, ht, fun i => ?_⟩
  have h : (↑(r i - ∑ j, t j * segments K j i) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact congrFun he.symm i
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  rw [zsmul_one] at hk
  exact ⟨k, by linarith⟩

def points (t : Slots E → ℝ) (σ : E) : ℂ :=
  ↑(B * D) * ∑ h, ((t ((σ, true), h) : ℂ) - t ((σ, false), h) * Complex.I)

lemma norm_points {t : Slots E → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) (σ : E) :
    ‖points t σ‖ ≤ 6 * B * D := by
  have hn (j) : ‖(t j : ℂ)‖ ≤ 1 := by
    simpa [abs_of_nonneg (ht j).1] using (ht j).2
  have hp := mul_nonneg B_pos.le (rd_nonneg K)
  rw [points, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp,
    show 6 * B * D = B * D * ∑ _ : Fin 3, (1 + 1 : ℝ) by simp; ring]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans ?_) hp
  refine Finset.sum_le_sum fun h _ => (norm_sub_le ..).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one]
  exact add_le_add (hn _) (hn _)

def coords (z : E → ℂ) (i : E) : ℂ :=
  ∑ τ : E, τ ((bas K).traceDual i) * z τ

lemma eval_coords (z : E → ℂ) (σ : E) :
    ∑ i, σ (bas K i) * coords z i = z σ := by
  simp_rw [coords, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, duality]
  simp

lemma eval_re (z : E → ℂ) (σ : E) :
    2 * (∑ i, σ (bas K i) * (coords z i).re) = z σ + conj (z (ComplexEmbedding.conjugate σ)) := by
  rw [← eval_coords z σ, ← eval_coords z (ComplexEmbedding.conjugate σ),
    Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  change _ = _ + conj (conj (σ (bas K i))) * _
  rw [starRingEnd_self_apply, ← mul_add, Complex.add_conj]
  push_cast
  ring

lemma coords_points (t : Slots E → ℝ) (i : E) :
    (coords (points t) i).re = ∑ j, t j * segments K j i := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, coords, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_bool, ← Finset.sum_add_distrib, points, Finset.mul_sum,
    Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [segments, part]
  ring

theorem cube (x : K) : ∃ y : 𝓞 K, ∀ σ : E, ‖σ (x - y)‖ ≤ 6 * B * D := by
  let r := (bas K).repr x
  obtain ⟨t, ht, h⟩ := raw_cover (fun i => (r i : ℝ))
  choose k hk using h
  let y : 𝓞 K := ∑ i, k i • intBas K i
  have hy : (y : K) = ∑ i, k i • bas K i := by
    change algebraMap (𝓞 K) K (∑ i, k i • intBas K i) = _
    simp only [map_sum, map_zsmul, coe_intBas]
  refine ⟨y, fun σ => ?_⟩
  have e : σ (x - y) = ∑ i, σ (bas K i) * (coords (points t) i).re := by
    have hx : x = ∑ i, r i • bas K i := ((bas K).sum_repr x).symm
    rw [hy, hx, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coords_points, ← hk, map_sub, map_rat_smul, map_zsmul,
      Rat.smul_def, zsmul_eq_mul]
    push_cast
    ring
  have he := eval_re (points t) σ
  rw [← e] at he
  have ht' := norm_add_le (points t σ) (conj (points t (ComplexEmbedding.conjugate σ)))
  rw [← he, norm_mul, Complex.norm_conj, Complex.norm_ofNat] at ht'
  linarith [norm_points ht σ, norm_points ht (ComplexEmbedding.conjugate σ)]

end OAI.NumberTheory.Langlands.WeightMonodromy.Cover
