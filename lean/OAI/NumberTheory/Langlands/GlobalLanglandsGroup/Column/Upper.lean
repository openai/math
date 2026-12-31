module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column.Lower
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Upper bound on reflected mass

For a chosen base row test with compact Fourier support, modulation by sampled
columns confines Fourier support **after scaling**. The resulting uniform theta
estimate gives the requisite mass bound.

Here the scaled element includes a rational scalar, but we can absorb this
directly as estimates are uniform at each determinant norm.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column

open Filter _root_.MeasureTheory MGL
open scoped ENNReal Pointwise

/-! ## Elementary exponential estimate -/

local notation "E" x:max => ENNReal.ofReal (Real.exp x)

private lemma exp_neg_abs : (∫⁻ x : ℝ, E (-|x|)) ≠ ⊤ := by
  let f (x : ℝ) := Real.exp (-|x|)
  have h₁ : IntegrableOn f (Set.Iic 0) :=
    (integrableOn_exp_Iic 0).congr_fun
      (fun x hx => by simp [f, abs_of_nonpos (show x ≤ 0 from hx)]) measurableSet_Iic
  have h₂ : IntegrableOn f (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_fun
      (fun x hx => by simp [f, abs_of_pos (show 0 < x from hx)]) measurableSet_Ioi
  have h : Integrable f := by simpa using h₁.union h₂
  exact h.lintegral_lt_top.ne

private lemma exp_bound {x u p C : ℝ} {z : ℂ}
    (h₁ : ‖z‖ * Real.exp ((x-u)*((p-1)/2)) ≤ C)
    (h₂ : ‖z‖ * Real.exp ((x-u)*((p+1)/2)) ≤ C) :
    ‖z‖ₑ ^ 2 * E (p*x) ≤ E (-|x-u|) * (ENNReal.ofReal (C^2) * E (p*u)) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hh : ‖z‖ * Real.exp ((p*x - p*u + |x-u|)/2) ≤ C := by
    rcases le_total x u with h|h
    · rwa [abs_of_nonpos (sub_nonpos.mpr h), show (p*x-p*u + -(x-u))/2 =
        (x-u)*((p-1)/2) by ring]
    · rwa [abs_of_nonneg (sub_nonneg.mpr h), show (p*x-p*u + (x-u))/2 =
        (x-u)*((p+1)/2) by ring]
  calc
    _ = Real.exp (-|x-u|) *
        ((‖z‖ * Real.exp ((p*x - p*u + |x-u|)/2))^2 * Real.exp (p*u)) := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_left_comm,
            ← Real.exp_add]
          ring_nf
    _ ≤ _ := by gcongr

private lemma mass_bound {T G : Type} [MeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (a : T → ℝ → G → ℂ) (u : T → ℝ)
    (h : ∀ᶠ s : ℝ in atTop, ∃ C, ∀ t x g, ‖a t x g‖ * Real.exp ((x-u t)*s) ≤ C) :
    ∀ᶠ p : ℝ in atTop, ∃ d, d ≠ ⊤ ∧ ∀ t, mass μ (a t) p ≤ d * E (p*u t) := by
  have ht (b : ℝ) : Tendsto (fun p => (p+b)/2) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_id).atTop_div_const (by norm_num)
  filter_upwards [(ht (-1)).eventually h, (ht 1).eventually h] with p hp₁ hp₂
  obtain ⟨C₁,h₁⟩ := hp₁
  obtain ⟨C₂,h₂⟩ := hp₂
  let c := ENNReal.ofReal ((max C₁ C₂)^2)
  refine ⟨(∫⁻ x : ℝ, E (-|x|)) * (c * μ Set.univ), ENNReal.mul_ne_top exp_neg_abs
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), fun t => ?_⟩
  calc
    _ ≤ ∫⁻ x, ∫⁻ (_ : G), E (-|x-u t|) * (c * E (p*u t)) ∂μ :=
      lintegral_mono fun x => lintegral_mono fun g =>
        exp_bound ((h₁ t x g).trans (le_max_left _ _)) ((h₂ t x g).trans (le_max_right _ _))
    _ = _ := by
      simp_rw [lintegral_const, mul_assoc]
      rw [lintegral_mul_const _ (by fun_prop), lintegral_sub_right_eq_self (fun x => E (-|x|))]
      ac_rfl

/-! ## Theta scaling -/

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
    {ψ : AddCharacter (Adele F)} {W : MGL n (Adele F) → ℂ}
    {Φ : (Fin n → Adele F) → ℂ}

local notation "G" => MGL n (Adele F)
local notation "A" => Fin n → Adele F

lemma fourier_modulate (ψ : AddCharacter (Adele F)) (Φ : A → ℂ) (y z : A) :
    ψ.fourierGlobalVec (modulate ψ Φ y) z = ψ.fourierGlobalVec Φ (z+y) := by
  simp only [AddCharacter.fourierGlobalVec, AddCharacter.fourierVecWith,
    dotProduct_add, ψ.map_add, Circle.coe_mul, modulate]
  simp_rw [mul_assoc, mul_comm (Φ _)]

/-- Uniform estimate with rows supported in a compact set. -/
structure Cutoff (W : G → ℂ) : Prop where
  central (z : Idele F) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, W (g * scalar (Fin n) z) = c * W g
  bound (L : Set A) (hL : IsCompact L) (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ s : ℝ in atTop, ∃ C : ℝ, ∀ f : A → ℂ, Function.support f ⊆ L → (∀ z, ‖f z‖ ≤ B) →
      ∀ g, ‖theta W f g‖ * detNorm g ^ s ≤ C

lemma theta_scale (hw : Cutoff W) (z : Idele F) (g : G) :
    ‖theta W Φ g‖ =
      ‖theta W (fun x => Φ (z.val • x)) (g * scalar (Fin n) z⁻¹)‖ := by
  obtain ⟨c, hc, he⟩ := hw.central z⁻¹
  simp_rw [theta, nSeries, ← mul_assoc, he, row_scalar, smul_smul, Units.mul_inv,
    one_smul, mul_assoc, tsum_mul_left, norm_mul, hc, one_mul]

variable [NeZero n]

private lemma det_scale
    (hp : ∀ z : Fˣ, detNorm (scalar (Fin n) (Idele.principal F z)) = 1)
    (g : G) (x u : ℝ) (k : ℕ) :
    detNorm ((split n F (.ofAdd x) * centered g) * scalar (Fin n) (scale n F u k)⁻¹)
      = Real.exp (x-u) := by
  rw [map_mul, map_mul, detNorm_split, detNorm_centered, mul_one, scale, mul_inv_rev,
    inv_inv, map_mul, map_mul, hp, one_mul, ← D_neg,
    show scalar (Fin n) (D n F (-u)) = split n F (.ofAdd (-u)) from rfl, detNorm_split,
    ← Real.exp_add]
  rfl

private lemma common_support {Z K : Set A} (hz : IsCompact Z) (hk : IsCompact K)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ L : Set A, IsCompact L ∧ ∀ i : ℕ, ∀ k ∈ Finset.Icc 1 (N^i), ∀ z ∈ Z, ∀ w,
      (scale n F (rate n F N*i) k).val • (w+z) ∈ K → w ∈ L := by
  let b (p : Adele F × (Fin n → Adele F) × (Fin n → Adele F)) := p.1 • p.2.1 - p.2.2
  refine ⟨b '' _, ((compact_box F).prod (hk.prod hz)).image
    ((continuous_fst.smul continuous_snd.fst).sub continuous_snd.snd), fun i k hk z hz w hw =>
    ⟨(_,_,_), ⟨inv_scale_mem n F hN i hk, hw, hz⟩, ?_⟩⟩
  simp [b, smul_smul]

lemma reflected_upper [IsFiniteMeasure (autoMeasure n F)]
    (hw : Cutoff W) (hp : ∀ z : Fˣ, detNorm (scalar (Fin n) (Idele.principal F z)) = 1)
    (hc : Continuous (ψ.fourierGlobalVec Φ)) (hk : HasCompactSupport (ψ.fourierGlobalVec Φ)) :
    Upper (fun y => wave W (ψ.fourierGlobalVec (modulate ψ Φ y))) := by
  intro Z hz N hN
  obtain ⟨B, hb⟩ := hc.bounded_above_of_compact_support hk
  obtain ⟨L, hL, he⟩ := common_support hz hk hN
  let T := Σ i : ℕ, {k // k ∈ Finset.Icc 1 (N^i)} × Z
  let u (t : T) := rate n F N*t.1
  let f (t : T) := ψ.fourierGlobalVec (modulate ψ Φ (sample (u t) t.2.1 t.2.2))
  have h : ∀ᶠ s : ℝ in atTop, ∃ C, ∀ t x g,
      ‖wave W (f t) x g‖ * Real.exp ((x-u t)*s) ≤ C := by
    filter_upwards [hw.bound L hL B ((norm_nonneg _).trans (hb 0))] with s H
    obtain ⟨C, hC⟩ := H
    refine ⟨C, fun t x g => ?_⟩
    rw [wave, theta_scale hw (scale n F (u t) t.2.1.val), Real.exp_mul,
      ← det_scale hp g x (u t) t.2.1.val]
    refine hC _ ?_ (fun w => ?_) _
    · intro w hw
      refine he t.1 t.2.1 t.2.1.prop t.2.2 t.2.2.prop w (subset_tsupport _ ?_)
      change f t _ ≠ 0 at hw
      simp only [f, fourier_modulate] at hw
      rw [smul_add]
      exact hw
    · simp only [f, fourier_modulate]
      exact hb _
  filter_upwards [mass_bound (autoMeasure n F) (fun t => wave W (f t)) u h] with p hp
  obtain ⟨d, hd, hm⟩ := hp
  exact ⟨d, hd, fun i k hk z hz => hm ⟨i,⟨k,hk⟩,⟨z,hz⟩⟩⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column
