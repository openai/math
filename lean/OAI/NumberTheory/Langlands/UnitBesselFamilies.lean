module

public import OAI.NumberTheory.Langlands.Schatten.Basic

/-! # Unit Bessel families and ENNReal lemmas -/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Schatten

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable {ι ι' : Type*} {x : ι → E}

theorem _root_.OAI.NumberTheory.Langlands.Orthonormal.bessel (h : Orthonormal 𝕜 x) : Bessel 𝕜 x :=
  fun _ z => h.sum_inner_products_le z

theorem Bessel.comp (h : Bessel 𝕜 x) {e : ι' → ι} (he : Function.Injective e) :
    Bessel 𝕜 (x ∘ e) := by
  intro s z
  simpa [Finset.sum_map] using h (s.map ⟨e, he⟩) z

theorem bessel_iff [Fintype ι] :
    Bessel 𝕜 x ↔ ∀ z, ∑ i, ‖inner 𝕜 (x i) z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  refine ⟨fun h => h _, fun h s z => le_trans ?_ (h z)⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)

variable (𝕜) in
theorem bessel_one {x : E} (hx : ‖x‖ = 1) : Bessel 𝕜 (fun _ : Fin 1 => x) := by
  apply Orthonormal.bessel
  exact ⟨fun _ => hx, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩

/-! ## Utilities for extended norms -/

section enorm

variable {A : Type*} [SeminormedAddCommGroup A]

theorem enorm_sq (a : A) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem enorm_le_iff {a : A} {c : ℝ≥0∞} (h : c ≠ ⊤) :
    ‖a‖ₑ ≤ c ↔ ‖a‖ ≤ c.toReal := by
  rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal h]

theorem enorm_op_le {B : Type*} [SeminormedAddCommGroup B]
    [NormedSpace 𝕜 A] [NormedSpace 𝕜 B] {T : A →L[𝕜] B} {c : ℝ≥0∞}
    (h : ∀ a, ‖a‖ = 1 → ‖T a‖ₑ ≤ c) : ‖T‖ₑ ≤ c := by
  obtain rfl | hc := eq_or_ne c ⊤
  · exact le_top
  rw [enorm_le_iff hc]
  exact ContinuousLinearMap.opNorm_le_of_unit_norm ENNReal.toReal_nonneg fun a ha =>
    (enorm_le_iff hc).mp (h a ha)

theorem enorm_sq_pi [Fintype ι] (a : ι → A) :
    ‖WithLp.toLp 2 a‖ₑ ^ 2 = ∑ i, ‖a i‖ₑ ^ 2 := by
  simp_rw [enorm_sq]
  rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]

end enorm

theorem enorm_inner_symm (x y : E) : ‖inner 𝕜 x y‖ₑ = ‖inner 𝕜 y x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]

theorem Bessel.enorm (h : Bessel 𝕜 x) (s : Finset ι) (z : E) :
    ∑ i ∈ s, ‖inner 𝕜 (x i) z‖ₑ ^ 2 ≤ ‖z‖ₑ ^ 2 := by
  simp_rw [enorm_sq]
  rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  exact ENNReal.ofReal_le_ofReal (h s z)

theorem ennreal_sq_le_sq {a b : ℝ≥0∞} : a ^ 2 ≤ b ^ 2 ↔ a ≤ b :=
  ENNReal.pow_le_pow_left_iff (by decide)

end OAI.NumberTheory.Langlands.Schatten
