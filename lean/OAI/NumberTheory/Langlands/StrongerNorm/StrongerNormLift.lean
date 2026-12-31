module

public import OAI.NumberTheory.Langlands.StrongerNorm
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Lifting a bilinear map into a stronger-norm space -/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace OAI.NumberTheory.Langlands.StrongerNorm

variable {𝕜 E A B : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  {σ τ : 𝕜 →+* 𝕜} [RingHomIsometric τ]
  (p : StrongerNorm 𝕜 E) (f : A →SL[σ] B →SL[τ] E)
  (hf : ∀ a b, p.gauge (f a b) ≤ ‖a‖ₑ * ‖b‖ₑ)

/-- Lift a bilinear map satisfying an estimate in the stronger norm. -/
def lift₂ (hf : ∀ a b, p.gauge (f a b) ≤ ‖a‖ₑ * ‖b‖ₑ) :
    A →SL[σ] B →SL[τ] p.Space :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ σ τ
      (fun a b => ⟨f a b, (hf a b).trans_lt (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top)⟩)
      (by intros; ext; simp)
      (by intros; ext; simp [map_smulₛₗ])
      (by intros; ext; simp)
      (by intros; ext; simp [map_smulₛₗ]))
    1 fun a b => by
      rw [one_mul, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ENNReal.ofReal_mul (norm_nonneg _)]
      rw [ofReal_norm, ofReal_norm, ofReal_norm, Space.enorm_eq]
      exact hf a b

@[simp] theorem val_lift₂ (a : A) (b : B) : (p.lift₂ f hf a b).val = f a b := rfl

theorem norm_lift₂_le : ‖p.lift₂ f hf‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end OAI.NumberTheory.Langlands.StrongerNorm
