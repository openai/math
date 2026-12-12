module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffPath
public import OAI.NumberTheory.Transcendence.Geo.SA.EffCard
public import OAI.NumberTheory.Transcendence.Curves.Localization.CarrierSpec

/-! # Elementary computations for punctured planes -/

public section

namespace OAI.NumberTheory.Transcendence.Effective

open Curves Curves.Kernel

variable [ESABase]

/-- Effective segment membership. -/
@[effect] lemma esa.mem_segment :
    Can (ECODE X V, ALL [AddCommGroup V] [Module ℝ V],
      saEq V ⟶ₑ saAdd V ⟶ₑ saSMul ℝ V ⟶ₑ
      SAINPUT f g h : X → V, esa (fun x => f x ∈ segment ℝ (g x) (h x))) := by
  unfold segment
  esa_eff

@[effect] lemma esa.geometry :
    Can (ECODE X, ALL A : Finset ℂ, esa (fun z => z ∈ A) ⟶ₑ
      SAINPUT R : X → ℝ, esa (fun x => Geometry A (R x))) := by
  eff_intro' X A R
  eff_have := sa_card_finset ℂ A
  · eff
  · eff
  · eff
  esa_via fun x =>
    100 ≤ R x ∧ (A.card : ℝ) ≤ R x ∧
    (∀ a ∈ A, ‖a‖ ≤ R x / 4) ∧
    ∀ a b : ℂ, a ∈ A → b ∈ A → a ≠ b → 4 / R x ≤ dist a b
  · esa_eff
  · ext x
    exact ⟨fun ⟨h,i,j,k⟩ => ⟨h,i,j _,k _ _⟩, fun h =>
      ⟨h.large,h.card_le,fun _ => h.norm_le,fun _ _ => h.sep⟩⟩

@[effect] lemma can_segPathRep :
    Can (ECODE E, ALL [NormedAddCommGroup E] [NormedSpace ℝ E]
      (s : Set E) (x y : s) (h : segment ℝ x.val y.val ⊆ s),
      saAdd E ⟶ₑ saSMul ℝ E ⟶ₑ esaC x ⟶ₑ esaC y ⟶ₑ
      getE (segPathRep x y h)) := by
  eff_intro' E s x y h
  eff_change esa (fun t => (segPathRep x y h t).val)
  simp only [segPathRep_apply, Path.segment_apply, AffineMap.lineMap_apply_module]
  esa_eff

lemma can_polygon :
    Can (ALL A : Finset ℂ, INPUT n : ℕ,
      ALL (v : Fin (n+1) → U A)
        (_ : ∀ i : Fin n, segment ℝ (v i.castSucc).val (v i.succ).val ⊆ U A),
      esaC v ⟶ₑ getE (polygon v)) := by
  eff_intro' A n v h
  rw [polygon_eq_concat v h]
  esa_eff

@[effect] lemma esa.mem_U :
    Can (ECODE X, ALL A : Finset ℂ, esa (fun z => z ∈ A) ⟶ₑ
      SAINPUT f : X → ℂ, esa (fun x => f x ∈ U A)) := by
  eff_intro' X A f
  eff_change esa (fun x => ¬ f x ∈ A)
  esa_eff

end OAI.NumberTheory.Transcendence.Effective
