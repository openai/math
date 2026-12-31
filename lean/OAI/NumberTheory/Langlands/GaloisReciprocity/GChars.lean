module

public import OAI.NumberTheory.Langlands.GlobalDefs

import OAI.NumberTheory.Langlands.HeckeUnitary
import OAI.NumberTheory.Langlands.GaloisReciprocity.Parting.CharactersClosure

/-!
Grunwald–Wang as used in the manuscript.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Langlands

variable {F : Type} [Field F] [NumberField F]

/-- Manuscript Lemma g-characters. -/
public theorem g_characters
    (S : Finset (Place F)) {m : ℕ} (hm : 0 < m)
    (ψ : (v : S) → LocalChar v.val.Comp)
    (bounds : ∀ v, ψ v ^ m = 1) :
    ∃ χ : HeckeChar F, χ ^ (2 * m) = 1 ∧ ∀ v : S, χ.localComponent v.val = ψ v := by
  have hb (v : S) (x) : ψ v x ^ m = 1 := by
    simpa using DFunLike.congr_fun (bounds v) x
  have hu (v) : (ψ v).IsUnitary := fun x ↦ by
    apply pow_left_strictMonoOn₀ hm.ne' |>.injOn (norm_nonneg _) (show 0 ≤ (1 : ℝ) from zero_le_one)
    simpa using congrArg (fun z : ℂˣ ↦ ‖(z : ℂ)‖) (hb v x)
  obtain ⟨χ, finite, e⟩ := Parting.characters hm _ Subtype.val_injective
    (fun v ↦ (hu v).toDual) (fun v x ↦ Subtype.ext (congrArg Units.val (hb v x)))
  refine ⟨PontryaginDual.toUnits χ, ContinuousMonoidHom.ext (fun c ↦ ?_), ?_⟩
  · simp
    exact Units.ext (congrArg Subtype.val (finite c))
  · intro v
    exact ContinuousMonoidHom.ext (fun x ↦ Units.ext (congrArg Subtype.val (e v x)))

end OAI.NumberTheory.Langlands.GaloisReciprocity
