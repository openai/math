module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Fair
import OAI.NumberTheory.Langlands.FinLaw.Rare
import OAI.NumberTheory.Langlands.FinLaw.Stability

/-!
# Rare mismatches
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open Real FinLaw
variable {A B C : Type} [Finite A] [Nonempty A]

lemma rare_condEntropy (f : A → B) (g : A → C) (ok : A → Prop)
    (h : ∀ a, ok a → ∀ b, ok b → g a = g b → f a = f b) :
    (unif A).condEntropy f g ≤ (unif A).prob {a | ¬ok a} * (1 + Real.log (Nat.card A)) := by
  classical
  let z a := if ok a then none else some a
  apply (condEntropy_pair_ge _ _ _ z).trans
  have hr : (unif A).Refines (fun a => (g a, z a)) f := by
    intro a _ b _ e
    obtain ⟨eg,ez⟩ := Prod.mk.inj e
    unfold z at ez
    split at ez <;> split at ez
    · exact h _ (by assumption) _ (by assumption) eg
    · contradiction
    · contradiction
    · rw [Option.some.inj ez]
  rw [(condEntropy_eq_zero_iff ..).mpr hr,zero_add]
  simpa [z] using unif_entropy_of_atom z none

lemma rare_fuzz {w : ℝ} (hw : 0 ≤ w) (f : A → B) (g : A → C) (ok : A → Prop)
    (h : ∀ a, ok a → ∀ b, ok b → (f a = f b ↔ g a = g b)) :
    fuzz w f g ≤ 2 * √(w * ((unif A).prob {a | ¬ok a} * (1 + Real.log (Nat.card A)))) := by
  rw [fuzz,two_mul]
  gcongr
  · exact rare_condEntropy _ _ _ (fun a ha b hb => (h a ha b hb).mpr)
  · exact rare_condEntropy _ _ _ (fun a ha b hb => (h a ha b hb).mp)


end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
