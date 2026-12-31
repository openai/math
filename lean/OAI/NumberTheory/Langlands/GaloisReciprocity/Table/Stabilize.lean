module

public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Set.Finite.Basic

/-!
# Simultaneously stabilizing finitely many hereditary properties.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

theorem stabilize {A X : Type} [Finite A] [Preorder X]
    (Good : X → Prop) (P : X → A → Prop)
    (down : ∀ x y, x ≤ y → ∀ a, P y a → P x a)
    (x : X) (hx : Good x) :
    ∃ y ≤ x, Good y ∧ ∀ a, ∀ z ≤ y, Good z → P z a → P y a := by
  suffices ∀ s : Set A, ∃ y ≤ x, Good y ∧ ∀ a ∈ s, ∀ z ≤ y, Good z → P z a → P y a by
    simpa only [Set.mem_univ, true_implies] using this Set.univ
  intro s
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => exact ⟨x, le_rfl, hx, by simp⟩
  | @insert a s _ _ IH =>
    obtain ⟨y, hy, gy, h⟩ := IH
    by_cases ha : ∃ z ≤ y, Good z ∧ P z a
    · obtain ⟨z, hz, gz, pz⟩ := ha
      refine ⟨z, hz.trans hy, gz, ?_⟩
      rintro b (rfl | hb) w hw gw pw
      · exact pz
      · exact down _ _ hz _ (h b hb w (hw.trans hz) gw pw)
    · refine ⟨y, hy, gy, ?_⟩
      rintro b (rfl | hb) w hw gw pw
      · exact (ha ⟨w, hw, gw, pw⟩).elim
      · exact h b hb w hw gw pw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
