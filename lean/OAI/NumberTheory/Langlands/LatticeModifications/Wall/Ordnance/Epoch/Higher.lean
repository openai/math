module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Epoch.Injective
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Darning.Needle

/-!
# Line relations at any higher level
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG
variable {R : Roster} {S : Shape R} {A : Ordnance S}

lemma Epoch.priceHigh_injective [ScreenAPI R] (e : A.Epoch) (pos : ∀ j, 0 < S.panelDim j)
    (l : ℕ) (hl : (1 : ℕ∞) ≤ l) :
    Function.Injective (fun w => EPicR.pull (S.forgetMap hl) (S.widthPrice w)) := by
  obtain ⟨_, u⟩ := ScreenAPI.any A.D S
  obtain ⟨X, -, v⟩ := e.armed.above_screen u l
  have h : (l : ℕ∞) ≤ X.O.level := by exact_mod_cast v
  intro a b eq
  apply e.hrz_injective pos X
  rw [Farm.hrz, Darning.horizon_low _ h hl, Darning.horizon_low _ h hl]
  exact congrArg _ eq

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
