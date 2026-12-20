module

public import OAI.NumberTheory.RankCircuits.Scene.Ballast
public import OAI.NumberTheory.RankCircuits.Scene.Entropy
public import OAI.NumberTheory.RankCircuits.DeskTheory.Harvest
public import OAI.NumberTheory.RankCircuits.Sharp.Target

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory

/-- Fan and fully stocked pressure desks, with packets (in fields containing i). -/
def Flourish : Prop :=
  ∃ S T : Scene,
    (∀ (A : Type) [Finite A] [Nonempty A], Nonempty (S.Entropy A)) ∧
    (∀ k, Nonempty (S.Ballast T k)) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
      (∃ i : F, i^2 = -1) →
        ∃ P : Setup F T, Laws P ∧ Harvest P ∧ Packets P C

end OAI.NumberTheory.RankCircuits.Sharp
