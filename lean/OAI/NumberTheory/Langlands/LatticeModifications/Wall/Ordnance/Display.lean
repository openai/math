module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cell
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Nice.Pennon

/-!
# Deploying a rig
At actual tag parameters allowed by the ordnance, we deploy using
the *same* model, special action, vertical fee lines and special-fiber
linearizations. For reframing use the offset action (`FlexLift`).
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG Model

variable {R : Roster} {S : Shape R} {A : Ordnance S}

/-- Use with action laws in `Offset` and `Pennon`. -/
theorem Cell.deployment {O : Layer S} (X : A.Cell O) :
    ∃ s : X.M.FlexLift A.N, ∀ L : VLine X.M.param, Nonempty (Pennon s L) := by
  obtain ⟨_,⟨s⟩⟩ := X.loose
  exact ⟨s.toFlex,X.nice.pennon s⟩

theorem Rig.deployment (X : A.Rig) :
    ∃ s : X.M.FlexLift A.N, ∀ L : VLine X.M.param, Nonempty (Pennon s L) :=
  X.cell.deployment

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
