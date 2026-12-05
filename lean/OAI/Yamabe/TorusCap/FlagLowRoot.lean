module

public import OAI.Yamabe.TorusCap.FlagEuler
public import OAI.Yamabe.TorusCap.LowModes.LowRepresentation
public import OAI.Yamabe.Gauge.ActionOperations

namespace OAI

set_option autoImplicit false

public section
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge

namespace Yamabe.TorusCap

variable
    {G H : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    {t : TorusAngles}
    {πb : G →G CentralizerGroup t.roots} {inc : H →G G} {τ : H →G CentralizerGroup ∅}

/-- Euler comparison for the low-root row. -/
theorem FlagSide.eulerZLow
    (side : FlagSide πb inc τ) :
    Nonempty (EulerProblem inc ((LowModes.lowTransverseRepresentation t).pull τ) (2 ^ t.roots.card)) := by
  refine side.euler _ (.refl ..) (fun i => (LowModes.lowerAxis t i).coeff) ?_ 2 (.inr rfl) ?_ ?_
  · intro i j h
    have : j.val ≠ i.val := fun e => h (Subtype.ext e)
    simp [LowModes.lowerAxis, Axis.coeff, this]
  · intro i
    simp only [LowModes.lowerAxis, Axis.coeff, ↓reduceIte]
    split <;> decide
  · intro h d hd v i
    change ((LowModes.lowTransverseRepresentation t).lin (τ h) v) i = _ * v i
    rw [hd]
    simp [LowModes.lowTransverseRepresentation, LowModes.transverseCharacter, Axis.tchar_diag, Axis.char]

end Yamabe.TorusCap

end

end OAI
