module

public import OAI.Yamabe.TorusCap.FlagEuler
public import OAI.Yamabe.TorusCap.LowModes.LowRepresentation
public import OAI.Yamabe.Gauge.ActionOperations

/-!
Euler coefficient for the discarded transverse root coordinates.
-/

namespace OAI

public section
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge

namespace Yamabe.TorusCap

variable
    {G H : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    {t : TorusAngles}
    {πb : G →G CentralizerGroup t.roots} {inc : H →G G} {τ : H →G CentralizerGroup ∅}

/-- Euler certificate for the low-root rows. Each row has weight ±2
on its corresponding factor, zero elsewhere. Compatible with referenceStructure
and the corresponding root complex structures. -/
theorem FlagSide.eulerZLow
    (side : FlagSide πb inc τ) :
    ∃ d : EulerProblem inc ((LowModes.lowTransverseRepresentation t).pull τ) (2 ^ t.roots.card), ∀ ξ η : Lie G,
      (CentralizerGroup.sub t.roots).dLie (πb.dLie η) = GaugeAlgebra.referenceStructure ((CentralizerGroup.sub t.roots).dLie (πb.dLie ξ)) →
      ∀ i : t.roots, d.p η i = (LowModes.lowerAxis t i).polarizationFactor * d.p ξ i := by
  refine Exists.elim (side.euler ((LowModes.lowTransverseRepresentation t).pull τ)
    (.refl ..) (fun i => (LowModes.lowerAxis t i).coeff) ?_ 2 (.inr rfl) ?_ ?_) ?_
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
  · intro d hd
    refine ⟨d, ?_⟩
    intro ξ η h i
    have hj : (LowModes.lowerAxis t i).polarizationFactor =
        if (LowModes.lowerAxis t i).coeff i.val.castSucc < 0 then -Complex.I else Complex.I := by
      simp only [LowModes.lowerAxis, Axis.coeff, ↓reduceIte]
      split <;> rfl
    rw [hj]
    exact hd ξ η i (by rw [h, GaugeAlgebra.root_referenceStructure]; rfl)

end Yamabe.TorusCap

end

end OAI
