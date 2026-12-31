module

public import OAI.NumberTheory.Langlands.AutVolume
public import OAI.NumberTheory.Langlands.MGL.Arch
public import OAI.NumberTheory.Langlands.HeightDefs

/-!
# Interface: reduction theory

We only need finite volume and a power-saving bound on the volume
outside controlled representatives (for jets arguments P4, P5).
This is the interface; proof separately.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory MGL

/-- Power-law tail for representatives in the centered automorphic quotient. -/
def HasReductionTail (n : ℕ) (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ K : Set (FinGL n F), IsCompact K ∧
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
    spaceMeasure n F {x | ¬ ∃ g, toAuto g = x ∧ detNorm g = 1 ∧ finite g ∈ K ∧ height g ≤ B}
      ≤ ENNReal.ofReal (C * B ^ (-δ))

class ReductionTheory : Prop extends HasFiniteVolume where
  tail (n : ℕ) (F : Type) [Field F] [NumberField F] [NeZero n] :
    HasReductionTail n F

end OAI.NumberTheory.Langlands
