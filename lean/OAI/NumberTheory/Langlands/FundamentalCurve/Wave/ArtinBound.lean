module

public import OAI.NumberTheory.Langlands.MotionIndex
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs
public import OAI.NumberTheory.Langlands.DiscriminantBound

/-!
# Wave mass outside a field subgroup
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Wave

open _root_.MeasureTheory

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [MeasurableSpace K] [Wave K]

/-- Mass on a fixed window outside the field subgroup is bounded by log root
discriminant plus a constant independent of the number field. -/
class ArtinBound : Prop where
  bound (T : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F),
      omega K {z | |z.1.toAdd| ≤ T ∧ z.2 ∉ KF K ι} ≤ ENNReal.ofReal (PNT.logRD F + C)

