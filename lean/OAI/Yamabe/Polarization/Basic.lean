module

public import OAI.Yamabe.Index.SymbolSymmetries

/-!
A polarization is a smooth complex structure on the gauge and matter bundles whose matter
component commutes with quaternionic scalars.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.Polarization
open Manifolds Monopole Index.GaugeSign
open scoped Quaternion Yamabe.NormedInstances

/-- A complex structure in one fiber. -/
structure IsFiberPolarization (p : SymbolAction) : Prop where
  square : p ^ 2 = -1
  commutes_with_scalar (q : ℍ) : Commute p.2 (Spinor.scalar q)

/-- A symbol-compatible polarization on a combined bundle. `IsSymbolSymmetry` requires
quaternion compatibility and smoothness (assuming usual bundle regularity). -/
structure IsPolarization {X : Type} [TopologicalSpace X] [Space X] (B : Bundle X SpinGaugeGroup)
    (p : X → SymbolAction) : Prop extends IsSymbolSymmetry B p where
  square (x : X) : p x ^ 2 = -1

/-- Action on patterns: conjugate with the change of frames. For example, if `p`
is a polarization and `f` is a frame, then `turn (f x)⁻¹ (p x)` gives the polarization
in frame coordinates. -/
def changeFrame (k : SpinGaugeGroup) (p : SymbolAction) : SymbolAction :=
  fiberAction k * p * fiberAction k⁻¹

theorem changeFrame_def (k : SpinGaugeGroup) (p : SymbolAction) :
    changeFrame k p = fiberAction k * p * fiberAction k⁻¹ := by rfl

end Yamabe.Polarization

end

end

end OAI
