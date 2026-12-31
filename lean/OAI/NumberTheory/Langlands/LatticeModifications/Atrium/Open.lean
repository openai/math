module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Opening
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Fund

/-! # Opening from tickets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

open Rates
variable [VelocityKit.{0}]

namespace Atrium

theorem begin [Festival.VoucherAPI] [EvalRank] [AgencyAPI]
    (W : Atrium S) [W.B.Valid] [W.Physical] (pass : W.f.Headliner) :
    W.Opening where
  toPhysical := inferInstance
  toFunded :=
    letI := pass.lift
    W.fund
  valid := inferInstance
  lift := pass.lift
  performs := W.runs pass
  represented p {C} _ _ _ _ _ _ _ {x} := by
    let := W.center p
    rintro ⟨_, s, hs, hx⟩
    exact ⟨W.f.soloist s, (Physical.ready p).member s hs, hx, W.runs_sample pass p s⟩

end Atrium
end OAI.NumberTheory.Langlands.LatticeModifications
