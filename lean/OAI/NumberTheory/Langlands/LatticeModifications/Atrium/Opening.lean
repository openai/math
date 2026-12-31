module

public import OAI.NumberTheory.Langlands.LatticeModifications.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Grant
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Stage

/-! # The opening laws of a world -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [VelocityKit.{0}]

namespace Atrium

open CategoryTheory.Langlands

variable (W : Atrium S)

/-- Common laws handed to consumers in early stages. In particular
the base is valid, and for each evaluation we have a physical deployment.
The sponsor is uniform over the entire field setup. -/
class Opening : Prop extends W.Physical, W.Funded where
  valid : W.B.Valid
  lift : W.f.lift.Good
  performs (p e) : (W.o p e).vocal.Runs (W.chorus p e)
  represented (p) {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
      [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C] {x : Vox W.R p C} :
    (W.fleet p).has x → ∃ q, (W.fleet p).Member q ∧ q.vox = x ∧ q.vocal.Runs q.choir

variable [W.Opening]

theorem valid : W.B.Valid := Opening.valid
theorem genuine : W.f.lift.Good := Opening.lift
theorem blue : W.f.sky.Blue :=
  letI := W.genuine
  W.f.lift.blue

theorem performs (p e) : (W.o p e).vocal.Runs (W.chorus p e) :=
  Opening.performs p e

theorem represented (p) {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
      [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C] {x : Vox W.R p C} :
    (W.fleet p).has x → ∃ q, (W.fleet p).Member q ∧ q.vox = x ∧ q.vocal.Runs q.choir :=
  Opening.represented p

theorem swap (p e) : EN.SwapBound (W.o p e).geo :=
  letI := W.blue
  W.f.sky.swap_fiber e

end Atrium
end OAI.NumberTheory.Langlands.LatticeModifications
