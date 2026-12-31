module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Seated.DuskSeated
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.SampleTour
public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.SuitableInk

/-!
# Provenance of a dusk watch

The witnesses can be chosen to track the original deployed sample.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dusk
open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable {W : Palace S} {T : Tower W.B} [T.ProductLaws]

variable [VelocityKit.{0}] [W.Excellent]

def Watch.InTune (a : Watch W T) (m : Marking W.B) : Prop :=
  ∀ (d : Donor T.K),
    letI := W.center d.p
    let s := (W.root d.p d.eval).s
    (a.sheet d).mixer = (s.tour m).mixer ∧
    Seated W.toVestibule T d s _ (W.o d.p d.eval).vocal (a.sheet d)

def Watch.Aligned (a : Watch W T) : Prop :=
  ∃ m, W.f.SuitableInk m ∧ a.InTune m

end OAI.NumberTheory.Langlands.LatticeModifications.Dusk
