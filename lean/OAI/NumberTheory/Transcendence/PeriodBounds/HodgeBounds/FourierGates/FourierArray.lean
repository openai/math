module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.GateAmplification
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.View
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.CellArray

/-!
# FourierArray: a two-level Fourier array predicate

As `Fan` with entries indexed by limiting phases.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation VolumeComparison Window ShiftedLattice Circuit

variable {K ι : Type} [Field K]
variable (F : Pod ι) [OperatorBounds] {X : Reg ι}

def Pod.ok (x : F.E X) := x ∈ Set.range (fun x : F.H X => x.toCell)

/-- Repetition, enlarging the register on the left. -/
def Pod.echo (d : Reg ι) (x : F.H X) : F.H (d.prod X) :=
  hallO _ _ ⊠ x

namespace PrescribedBranch

variable (a : PrescribedBranch K) (w : Board ι)

def repeatHub (x : F.H X) : F.H (a.hub w X) := F.echo _ (F.echo _ x)
def repeatPane (x : F.H X) : F.H (a.pane w X) := F.echo _ (F.echo _ x)

def actionAt (σ : K →+* ℂ) (g : Fleet Bool K X) (x : F.H X) (t : ι → Spin) : F.H X :=
  (a.play F.b σ t X g).act F.C x

def FourierArray (ω : Circle) (θ : Spin) (f : Spin → F.H X) (y : F.H (a.hub w X)) :=
  Fan (F.ok (X := a.array.prod X))
    (fun l j => (f (a.angLim w F.b.U ω θ l j)).toCell) y.toCell

end PrescribedBranch
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
