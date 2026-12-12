module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.GateComparison

/-!
# Through-index Fourier amplification of gates

Given the finite amplitude certificate (`FourierAmplification`),
define amplification on arithmetic units, both for one matrix and
through-index. This will be applied at each endpoint in each volume formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
namespace PrescribedBranch

open OAI.NumberTheory.Transcendence.Schanuel Presentation VolumeComparison Pump

variable {K ι Y : Type} [Field K] [DecidableEq Y] [Fintype Y]
variable (a : PrescribedBranch K) (ha : FourierAmplification)
variable (n : ℕ) [NeZero n]

include ha in
lemma inverse (g : Air Bool K Y) :
    pump a.ζ n a.d g.val * pump a.ζ n a.d (g⁻¹).val = 1 := by
  have c := ha K Y a.ζ n a.d a.prim
  rw [← c.mul, Units.mul_inv, c.one]

def beacon (g : Air Bool K Y) : Air Bool K (Hub n a.d Y) :=
  ⟨pump a.ζ n a.d g.val, pump a.ζ n a.d (g⁻¹).val,
    a.inverse ha _ g, a.inverse ha _ g⁻¹⟩

def amp (w : Board ι) {X : Reg ι} (g : Fleet Bool K X) : Fleet Bool K (a.hub w X) :=
  fun i => a.beacon ha (w.N i) (g i)

end PrescribedBranch
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
