module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.StateInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FrameChoices


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts

open Filter Set Metric
open scoped Topology Matrix.Norms.Frobenius Alphabet
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

section

variable {Ω I : Type}

variable [Digit] [Arena.Facts] {B : LimitStates.Batch Ω} {t : Therm}
  (S : Station B t) (ξ : Splits) [Fintype I] [DecidableEq I]

local notation "Tape'" => Tape (UltraGerm B.U ℂ) I

/-- Moving coordinates for flags. -/
def move (d : Ω → I → ℝ) (F : Tape') : Tape' :=
  push (gauge B.U d)⁻¹ F

/-- Active pole `P_a`. -/
def tip (I : Type) [Finite I] : ComplexBand B t I := S.pole I .plus ⊓ S.bulb I ξ.s

/-- Active plus contribution. -/
def front (F : Tape') := S.face .plus F ⊓ S.bulb I ξ.s

/-- Dormant plus contribution. -/
def hold (F : Tape') := S.face .plus F ⊓ S.veil I ξ.s

/-- Both sides. -/
def doubleUp (x : ComplexBand B t I) := x ⊔ x.conj

def returnToLattice (d : Ω → I → ℝ) (x : ComplexBand B t I) : ComplexBand B t I :=
  x.wire (fun ω => scaleD (d ω))

def bracket (d : Ω → I → ℝ) (H : Ω → Region) (x : ComplexBand B t I) :=
  (returnToLattice d x).onBand H

variable (I)

/-- Seam facts used for recovery. `s` is the split exponent (`ξ.s`). -/
structure Trick : Prop where
  bulb : S.Inside (S.bulb I ξ.s)
  veil : S.Inside (S.veil I ξ.s)
  shard : IntervalComplements (S.bottom I) (S.top I) (S.bulb I ξ.s) (S.veil I ξ.s)
  conj_bulb : (S.bulb I ξ.s).conj = S.bulb I ξ.s
  conj_veil : (S.veil I ξ.s).conj = S.veil I ξ.s
  lengths {F G : Tape'} (hf : Fits S.N F) (hg : Fits S.N G) (h : ht F = ht G) :
    (front S ξ F).length = (front S ξ G).length
  both {F G : Tape'} (hf : Fits S.N F) (hg : Fits S.N G)
    {w : I → ℤ} {d : Ω → I → ℝ} (hd : ComparableFrames S.K w d) :
    (S.assignedFlags ξ).state (.two w F G) = returnToLattice d
      (doubleUp (front S ξ (move d F)) ⊔ doubleUp (hold S ξ (move d G)))
  retains {M : ℕ} {w : I → ℤ} (hw : InScale M w)
    {d : Ω → I → ℝ} (hd : ComparableFrames S.K w d)
    {H : Ω → Region} (h : Wide B S.N M H) :
    (returnToLattice d (S.bottom I)).Resolved (returnToLattice d (S.top I)) H

end

class Seam : Prop extends Arena.Facts where
  trick [Digit] {Ω} {B : LimitStates.Batch Ω} [B.VanishingBatch] [∀ i, (B.arena i).Spry]
      {t} {S : Station B t} {P σ} (h : S.Pitched P σ) (m : Vec.Matches P)
      {ξ} (gen : Generic S.K S.N S.W ξ)
      (I : Type) [Fintype I] [DecidableEq I] :
    Trick I S ξ

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts
