module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.JointHits
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Chop

/-!
# Pack layout with band

Useful shorthand. For joint experiments, one band on all blocks.
External flattening + low/high split for two-level readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

variable [Digit]

/-- All real wires of the blocks. -/
abbrev AllReal {ι : Type} (I : ι → Type) := Sigma I × Bool

abbrev Rack {ι : Type} (I : ι → Type) (K : Region) (X Y C : Type)
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C] :=
  ArithmeticLayout (fun i => I i × Bool → Word K) X Y C

/-- Solo case: for a single block with no extra wires. -/
abbrev duetRack (I : Type) (K : Region) : Rack (fun _ : Unit => I) K
    (I × Bool → Word K) (I × Bool → Word K) Unit :=
  ArithmeticLayout.solo _

namespace ArithmeticLayout

variable {ι : Type} {I : ι → Type} {K : Region} {X Y C : Type}
variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C] (e : Rack I K X Y C)

/-- Layout of the external two-level reading. Low digits listed first. -/
def partition : Y ≃ (AllReal I → Word (K.low 0)) × (AllReal I → Word (K.high 0)) :=
  e.flat.toEquiv.trans (K.chop _ 0)

include e

theorem width_low_high [Finite ι] [∀ i, Finite (I i)] :
    width Y = width (AllReal I → Word (K.low 0)) + width (AllReal I → Word (K.high 0)) :=
  (width_congr e.partition).trans (width_prod ..)

end ArithmeticLayout
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
