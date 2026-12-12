module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Transverse

/-!
# Supplements on the tests in transversality

For the “opposite signs” hypothesis, we can name b the positive one:
reordering the velocity hypothesis is harmless.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

section
variable [Digit] {α : Type}

structure SelectionAt (B : Batch α) (t : Therm) (K : LogScale B.U) : Prop where
  select {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (f : I → ComplexBandFamily B t Unit) (hg : ∀ i, (f i).Good)
    (v : ∃ C, (BandFamily.cfamily f).Speed K C)
    (g : J → I) :
    ∃ C, (BandFamily.cfamily (f ∘ g)).Speed K C

  swap {x y z : ComplexBandFamily B t Unit} :
    x.Good → y.Good → z.Good → JointLocality K x y z → JointLocality K x z y

  symmetry [Arena.Facts] {a b c : ComplexBand B t Unit} :
    Separates K a b c → Separates K a c b

end

structure Selection : Prop where
  main [Digit] {α : Type} (B : Batch α) [B.VanishingBatch] [∀ i, (B.arena i).Spry]
    (t : Therm) (K : LogScale B.U) :
    SelectionAt B t K

  /-- So the W test is well-defined even before asserting it passes. -/
  boundary [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {s f}
    (x y : ComplexState A t Unit) :
    Disc s f → Continuous (fun z : Circle => x.graphValue y (f z))

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid
