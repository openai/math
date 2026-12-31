module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Gazette
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Studio

/-!
# Pressure headlines

For an arithmetic festival, we say the pressure headlines hold
if the Pressure results hold throughout (including the constant saturation
and growing-width clauses in `Bulletin`, and rank and energy and
calibration clauses of `Issue`), **on its own arithmetic**.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open ArithmeticIntersections Arith

variable [HaveSys] [Flume]
    {B : Base} {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    [LengthComplete B.R.G]

def Headlines (f : Festival B P R) : Prop :=
  ∃ min, ∀ (F : Type) [Field F] [NumberField F] (S : FieldSetup F)
    (p : Nat.Primes) (l : S.Scope p) (w : Word l),
    Gazette w (studio S f p) min

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
