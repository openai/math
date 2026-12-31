module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Well
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Sheet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval

/-!
# Active arithmetic input
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticIntersections Arith Mixed

/-- The active motion supply via a spindle and flow. -/
class DriveAPI : Prop where
  launch [HaveSun] [EvalRank] {B : Base} [B.Regular] [B.R.Full]
    {T : PlaceTower} {s : Spindle B.R} {d : Flow B s} :
    s.Valid B.pal Set.univ 1 → d.Good T → (d.marking T).Joint →
    ∀ {p : Nat.Primes} {w : ℝ} {e : (B.prime p).Eval} {K : GField}
      {C : Crown p K.G} {i : K.G} {ι π},
      B.Matches T e ι → Sheet C i ι π ((B.sector p e K).ramIdx ℚ) →
        0 < w → ∀ (hx : 0 < (s.X w).rank),
          let X := (s.X w).row hx
          ∀ {I : RowInk e X}, Wet (d.marking T) I →
            ∀ {b} (A : FBand b), A.len ≤ logPrime p →
              Launches C I X.bdl ((B.prime p).canSpec.prismEval e X)
                (s.slot w K) A i

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
