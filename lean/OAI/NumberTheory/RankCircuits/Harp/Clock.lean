/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Instrument

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq Igneous

open Arena Tally

/-- Coldness multiplier. -/
def cold (t : ℝˢ) := topS.res (hexp (-t))

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

/-- One-sided clock transfer certificate at a state and Row. -/
structure Instrument.Timed (D : Instrument E V) (r : Row) (t : ℝˢ) (Y : V.Pt) : Prop where
  heat {s} : |s| ≤ clockCap → gS.Mod (hexp (t-s)) →
    (D.dense (j E r s) Y).val =ₐ[gS.v] hexp (t-s) * (D.dense (j E r t) Y).val
  pitch {x s} : gS.Mod (hvnorm x) → |s| ≤ clockCap → gS.Mod (hexp (t-s)) →
    (D.dense (axial E r s x) Y).val =ₐ[gS.v] hexp (t-s) * (D.dense (axial E r t x) Y).val

end OAI.NumberTheory.RankCircuits.Harp
