module
public import OAI.NumberTheory.RankCircuits.Dynamo.PulseWidth
public import OAI.NumberTheory.RankCircuits.Carillon.Knock

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open Sync Zoom

/-- Wick axis used for testing. -/
abbrev lash (k : ℕˢ) : Vec := hsingle (markCol (wick k)) 1

/-- Wick probe with the calibration duration. -/
def touch (k : ℕˢ) (r : Row) (t : ℝˢ) := D.knock r t (lash k) delta

/-- Sharp-drop input near the wick. -/
def ToStrike (S : V.Pt) (P : Sync.Play V) : Prop :=
  ∀ {p : Permit} {c r t X}, RetireOK p.retire →
    D.Fired p S (.burn (.one r t) c) X → Steady P p.retire X → D.rateAt r t X ≤ Q 150 →
    let Y := D.touch p.retire r t X
    D.pitchAt r t (lash p.retire) X - D.pitchAt r t (lash p.retire) Y ≤ₐ[Q 120]
      3 * (D.rateAt r t X - D.rateAt r t Y)

/-- Output test values at an activation. -/
structure Touched (k : ℕˢ) (r : Row) (t : ℝˢ) (X : V.Pt) : Prop where
  rate : D.rateAt r t X =ₐ[2] 1
  pitch : D.pitchAt r t (lash k) (D.touch k r t X) =ₐ[2] 1
  near : (X.d (D.touch k r t X)).val ^ 2 / delta^2 ≤ₐ[2] 3

end OAI.NumberTheory.RankCircuits.Harp.Instrument
