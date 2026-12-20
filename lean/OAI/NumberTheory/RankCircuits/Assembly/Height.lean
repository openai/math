/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.WFlags.Basic

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square

set_option synthInstance.maxSize 4096

namespace Square.Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj}

/-- Negative degree normalized by the regularized volume unit,
`V.volumeUnit`, as in `V.unitView`, `X.unitPt`, `X.nd Y`.
Uses default speed. -/
def height (a : w.Bundle V V') (X : V.Flag) : G.R := -a.dg X / V.volumeUnit

@[legal] theorem legal_height [C.Compact] : Legal (@height G _ C _ H t w) := by
  unfold height
  simp_rw [div_eq_mul_inv]
  change Legal (fun {V : C.Obj} {V'} (a : w.Bundle V V') X =>
    -a.dg X * Scale.invNZ V.volumeUnit V.volumeUnit_pos.ne')
  legal
