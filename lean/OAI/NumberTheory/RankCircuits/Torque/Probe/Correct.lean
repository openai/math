/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Port

public import OAI.NumberTheory.RankCircuits.Rectangle.Gauges
public import OAI.NumberTheory.RankCircuits.Rectangle.Fly

@[expose] public section
noncomputable section



namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable (z : Station)

abbrev prismY (s : Slot) (p : HPrime) :=
  (z.changeY s p .canon .sep).range


lemma fliesBSep {p : HPrime} {A : z.branch} (ha : z.OkLocal (z.atPrime p A)) (s) :
    z.FliesB s p .sep .sep A :=
  z.flies_sep ha le_rfl le_rfl le_rfl _
