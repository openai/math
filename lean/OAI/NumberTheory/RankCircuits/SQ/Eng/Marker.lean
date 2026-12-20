/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Eng.Board

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

variable {z : Station} {I : Type}


/-- Vertical automorphism marking every live slot. -/
structure Marker (z : Station) (m : Scale) where
  matrix : z.mat
  cheap : m.Mod (z.price matrix)
  atSlot (s : Slot) : (z.X s).Aut
  eq_ver {s} : z.Live s → (atSlot s).hom = z.ver s matrix

namespace Marker

variable {m : Scale} (M : Marker z m)

abbrev glob (k : Setup z) := M.atSlot k.B

abbrev localFlags {Q : Board z I} (x : Q.Flags) : Q.Flags :=
  fun i => (M.atSlot (Q.s i)).move (x i)

end Marker

end OAI.NumberTheory.RankCircuits.SQ.Eng
