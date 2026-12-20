/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Passage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096


namespace SQ
open Square Square.Curve
open scoped Square.CastFees


/-- W-moderate raw degree case of transfer; additional to Passage. -/
class PassagePlus : Prop where
  le {z : Station} (k : Setup z) {s : Slot} (hs : s.Good k.f)
      {x} (hx : k.f.Mod x) {U}
      (ha : k.W.Mod ((z.slot s x k.base).d U)) :
    (k.body s x).d U ≤ₐ[k.f.v] (z.slot s x k.base).d U
  ge {z : Station} (k : Setup z) {s : Slot} (hs : s.Good k.f)
      {x} (hx : k.f.Mod x) {U} (hu : z.Stable s k.Ω U)
      (ha : k.W.Mod ((z.slot s x k.base).d U)) :
    (z.slot s x k.base).d U ≤ₐ[k.f.v] (k.body s x).d U

end SQ
end OAI.NumberTheory.RankCircuits
