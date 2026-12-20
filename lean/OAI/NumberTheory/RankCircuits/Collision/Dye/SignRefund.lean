/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Dye.Postmark
public import OAI.NumberTheory.RankCircuits.VF.Dawn

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth Square ScaleSeq
set_option synthInstance.maxSize 4096

open Igneous VF
open scoped Square.CastFees
namespace Sign
variable [PlaceAPI] {z : Archive} {s : Slot} {p : HPrime}

theorem rebate_mod [SQ.Passage] {o : Output z} (d : Dawn o) (hs : s.Good gS) (t) :
    let U := (o.Y s).cut t
    let a := z.vf.body s 0
    gS.Mod (a.rebate a (z.main.br s (sign z)) U U) := by
  intro U a
  have high V : gS.Mod (max (a.d V : ℝˢ) 0) := by
    trop (canonDepth := 1) +zetaDelta only [hs,z.vf.body_upper (s := s) (x := 0) (by trop) (by trop) V]
  have du : gS.Mod (a.d U) := by
    rtrop (canonDepth := 1) +zetaDelta only [hs,d.budget (s := s) (by trop) t, high U]
  let f := z.main.br s (sign z)
  have pm : gS.Mod (a.pole a f) := by
    rtrop (canonDepth := 1) +zetaDelta only [hs,(ok z).bill z.vf (s := s) (by trop), a.pole_nonneg a f]
  rtrop (canonDepth := 1) +zetaDelta only [du, pm, high (f.stop U U), high (f.pass U U),
    a.grade_rebate a f U U (by trop) (by trop) (by trop), a.rebate_nonneg a f U U]

end Sign
end OAI.NumberTheory.RankCircuits.Collision
