module

public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.HitAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.PhysSlot

/-! All-speed pulse production from headlining. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Festival

open ArithmeticIntersections Arith ArithmeticShtukas

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}

theorem Headliner.production [Pulse.HitAPI] {f : Festival B P R}
    (h : f.Headliner) (w : PosReal) (E : GField) (hsplit : ∃ n, E = P.K n) :
    Pulse.Production (f.screen.slot w) E w := by
  obtain ⟨s,d,m,a,hs,hd,_,hdm,hfm,_,hj,_⟩ := h.tickets
  exact Pulse.HitAPI.produce hs hd (h.house.liftAt w) w.2 (h.slot w)
    (hj.mono (sup_le hdm ((f.house.markAt_le w).trans hfm))) E hsplit

end OAI.NumberTheory.Langlands.LatticeModifications.Festival
