/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lanes
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX NumberField Classical

namespace Chassis
variable (z : Chassis)

theorem track_zero : z.track 0 = 0 := by
  have t := z.track_add z.ok_zero z.ok_zero
  rw [show (0:z.mat)+0=0 by standardize; simp] at t
  exact add_left_cancel (t.symm.trans (add_zero _).symm)

theorem track_neg {A} (h : z.OK A) : z.track (-A) = -z.track A := by
  rw [eq_neg_iff_add_eq_zero, ← z.track_add h.neg h,
    show -A+A=0 by standardize; simp, track_zero]

end Chassis
end OAI.NumberTheory.RankCircuits.Square
