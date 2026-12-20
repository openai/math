/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.HX.BarSaturation
public import OAI.NumberTheory.RankCircuits.Rectangle.Gap
public import OAI.NumberTheory.RankCircuits.Rectangle.Fly

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Plates
variable {plain : Bool} (z : Plates plain)

variable [HotPage z] {s : Slot} {p : HPrime} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem cost_mono {m n} (hm : z.Valid m) (hn : z.Valid n) (h : z.Sub s p m n) :
    z.cost s p m ≤ z.cost s p n := by
  have d := (z.changeY s p m n).range.dim_le
  rw [z.dim_changeY_mass hs hp hm hn h, (z.free_Y_mass hs hp hn).dim] at d
  exact sub_nonneg.mp (sub_le_self_iff _ |>.mp d)

variable [FlightPage z]

omit hs hp [HotPage z] in
theorem flies_gapBill (s p m n) :
    z.FliesV s p m n (z.powMat p (z.gapBill s p m n)) :=
  z.flies_to_sub (z.sub_gapBill ..) (z.flies_twist ..)

variable {m n : Mode} (hm : z.Valid m) (hn : z.Valid n)
include hm hn

omit [FlightPage z] in
theorem range_changeY {e : ℕˢ} (h : z.Sub s p m n)
    (j : z.FliesV s p n m (z.powMat p e)) :
    (z.powY s p n e).range ≤ (z.changeY s p m n).range := by
  rw [powY, verY, ← z.changeY_fly hs hp hn hm hn h j,
    Hom.range, Hom.image_comp]
  exact Hom.image_le_range ..

omit [FlightPage z] in
theorem ker_changeY {e : ℕˢ} (h : z.Sub s p m n)
    (j : z.FliesV s p n m (z.powMat p e)) :
    (z.changeY s p m n).ker ≤ (z.powY s p m e).ker := by
  rw [powY, verY, ← z.fly_changeY hs hp hm hn hm j h]
  intro _ x hx
  rw [Hom.mem_ker, Hom.comp_apply, Hom.mem_ker.mp hx, Hom.apply_zero]


omit hs hp hm hn

@[internal] def changeDepth (s : Slot) (p : HPrime) (m n : Mode) :=
  (z.fare p (z.gapBill s p n m) + s.t * p.log) / s.a

include hs hp hm hn

omit [HotPage z] [FlightPage z] in
theorem mod_changeDepth : z.d.Mod (z.changeDepth s p m n) := by unfold changeDepth; trop

theorem change_suffix (h : z.Sub s p m n) :
    (z.Y s p n).rollIm (z.G.res (z.changeDepth s p m n)) ≤
      (z.changeY s p m n).range := by
  refine le_trans ?_ (z.range_changeY hs hp hm hn h (z.flies_gapBill ..))
  apply z.le_powY_range hs hp hn (by unfold changeDepth; trop)
  rw [changeDepth, div_mul_cancel₀ _ s.a_pos.ne']
  have g : s.t * p.log * n.flag ≤ s.t * p.log :=
    mul_le_of_le_one_right (by trop) (by unfold Mode.flag; split <;> simp)
  trop


theorem change_bar (h : z.Sub s p m n) :
    (z.Y s p n).rollIm (z.B/10) ≤ (z.changeY s p m n).range := by
  apply le_trans _ (z.change_suffix hs hp hm hn h)
  have aux {x} (hx : z.d.Mod x) : z.G.res x ≤ z.B / 10 := by unfold Params.B; rtrop
  exact HX.Obj.rollIm_anti _ (aux (z.mod_changeDepth hs hp hm hn))

theorem change_ker_suffix (h : z.Sub s p m n) :
    (z.changeY s p m n).ker ≤
      (z.Y s p m).rollIm (z.B - z.G.res (z.changeDepth s p m n)) :=
  Hom.ker_suffix (z.free_Y_mass hs hp hm) (z.free_Y_mass hs hp hn) (z.change_suffix hs hp hm hn h)

end Plates
end OAI.NumberTheory.RankCircuits.Square
