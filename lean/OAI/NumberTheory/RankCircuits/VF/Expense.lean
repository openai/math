/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Ranges

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

namespace Region

variable [PlaceAPI]
variable {z : Archive} {a : Flank} (r : Region z a)

@[simp] theorem expense_bot : r.expense ⊥ = 0 := by
  rw [expense,r.body.d_bot]
  simp

/-- Transport division at working f precision. -/
theorem base_div {x y : ℝˢ} (h : x ≤ₐ[z.vf.f.v] y) :
    x / r.base.val ≤ₐ[z.vf.f.v] y / r.base.val := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul_right_nonneg
    (by rtrop -triggers only [r.base_pos])
    (r.base_pin.2.1.mono (pin_f z))

theorem expense_submod_f (U V) :
    r.expense (U ⊓ V) + r.expense (U ⊔ V)
      ≤ₐ[z.main.G.res z.vf.f.v] r.expense U + r.expense V := by
  simp only [expense, ← add_div]
  suffices h : (- (r.body.d (U ⊓ V)).val + - (r.body.d (U ⊔ V)).val) / r.base.val
      ≤ₐ[z.vf.f.v] (- (r.body.d U).val + - (r.body.d V).val) / r.base.val from by
    rtrop -triggers only [h,edge_v (f_G z)]
  apply r.base_div
  rtrop -triggers only [r.body.super U V,f_h z]

theorem expense_submod (U V) :
    r.expense (U ⊓ V) + r.expense (U ⊔ V)
      ≤ₐ[z.main.G.res brisk.v] r.expense U + r.expense V := by
  rtrop -triggers only [r.expense_submod_f U V,
    brisk_pin.le.trans (pin_f z),edge_v (f_G z),edge_v (brisk_G z)]

theorem Brisk.mod {r : Region z a} {U} (h : r.Brisk U) :
    z.vf.f.Mod (r.body.d U).val := by
  unfold Brisk expense at h
  rtrop -triggers only [h,r.base_pin.1,r.base_pos,brisk_pin,pin_f z]

variable [SQ.Passage]

theorem expense_nonneg (U) :
    0 ≤ₐ[z.main.G.res brisk.v] r.expense U := by
  unfold expense body
  have h := z.vf.body_upper r.slot_f (x:=0) (by trop -triggers) U
  rw [max_self,zero_mul,add_zero] at h
  rtrop -triggers only [h,r.tax_small,r.base_pin,r.base_pos,brisk_pin,pin_f z,edge_v (brisk_G z)]

theorem expense_top :
    r.expense ⊤ =ₐ[z.main.G.res brisk.v] 0 := by
  refine AlmostLE.antisymm ?_ (r.expense_nonneg _)
  unfold expense body
  rw [Curve.Bundle.d_top]
  have h := z.vf.body_vol_lower r.slot_f (x:=0) (by trop -triggers)
  rw [zero_mul,add_zero] at h
  rtrop -triggers only [h,r.geometry.2.1,r.base_pin,r.base_pos,brisk_pin,pin_f z,edge_v (brisk_G z)]

theorem Brisk.sup {r : Region z a} {U V} (u : r.Brisk U) (v : r.Brisk V) :
    r.Brisk (U ⊔ V) := by
  rtrop -triggers only [u,v,r.expense_submod U V,r.expense_nonneg (U ⊓ V),r.expense_nonneg (U ⊔ V),
    edge_v (brisk_G z)]

theorem Brisk.inf {r : Region z a} {U V} (u : r.Brisk U) (v : r.Brisk V) :
    r.Brisk (U ⊓ V) := by
  rtrop -triggers only [u,v,r.expense_submod U V,r.expense_nonneg (U ⊓ V),r.expense_nonneg (U ⊔ V),
    edge_v (brisk_G z)]

theorem Brisk.stable {r : Region z a} {U} (u : r.Brisk U) :
    z.main.Stable r.slot z.vf.f U :=
  z.vf.body_stable r.slot_f (x:=0) (by trop -triggers) u.mod

end Region
end OAI.NumberTheory.RankCircuits.VF
