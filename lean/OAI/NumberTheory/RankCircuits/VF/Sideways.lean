/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Expense
public import OAI.NumberTheory.RankCircuits.SQ.VerBill

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

namespace Region

variable [PlaceAPI]
variable {z : Archive} {a : Flank} (r : Region z a)

theorem expense_aut {u : (z.main.X r.slot).Aut} {c}
    (h : r.body.Budget z.main.u r.body u.hom c) (U) :
    |(r.expense (u.image U)).val - (r.expense U).val|
      ≤ₐ[z.vf.f.v] c / r.base.val := by
  unfold expense
  rw [Scale.R.val_div,Scale.R.val_div,← sub_div,abs_div,abs_of_pos (a:=r.base.val)
    (by rtrop -triggers only [r.base_pos])]
  apply r.base_div
  rtrop -triggers only [h.cost_aut U,f_u z]

/-- A sufficiently light vertical automorphism preserves expense through g. -/
theorem expense_vertical {g : Scale} (gp : g ≤ pin) {A}
    {u : (z.main.X r.slot).Aut} (eu : u.hom = z.main.ver r.slot A)
    (cheap : z.main.price A ≺ₐ[g.v] wickRatio) (U) :
    r.expense (u.image U) =ₐ[z.main.G.res g.v] r.expense U := by
  have m : z.main.u.Mod (z.main.price A) := by
    have l : 0 < wickRatio ∧ wickRatio ≼ 1 := by trop only
    trop -triggers only [l,cheap]
  have b := z.vf.slot_ver_price (s:=r.slot)
    (by trop -triggers only [r.slot_f,f_u z])
    (x:=0) (by trop -triggers) z.vf.ready_coat m
  rw [← eu] at b
  rtrop -triggers only [r.expense_aut b U,cheap,r.geometry.2.2.2.2,
    r.slot.nu_pos, show 0 < wickRatio by trop only,
    r.base_pin,r.unit_ok,gp,pin_f z,edge_v (gp.trans (pin_G z))]

end Region
end OAI.NumberTheory.RankCircuits.VF
