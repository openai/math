/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Rebate
public import OAI.NumberTheory.RankCircuits.SQ.Net

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.VF.Region

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {z : Archive} {s : Slot}
variable [PlaceAPI]

omit [PlaceAPI] in
theorem cap_brisk (z : Archive) : brisk.Mod (z.main.G.res amplitude).val := by rtrop

variable {a : Flank} (r : Region z a)

theorem charge_rebate {X Y} (x : z.vf.PaidFlag r.slot X) (y : z.vf.PaidFlag r.slot Y) :
    r.charge (X ⊓ Y) + r.charge (X ⊔ Y) +
      (r.send.map (X ⊔ Y)).over (r.send.map X ⊔ r.send.map Y) / r.base
      ≤ₐ[z.main.G.res z.vf.f.v] r.charge X + r.charge Y := by
  simp only [charge_eq]
  layer t
  simp only [CutMap.cut_map,Flag.cut_inf,Flag.cut_sup]
  by_cases m : z.vf.f.Mod t
  · refine Or.inr ⟨?_, by trop -triggers only [m,edge_v (f_G z)]⟩
    have h := r.expense_rebate (Scale.Mod.mono (x.cut t) (f_r z)) (Scale.Mod.mono (y.cut t) (f_r z))
    trop -triggers only [h]
  · left
    rw [x.fits.far m,y.fits.far m,inf_idem,sup_idem,sup_idem,Sub.leak_self]
    simp

theorem charge_sort {X Y} (x : z.vf.PaidFlag r.slot X) (y : z.vf.PaidFlag r.slot Y) :
    r.charge (X ⊓ Y) + r.charge (X ⊔ Y) +
      4 * z.main.G.res amplitude *
        ((r.send.map (X ⊔ Y)).ntr - (r.send.map X ⊔ r.send.map Y).ntr)
      ≤ₐ[z.main.G.res z.vf.f.v] r.charge X + r.charge Y := by
  have h : r.send.map X ⊔ r.send.map Y ≤ r.send.map (X ⊔ Y) :=
    sup_le (r.send.map_mono le_sup_left) (r.send.map_mono le_sup_right)
  apply AlmostLE.trans _ (r.charge_rebate x y)
  apply AlmostLE.of_le
  gcongr
  rw [Flag.ntr_eq,Flag.ntr_eq,← sub_div]
  nth_rw 1 [← sup_eq_left.mpr h]
  rw [← Flag.over_eq]
  change _ * (_ / (z.Pool r.s).unit) ≤ _
  have b : 4 * z.main.G.res amplitude * (r.base / (z.Pool r.s).unit) ≤ 1 := by
    rtrop -triggers only [r.base_tiny,cap_brisk z,edge_v (brisk_G z)]
  have q := (r.send.map (X ⊔ Y)).over_nonneg (r.send.map X ⊔ r.send.map Y)
  cash only [b,r.base_pos,q]

variable [SQ.Passage]

theorem forge_expense (t) :
    r.expense ((0 : (z.main.X r.slot).Flag).cut t) =ₐ[z.main.G.res brisk.v] 0 := by
  rw [Flag.cut_zero]
  split
  · exact r.expense_top
  · rw [expense_bot]
    trop only

theorem forge_nonneg {X} (x : X.box amplitude) :
    0 ≤ₐ[z.main.G.res brisk.v] r.charge X := by
  have f : X.Fits brisk := x.fits (by trop)
  rw [charge_eq]
  layer t
  by_cases m : brisk.Mod t
  · exact Or.inr ⟨by trop -triggers only [r.expense_nonneg (X.cut t),r.forge_expense t],
      by trop -triggers only [m,edge_v (brisk_G z)]⟩
  · left; rw [f.far m,sub_self]

theorem forge_floor {X} (x : X.box amplitude) : -1 ≤ r.charge X := by
  trop -triggers only [r.forge_nonneg x]

end OAI.NumberTheory.RankCircuits.VF.Region
