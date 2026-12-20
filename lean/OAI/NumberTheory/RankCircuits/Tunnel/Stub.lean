module
-- OAI.NumberTheory.EllipticRank changes: height-zero invariant panels via paving.
public import OAI.NumberTheory.EllipticRank.Oscillator.Sail
public import OAI.NumberTheory.EllipticRank.Oscillator.Dues
public import OAI.NumberTheory.RankCircuits.VF.Expense

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Igneous Square HX
set_option synthInstance.maxSize 4096

open HX.Obj
open scoped Square.CastFees

namespace Square.Station

variable (z : Station) {s : Slot}

variable (U : (z.X s).Sub) (zero : z.height U.zone = 0)
include zero

theorem wall_degree :
    (z.sec s.mu).d U = 0 := by
  have l := z.sec_lower U
  rw [zero] at l
  exact le_antisymm (z.sec_upper _) (neg_nonpos.mp l)

theorem panel_lower (k : SQ.Setup z) (m : s.Mod z.u) :
    -(s.mu * s.nu) ≤ₐ[z.u.v] (z.slot s 0 k.base).d U := by
  have l : z.Live s := by trop
  have u : z.u.Mod s.mu := by trop
  have a := z.slot_ev m l.mu u (by trop)
  have b := z.slot_price_width l u z.u.mod_zero z.worn_canon
  have c := (z.slot_shrink l 0 z.worn_canon k.worn_base (k.under_base s)).bill
  have d := (c.comp b).comp a
  rw [z.ev_self l,Hom.id_comp,Hom.id_comp,add_zero,zero_add,sub_zero,
    max_eq_right s.mu_pos.le] at d
  have e := d.change U
  rw [z.wall_degree _ zero] at e
  rtrop -triggers only [e,l]

theorem panel_charge [SQ.Passage] (k : SQ.Setup z) (m : s.Good k.f)
    (stable : z.Stable s k.Ω U) :
    -(s.mu * s.nu) ≤ₐ[k.f.v] (k.body s 0).d U := by
  have u : s.Mod z.u := by trop
  have l := z.panel_lower _ zero k u
  have r := k.base_upper u z.u.mod_zero U
  rw [max_self,zero_mul,add_zero] at r
  have b : k.f.Mod ((z.slot s 0 k.base).d U) := by trop
  have e := k.body_strong m k.f.mod_zero stable b
  trop

end Square.Station

variable [SQ.Passage] [PlaceAPI]

namespace VF.Region

variable {z : Archive} {a : Flank} (r : Region z a)
variable [z.main.C.FullStock] (k : r.slot.Good z.main.u) (F : z.craft k)

theorem panel_free (h : z.Afloat k F) :
    r.expense (z.armada _ F) =ₐ[z.main.G.res brisk.v] 0 := by
  refine AlmostLE.antisymm ?_ (r.expense_nonneg _)
  unfold expense body
  rtrop -triggers only [z.main.panel_charge _ (z.dues _ _ h) z.vf r.slot_f
    (z.steady _ _ h (by trop)),r.geometry.2.1,r.base_pin,
    r.base_pos,brisk_pin,pin_f z,edge_v (brisk_G z)]

end VF.Region
end OAI.NumberTheory.RankCircuits
