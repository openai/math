/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Paint
public import OAI.NumberTheory.RankCircuits.Square.WC.Budget

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees
namespace Curve.Bundle

variable {z : Station}
  {X Y : z.C.Obj} {X' Y' : HPrime → z.H.Obj}
  {a : z.curve.Bundle X X'}

theorem Arrow.bill {b : z.curve.Bundle Y Y'} {f g} (h : a.Arrow b f g) :
    a.Budget z.u b f 0 :=
  h.budget (by trop)

theorem Shrink.bill {b : z.curve.Bundle X Y'} {i} (h : a.Shrink b i) :
    b.Budget z.u a (Hom.id _) 0 :=
  h.budget (by trop)

end Curve.Bundle

namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {s t : Slot} {x y : ℝˢ} {p : HPrime} {M N : Swatch}

open Terrace

theorem slot_arrow_id (hs : z.Live s) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : z.Worn M) (h : x ≤ₐ[z.sharp.v] y) :
    (z.slot s x M).Arrow (z.slot s y M) (Hom.id _) (fun _ => Hom.id _) := by
  rw [z.slot_eq hs,z.slot_eq hs]
  refine Ticket.ascend _ _ le_rfl ?_ hm
  rw [widen_at z s hx,widen_at z s hy]
  trop

theorem slot_price_width (hs : z.Live s) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : z.Worn M) :
    (z.slot s x M).Budget z.u (z.slot s y M) (Hom.id _) (max 0 (x-y) * s.nu) := by
  rcases le_total x y with h|h
  · exact (z.slot_arrow_id hs hx hy hm (by trop)).bill.relax (by trop)
  refine (z.slot_arrow_id hs hy hx hm (by trop)).bill.reverse.relax ?_
  rw [max_eq_right (by trop),sub_mul]
  rtrop -triggers only [z.slot_vol hs hx hm,z.slot_vol hs hy hm]

theorem slot_width (hs : s.Mod z.u) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : z.Worn M) (h : x ≤ₐ[z.u.v] y) :
    (z.slot s x M).Budget z.u (z.slot s y M) (Hom.id _) 0 :=
  (z.slot_price_width (s := s) (by trop) hx hy hm).relax (by trop)

theorem slot_ev (hs : s.Mod z.u) (hx : z.Width x) (hy : z.u.Mod y)
    (h : x ≤ₐ[z.u.v] y) :
    (z.sec x).Budget z.u (z.slot s y .canon) (z.ev s x) 0 := by
  have f := z.slot_arrow_ev (s := s) (by trop) hx (y := x) (by trop) (by trop)
  simpa only [Hom.id_comp,zero_add] using
    (z.slot_width hs (by trop) hy z.worn_canon h).comp f.bill

theorem slot_ver (hs : s.Mod z.u) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : z.Worn M) (hn : z.Worn N) {A} (ha : z.OK A)
    (h : x + z.ht A ≤ₐ[z.u.v] y)
    (k : ∀ p, z.Has p → z.FliesV s p (M p) (N p) A) :
    (z.slot s x M).Budget z.u (z.slot s y N) (z.ver s A) 0 := by
  have hy' : z.u.Mod (x + z.ht A) := by trop
  have f := z.slot_arrow_ver (by trop) hx hy' hm hn ha (by trop) k
  simpa only [Hom.id_comp,zero_add] using (z.slot_width hs hy' hy hn h).comp f.bill

section

/-- Small self-penalty unit at a slot. -/
@[trop_unfold] def tax (z : Station) (s : Slot) := (z.K0 + 2) * s.self
@[legal] theorem legal_tax : Legal z.tax := by unfold tax; legal

theorem tax_covers (s : Slot) : z.K0 * s.self + s.mu * s.nu ≤ z.tax s := by
  rw [tax,add_mul]
  have mu : s.mu ≤ s.t := mul_le_of_le_one_right (by trop) s.ell_lt.le
  have := mul_le_mul_of_nonneg_right mu s.nu_pos.le
  trop

theorem tax_std (s : Slot) : z.tax s ≼ s.self := by trop

end

theorem slot_critical (hs : s.Mod z.u) :
    (z.slot s s.mu .canon).Budget z.u (z.sec s.mu) (Hom.id _) (z.tax s) := by
  have hs' : z.Live s := by trop
  have h := z.slot_ev hs hs'.mu (show z.u.Mod s.mu by trop) (by trop)
  rw [z.ev_self hs'] at h
  refine h.reverse.relax ?_
  rw [z.sec_vol]
  rtrop [z.slot_vol_canon hs' (show z.u.Mod s.mu by trop),z.intercept_upper hs',z.tax_covers s]

theorem slot_upper_canon (hs : s.Mod z.u) (hx : z.u.Mod x) (U : (z.X s).Sub) :
    (z.slot s x .canon).d U ≤ₐ[z.u.v] z.tax s + max x 0 * s.nu := by
  have a := z.slot_price_width (s := s) (by trop) hx (y := s.mu) (by trop) z.worn_canon
  have b := (z.slot_critical hs).comp a
  rw [Hom.id_comp] at b
  have c : max 0 (x-s.mu) * s.nu ≤ max x 0 * s.nu :=
    mul_le_mul_of_nonneg_right (by trop) s.nu_pos.le
  rtrop -triggers only [b.change U,z.sec_upper U,c,z.gaps]

end Station
end OAI.NumberTheory.RankCircuits.Square
