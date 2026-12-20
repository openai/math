/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Branch
public import OAI.NumberTheory.RankCircuits.Square.STA.Fork

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {s t : Slot} {x y : ℝˢ} {p : HPrime} {M N : Swatch}

section
variable {l r : Slot} {c : ℝˢ}

theorem slot_vol_up (hs : z.Live s) (hx : z.u.Mod x) :
    (z.slot s x .canon).vol ≤ₐ[z.u.v] z.K0 * s.self + x * s.nu := by
  rtrop [z.slot_vol_canon hs hx,z.intercept_upper hs]

private theorem halves_volume (hs : z.Live s) (hx : z.u.Mod s.mu) (h : s.Halves c l r) :
    (z.slot l s.mu .canon ×ᵥ z.slot r s.mu .canon).vol ≤ₐ[z.u.v] 5 * z.tax s := by
  have e : s.mu*l.nu + s.mu*r.nu = s.mu*s.nu := by rw [← mul_add,h.nu]
  have f : z.K0*l.self + z.K0*r.self ≤ 5*(z.K0*s.self) := by
    rw [← mul_add, mul_left_comm (5:ℝˢ)]
    exact mul_le_mul_of_nonneg_left h.self_bound (by trop)
  rtrop -triggers only [e,f,z.tax_covers s,show 0 ≤ s.mu * s.nu by trop,z.gaps,
    z.slot_vol_up (hs.mono h.left) hx,z.slot_vol_up (hs.mono h.right) hx,
    (z.slot l s.mu .canon).vol_prod (z.slot r s.mu .canon)]

private theorem critical_res (hs : z.Live s) (ht : t ≤ s) (hx : z.u.Mod s.mu) :
    (z.sec s.mu).Budget z.u (z.slot t s.mu .canon) (z.res s t) 0 := by
  have e := z.res_ev hs ht hs.mu
  rw [z.ev_self hs,Hom.comp_id] at e
  rw [e]
  exact (z.slot_arrow_ev (hs.mono ht) hs.mu hx (by trop)).bill

private theorem project {X Y Z : z.C.Obj} {X' Y' Z' : HPrime → z.H.Obj}
    {a : z.curve.Bundle X X'} {b : z.curve.Bundle Y Y'} {d : z.curve.Bundle Z Z'}
    {f : X ⟶ₕ Y} {g : X ⟶ₕ Z} {D : X ⟶ₕ X}
    (h : Fork.Shows (f.pair g) D)
    (u : a.Budget z.u b f 0) (v : a.Budget z.u d g 0) (e : a.vol = 0) :
    a.Budget z.u a D (b ×ᵥ d).vol := by
  have k := u.pair v
  rw [zero_add] at k
  have eq : ((f.pair g).inv h.bij).comp (f.pair g) = Hom.id _ := by
    ext; rw [Hom.comp_apply,Hom.inv_apply,Hom.id_apply]
  have back := k.inverse _ (by ext <;> simp only [Hom.comp_apply,Hom.apply_inv,Hom.id_apply]) eq
  have l := back.comp (((b.arrow_id.prod (d.arrow_zero d)).bill).comp k)
  rw [← h.left,← Hom.comp_assoc,eq,Hom.id_comp,zero_add,zero_add,zero_add,e] at l
  exact l.relax (by rtrop -triggers only [z.gaps])

end

theorem critical_rad (hs : z.Live s) (hx : z.u.Mod s.mu) (c : ℝˢ) :
    (z.sec s.mu).Budget z.u (z.sec s.mu) (z.rad s c) (5 * z.tax s) := by
  rcases le_or_gt c s.a with h|a
  · rw [(z.rad_sized hs).of_le h]
    exact (arrow_zero _ _).bill.relax (by trop)
  rcases le_or_gt s.b c with h|b
  · rw [(z.rad_sized hs).of_ge h]
    exact (arrow_id _).bill.relax (by trop)
  obtain ⟨l,r,h⟩ := Slot.exists_halves a b
  exact (z.project (z.fork hs h)
    (z.critical_res hs h.left hx) (z.critical_res hs h.right hx) (by rw [z.sec_vol])).relax
      (z.halves_volume hs hx h)

theorem slot_rad (hs : s.Mod z.u) (hx : z.u.Mod x) (hm : z.Worn M) (c : ℝˢ) :
    (z.slot s x M).Budget z.u (z.slot s x M) (z.rad s c) (6 * z.tax s) := by
  have ls : z.Live s := by trop
  have hy : z.u.Mod s.mu := by trop
  refine z.slot_shift_to (y' := s.mu) hs hs hx hx hy (by trop) hm hm
    (fun e he => z.rad_ver ls he c) ?_
  intro e he _
  apply z.slot_transfer ls ls _ (by trop) z.worn_canon z.worn_canon he he
    (fun p hp => ⟨_,z.slot_spec_rad ls hp _ _ (he p hp) c⟩)
  have f := (z.slot_ev hs ls.mu hy (by trop)).comp
    ((z.critical_rad ls hy c).comp (z.slot_critical hs))
  rw [z.ev_self ls,Hom.id_comp,Hom.comp_id] at f
  exact f.relax (by trop)

end Station
end OAI.NumberTheory.RankCircuits.Square
