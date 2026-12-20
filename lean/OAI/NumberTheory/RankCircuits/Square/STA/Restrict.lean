/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Width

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

theorem Ticket.rent_diameter {z : Station} {i j : ℕˢ}
    (a : z.Ticket s x i) (b : z.Ticket s y j) :
    (a.rent : ℝˢ) - b.rent ≤ₐ[z.r.v] z.tax s := by
  rtrop [a.rent_upper,b.rent_lower,z.tax_covers s]

theorem Ticket.res_between {z : Station} {i j : ℕˢ}
    (a : z.Ticket s (z.fare z.q i + x) i)
    (b : z.Ticket t (z.fare z.q j + x) j) (ht : t ≤ s) (hm : z.Worn M) :
    (a.deck M).Budget z.u (b.deck M) (z.res s t) (z.tax t) := by
  have c : z.Ticket t (z.fare z.q i + x) i := ⟨b.live,a.wide,a.seat⟩
  have h : (c.deck M).Budget z.u (b.deck M) (Hom.id _) (z.tax t) := by
    rcases le_total i j with h|h
    · exact (c.ascend b h (by trop) hm).bill.relax (by trop)
    refine (b.ascend c h (by trop) hm).bill.reverse.relax ?_
    have u := c.vol hm
    have v := b.vol hm
    rw [add_sub_cancel_left] at u v
    rtrop -triggers only [u,v,c.rent_diameter b,z.gaps]
  simpa only [Hom.id_comp,zero_add] using h.comp (a.arrow_res c ht hm).bill

open Terrace

theorem slot_res (hs : z.Live s) (ht : t ≤ s) (hx : z.u.Mod x) (hm : z.Worn M) :
    (z.slot s x M).Budget z.u (z.slot t x M) (z.res s t) (z.tax t) := by
  rw [z.slot_eq hs,z.slot_eq (hs.mono ht)]
  generalize_proofs a b
  revert a b
  rw [widen_at z s hx,widen_at z t hx]
  intro a b; exact a.res_between b ht hm

end Station
end OAI.NumberTheory.RankCircuits.Square
