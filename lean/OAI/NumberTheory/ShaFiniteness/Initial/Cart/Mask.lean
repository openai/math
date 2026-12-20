module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Bench

/-!
# Row version of dyadic mask pole

The argument of OAI.NumberTheory.RankCircuits.Square.STA.MaskPole, applied to a rectangular row.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle SaleRow
set_option synthInstance.maxSize 4096

open scoped CastFees
namespace Station.Ticket
open Params Chassis Sheets Plates Trial Factory

variable {z : Station} {s : Slot} {x y : ℝˢ} {n : ℕ} {i : ℕˢ}
    (a : z.Ticket s x i) (b : z.Ticket s y i)
    (A : Fin (n+1) → z.branch)

theorem bench : z.Bench (a.deck (z.untwist i .canon)) (z.perron s x i) :=
  .mk _ a.straight

include a in
private theorem pull_MMN (ha : ∀ j, z.CheapB (A j)) :
    (((block n (z.perron s x i)).prod (z.perron s y i)).preimage
      (stripe (fun j => z.br s (A j))).graph).zone = z.MMN s x y A := by
  let row := stripe (fun j => z.column s x (A j))
  let g := z.ver s (z.powMat z.q (-i))
  have e : (stripe (fun j => z.br s (A j))).comp (block n (z.perron s x i)) =
      g.comp (-row) := by
    unfold row column
    rw [stripe_neg, neg_neg, comp_stripe, stripe_block]
    congr 1; funext j
    have h : (z.br s (A j)).comp g = g.comp (z.br s (A j)) :=
      z.br_scalar_comm a.live a.seat.cheapNeg (ha j)
    rw [perron, ← Hom.comp_assoc,h,Hom.comp_assoc]
  unfold MMN
  congr 1; ext v
  simp [rowN]
  rw [← Hom.comp_apply,e,Hom.comp_apply,perron,Hom.comp_apply,Hom.neg_apply]
  exact ⟨fun h => neg_eq_iff_add_eq_zero.mp (a.turnBack.1 h), fun h =>
    congrArg g.apply (neg_eq_iff_add_eq_zero.mpr h)⟩

private theorem credit_bound {P H B : z.G.R} {v : ℝˢ}
    (h : (P+B : z.G.R) ≤ₐ[z.h.v] (H:ℝˢ)) (k : H ≤ z.G.res v) (m : z.G.Mod v) :
    (P:ℝˢ) ≤ₐ[z.r.v] v - B := by rtrop [z.gaps]

variable (price : PriceN z.toPlates n)
    (app : 1 ≼ₐ[z.G.v] s.mu) (hd : z.Dyad s)
    (ha : ∀ j, z.OkB (A j)) (hc : ∀ j, z.CheapB (A j)) (ht : ∀ j, z.htB (A j) ≤ 0)

include price app hd ha hc ht

private theorem booked_row (hw : x + z.credit ≤ₐ[z.sharp.v] y) :
    ((a.deck (z.untwist i .canon)).rack n).Budget z.r (b.deck (z.untwist i .canon))
      ((z.ver s z.bank).comp (stripe (fun j => z.br s (A j))))
      (y*s.nu + z.K0*s.self - b.base) := by
  have cv : z.CheapB (z.vert z.bank) := by simpa using z.bank_cheap
  have cb (j) : z.CheapB (z.booked (A j)) := by
    change z.CheapB (z.vert z.bank * A j)
    trop [hc j]
  rw [comp_stripe, show (fun j => (z.ver s z.bank).comp (z.br s (A j))) =
      (fun j => z.br s (z.booked (A j))) from funext fun j =>
        (z.br_mul a.live cv (hc j)).symm]
  have h := (a.bench.rack n).pole_le b.bench (stripe (fun j => z.br s (z.booked (A j))))
  rw [← base,pull_MMN a _ cb] at h
  refine ⟨le_rfl,?_⟩
  have k : z.height (z.MMN s x y (fun j => z.booked (A j))) ≤ z.G.res (y*s.nu + z.K0*s.self) :=
    price A a.live app a.wide b.wide hd ha ht hw
  exact credit_bound h k (by trop)

theorem dyad_row :
    ((a.deck (z.untwist i .canon)).rack n).Budget z.r
      (a.deck (z.advance (z.untwist i .canon))) (stripe (fun j => z.br s (A j))) (z.tax s) := by
  have c : z.Ticket s (x + z.credit) i := ⟨a.live, by trop [a.wide],a.seat⟩
  have hm := z.worn_canon.untwist a.seat
  have g := a.arrow_ver c (z.worn_advance hm) hm
    (show z.OK z.bank from z.ok_natMat _) (by trop [z.bank_ht])
    (fun p hp => z.bank_flies _ _ _ hp)
  have full := z.ver_full a.live z.bank_cheap z.bank_full
  have left : ((z.ver s z.bank).inv full).comp (z.ver s z.bank) = Hom.id _ := by
    ext; simp
  have h := ((g.budget le_rfl).inverse _ (by ext; simp) left).comp
    (a.booked_row c A price app hd ha hc ht (by trop))
  rw [← Hom.comp_assoc,left,Hom.id_comp,← base,add_mul,mul_comm z.credit] at h
  have e := a.shift (z.worn_advance hm) hm
  rw [← base,← a.rent_add] at e
  exact h.relax (by rtrop [a.rent_lower,z.index_advance a.live hm,z.tax_covers s])

end Station.Ticket

namespace Station
open Terrace Params Chassis Sheets Plates Trial Factory

variable (z : Station) {s : Slot} {x : ℝˢ} {n : ℕ} {M N : Swatch}

theorem slot_row (price : PriceN z.toPlates n)
    (hs : s.Mod z.u) (hd : z.Dyad s) (app : 1 ≼ₐ[z.G.v] s.mu)
    (hm : z.Worn M) (hn : z.Worn N)
    (A : Fin (n+1) → z.branch) (ha : ∀ j, z.OkB (A j)) (ht : ∀ j, z.htB (A j) ≤ 0)
    (route : ∀ j, z.Route s M N (A j)) :
    ((z.slot s x M).rack n).Budget z.u (z.slot s x N)
      (stripe (fun j => z.br s (A j))) (z.tax s) := by
  have hc (j) : z.CheapB (A j) := by trop [z.priceB_le (ha j), ht j]
  have ls : z.Live s := by trop
  have ho := z.worn_canon.untwist (seat z s)

  obtain ⟨P,hp,p,p'⟩ := common_lower s ho hm
  obtain ⟨Q,hq,q,q'⟩ := common_upper s (z.worn_advance ho) hn
  have a := ((z.slot_shrink ls x hp ho p).rack n).bill
  have b := (z.slot_shrink ls x (z.worn_advance ho) hq q).bill
  have h : ((z.slot s x P).rack n).Budget z.u (z.slot s x Q)
      (stripe (fun j => z.br s (A j))) (z.tax s) := by
    rw [show z.tax s = 0 + z.tax s + 0 by ring]
    rw [← Hom.comp_id (stripe _), ← Hom.id_comp ((stripe _).comp _)]
    apply b.comp; apply Budget.comp _ a
    rw [z.slot_eq ls,z.slot_eq ls]
    exact (Ticket.dyad_row _ A price app hd ha hc ht).coarsen (by trop)
  exact h.refine (by trop) ((z.slot_shrink ls x hp hm p').rack n)
    (z.slot_shrink ls x hn hq q') (fun v hv =>
      ⟨_,spec_stripe (fun j => z.slot_spec_br ls hv _ _ (hm _ hv) (hn _ hv) (hc j) (route j v hv))⟩)

end Station
end OAI.NumberTheory.RankCircuits.Square
