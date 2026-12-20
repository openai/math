/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Stage.Debit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Stage
open Tariff
open scoped Bounds

variable {z : Station} (S : Stage z)
variable [PlaceAPI]
variable [SQ.Passage]


open Desk

theorem stable {U} (h : S.k.f.Mod (S.base.raw U).val) :
    z.Stable S.s S.k.f U := by
  apply S.k.body_stable S.good (x:=0) (by trop)
  rw [raw] at h
  rtrop only [h]

theorem still_iso (i : S.V.Aut)
    (fixed : ∀ U, z.Stable S.s S.k.f U → i.image U ⊆ₐ[S.k.f] U) :
    S.base.Still i := by
  intro U u
  have h := (fixed U (S.stable (by rtrop only [u]))).tiny
  have e : U.delta (i.image U) = 2*(i.image U).leak U := by
    rw [Sub.delta,Sub.leak,Sub.leak,Iso.dim_image,inf_comm]; ring
  rw [delta,e]
  rtrop only [h]

theorem still_inverse {a} (pa : S.Lite a) (n : a ≠ 0) :
    S.base.Still (S.scalarIso a).symm := by
  apply S.still_iso
  intro U u
  rw [S.scalarIso_inv pa n]
  exact u.scalar _ pa.inv.price

def clip (x : ℝˢ) : z.G.R :=
  z.G.res' (min S.k.f.v (max (-S.k.f.v) x)) (by trop)

@[legal] theorem legal_clip : Legal S.clip := by unfold clip; legal

theorem clip_eq {x} (h : S.r.Mod x) : S.clip x = z.G.res x := by
  unfold clip Scale.res'
  rw [max_eq_right (by trop),min_eq_right (by trop)]

def fee (D : Tariff z.k) := S.clip (S.amount D)
@[legal] theorem legal_fee : Legal S.fee := by unfold fee; legal

variable {S} {D E : Tariff z.k}
theorem Modest.fee_eq (d : S.Modest D) : S.fee D = z.G.res (S.amount D) :=
  S.clip_eq d.amount

theorem Modest.fee_mod (d : S.Modest D) : S.fee D ≼ₐ[S.D.r] 1 := by
  rtrop only [d.amount,d.fee_eq]

theorem Modest.fee_nn (d : S.Modest D) (p : 0 ≤ D) : 0 ≤ S.fee D := by
  rtrop only [d.amount,d.fee_eq,S.amount_nn p]

theorem Modest.fee_add (d : S.Modest D) (e : S.Modest E) : S.fee (D+E) = S.fee D + S.fee E := by
  rw [(d.add e).fee_eq, amount_add, d.fee_eq,e.fee_eq]
  exact Scale.res_add (by trop only [d.amount]) (by trop only [e.amount])

theorem Modest.fee_sub (d : S.Modest D) (e : S.Modest E) : S.fee (D-E) = S.fee D - S.fee E := by
  rw [eq_sub_iff_add_eq,← (d.sub e).fee_add e,sub_add_cancel]

theorem Loan.fee_debit (L : S.Loan) : S.fee L.debit = L.bill := by
  rw [L.modest.fee_eq,L.debit_amount,bill]

/-- Alignment at the base, including the scalar frame change on cuts. -/
def HasAlign (S : Stage z) (D : Tariff z.k) :=
  ∃ i, S.base.Still i ∧ S.base.Align (S.adel D) i (S.fee D)

theorem Modest.free (d : S.Modest D) (t : S.amount D =ₐ[S.r.v] 0) : S.HasAlign D := by
  refine ⟨(S.scalarIso (pivot D)).symm, S.still_inverse (S.pivot_lite d) (pivot_spec D).1, ?_⟩
  have f := Label.flow_align (S.reframe D) (S.unframe D)
  have b : z.u.Mod (S.band D) := by trop only [d.band]
  have w : S.base.Align (S.arc (S.band D)) (Iso.refl _) 0 := by
    rw [S.amount_eq] at t
    apply Label.flow_align
    · exact S.width (by trop) b (by rw [zero_sub,mul_neg]; trop -triggers only [t])
    rw [Iso.symm_refl]
    exact S.width b (by trop) (by rw [sub_zero]; exact t.le)
  have g := w.trans f.symm
  rw [Iso.refl_trans,neg_zero,add_zero] at g
  exact g.update S.balanced.len (by rtrop only [t,d.fee_eq])

/-- Debit equivalence. -/
theorem Loan.equiv (L : S.Loan) (d : S.Modest D) :
    S.HasAlign D ↔ S.HasAlign (D - L.debit) := by
  unfold HasAlign
  rw [d.fee_sub L.modest,L.fee_debit,sub_eq_add_neg (S.fee D)]
  constructor
  · rintro ⟨i,s,a⟩
    exact ⟨i,s,by simpa using a.trans (L.align d)⟩
  · rintro ⟨i,s,a⟩
    exact ⟨i,s,by simpa [add_assoc] using a.trans (L.align d).symm⟩

theorem Modest.align (d : S.Modest D) : S.HasAlign D := by
  rcases le_total 0 (S.amount D) with p|p
  · obtain ⟨L,_,_,e⟩ := Loan.issue S.k.has₁ S.k.near₁ S.k.coat₁ p d.amount
    apply (L.equiv d).mpr
    apply (d.sub L.modest).free
    rw [amount_sub,L.debit_amount]
    trop -triggers only [e]
  · obtain ⟨L,_,_,e⟩ := Loan.issue S.k.has₁ S.k.near₁ S.k.coat₁
      (neg_nonneg.mpr p) (by trop -triggers only [d.amount])
    rw [← add_sub_cancel_right D L.debit]
    apply (L.equiv (d.add L.modest)).mp
    apply (d.add L.modest).free
    rw [amount_add,L.debit_amount]
    trop -triggers only [e]

theorem Modest.balanced (d : S.Modest D) : (S.adel D).Balanced (S.fee D) := by
  obtain ⟨_,_,a⟩ := d.align
  simpa using S.balanced.align a

theorem Modest.tint (d : S.Modest D) : S.base.Tint (S.adel D) (S.fee D) := by
  obtain ⟨_,s,a⟩ := d.align
  exact a.tint S.balanced s

theorem Modest.tint_to (d : S.Modest D) (e : S.Modest E) :
    (S.adel D).Tint (S.adel E) (S.fee (E-D)) := by
  rw [e.fee_sub d,sub_eq_add_neg,add_comm]
  exact d.tint.symm.trans e.tint

theorem Modest.drop {R} (d : S.Modest D) (r : S.Modest R) (p : 0 ≤ R) :
    (S.adel D).tag.Drop (S.adel (D-R)).tag (S.fee R) :=
  Label.drop d.balanced ((d.sub r).tint_to d)
    (S.inc_flow (d.sub r) d (sub_le_self _ p)) (r.fee_nn p) r.fee_mod
    (by rw [sub_sub_cancel]; exact .refl _)

end Stage
end OAI.NumberTheory.RankCircuits.MW
