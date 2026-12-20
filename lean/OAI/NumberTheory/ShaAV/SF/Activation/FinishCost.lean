module

public import OAI.NumberTheory.ShaAV.SF.Activation.Canonical
public import OAI.NumberTheory.ShaAV.SF.Activation.White
import OAI.NumberTheory.ShaFiniteness.Activation.Duty
public import OAI.NumberTheory.ShaAV.SF.Activation.Interface

/- Modified from ShaFiniteness.Activation.FinishCost; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

open Jets MeasureTheory

variable {c} [PriceTheory]

private lemma White.paid {X : c.Cut} (h : c.White X) (hx : c.S.Mask c.slot X) :
    c.S.paid c.S.view c.dose.hist c.slot X ≤
      (actSlot c.q).rate * (c.cash * len X + (actSlot c.q).width * (scale c.q / u.P)) := by
  refine (c.dose.paid_bound hx).trans (mul_le_mul_of_nonneg_left ?_
    (actSlot c.q).rate_pos.le)
  have one (v) : -pair (c.showFlag (c.dose.Q v)) (indic X) ≤
      c.cash * len X + (actSlot c.q).width * (scale c.q / u.P) := by
    linarith only [(abs_le.mp (h.error_charge v)).1]
  refine (Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (one v) (VPlace.weight_pos v).le)).trans_eq ?_
  rw [← Finset.sum_mul, VPlace.sum_weight, one_mul]

lemma White.cost {X : c.Cut} (h : c.White X) (hx : c.S.Mask c.slot X) :
    c.dose.cost c.slot X ≤ c.critical.balance X + scale c.q / u.P := by
  let r := (actSlot c.q).rate
  let m := (actSlot c.q).width
  let e := scale c.q / u.P
  let p := pair (c.dose.quoteOn c.slot) (indic X)
  let b := c.S.paid c.S.view c.dose.hist c.slot X
  have price : c.critical.price X = (c.dose.can c.slot m).price X + b :=
    c.S.price_paid c.S.view c.dose.hist c.slot _ hx.good
  have qp : p ≤ m * e - c.cash * len X :=
    le_sub_iff_add_le.mpr (abs_le.mp h.error_quote).2
  have err : b + r * p ≤ e := calc
    _ ≤ _ := add_le_add (h.paid hx)
      (mul_le_mul_of_nonneg_left qp (actSlot c.q).rate_pos.le)
    _ = (2 * (r*m)) * e := by dsimp [r,m,e]; ring
    _ ≤ e := mul_le_of_le_one_left (by unfold e; money) (by
      unfold r m
      rw [(actSlot c.q).rate_mul]
      linarith [(actSlot_nu_bounds c.q).2])
  change c.critical.mass - (c.dose.can c.slot m).price X + r * p ≤
    c.critical.mass - c.critical.price X + e
  rw [price]
  linarith only [err]

variable (v : VoucherV d c.q) {J : ArchKitV d.arena} {Y Z : c.Flag}
variable {s : SwitchV d.arena c.M} {T : d.script.Bop}

/-- Cost of the printed flag. -/
lemma Primer.test (h : c.Primer v.w J v.N Y Z) (tensor : c.Tensor)
    (ticket : v.plan.ticket c.S.fee ≤ scale c.q * u.L ^ 4)
    (spec : SpecsV v.w J c.l s T) :
    c.Test (c.printFlag v.N T Z) := by
  have op := c.operator spec
  have m := h.masked_print op.rat
  refine ⟨m.simple, h.cap_print T, m.mem, ?_⟩
  have white (t) : c.White (cut (c.printFlag v.N T Z) t) := by
    obtain ⟨_,_,w⟩ := h.clean_work tensor
    exact white_unwarp (fun _ => (w _).white) op.rat (fun σ => (op.eligible σ).supp) op.bijective _
  refine (tally_mono m.simple m.simple (g := fun X => c.critical.balance X + scale c.q / u.P)
    (fun t _ => White.cost (white t) (m.mem _))).trans ?_
  refine (tally_add m.simple c.critical.balance (fun _ => scale c.q / u.P) _ _).le.trans ?_
  rw [tally_const _ _ (by norm_num [C0])]
  refine (add_le_add (h.canonical v ticket spec) le_rfl).trans ?_
  money

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
