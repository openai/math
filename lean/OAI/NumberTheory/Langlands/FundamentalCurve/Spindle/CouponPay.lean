module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CouponAlgebra
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Box
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeValue

/-!
# Coupon receipt
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open CategoryTheory.Langlands


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]

section
variable {X : C} {s : Sheet S X} (hs : s.Valid) {n} (e : Fin n ≃ s.ι)

omit [LengthComplete C] in
lemma greedy_error [Abel N] [Measured N] [TensorExact C] (L : S.Laws) (p x y) :
    (sectorSleeve hs e).error p x y = 0 := by
  let d := sectorSleeve hs e
  rw [Sleeve.error, sub_eq_zero, Sleeve.sectorCost, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have m : d.F.mass i = rk (s.sector (e i)) := by
    erw [FlagChain.mass, hs.greedy_rk]
    exact add_sub_cancel_right ..
  erw [Sleeve.prob, m, Sleeve.plate]
  by_cases he : rk (s.sector (e i)) = 0
  · erw [he, zero_div, zero_mul, zero_mul]
  have u : d.slope i = s.mean (e i) := by
    erw [Sleeve.slope, m, hs.greedy_g L]
    erw [add_sub_cancel_right, inv_smul_smul₀ he]
  rw [u]
end

variable [Abel N] [Measured N] [TensorExact C] (L : S.Laws)

namespace Coupon
open scoped Matrix.Norms.Elementwise

variable {a : Album S} {b : Calorimeter S}
variable {X : C} {s : Leaf} {l : Sleeve S X}
variable {p : l.Band} {σ : Triple} {tok : a.Token l.s} {t : Fin l.n → Triple} {w : Plane → ℝ}
variable (h : Coupon a s l p σ tok t w)
include h

omit [Abel N] [Measured N] [TensorExact C] in
lemma span (x) :
    l.span (slotSq M p x) (diag σ x) ≤ s.w (aFee x) :=
  (div_le_iff₀ h.valid.pos).mpr ((h.wA x).trans_eq (mul_comm ..))

omit [Abel N] [Measured N] [TensorExact C] in
lemma cool (hb : b.Valid) (x) :
    l.cool (slotSq M p x) ≤ s.r (aFee x) := by
  rw [Entangle.State.r, le_sub_iff_add_le, h.gAA]
  refine le_trans ?_ (h.span x)
  rw [hb.span h.valid (slotSq M p x) _ (M.psd_square _)]
  simp [sq, fee]

include L

private lemma back (hb : b.Valid) :
    ∃ d ∈ box a b tok p, d.Back ∧ ∀ x,
      d.avg (fun i => (diag (d.g i) x)^2) ≤ s.w (aFee x) := by
  obtain ⟨n,e,rides⟩ := h.fallback
  let d := sectorSleeve h.valid.sheet e
  obtain ⟨g,hg⟩ := d.labels_exists p
  obtain ⟨hd,hzero⟩ := hb.sectors h.valid e
  have hz (x y) : d.error p x y = 0 := greedy_error _ _ L ..
  have hq : Quota b d p 0 := by
    intro u r x
    refine (hb.upper hd p u r x).trans ?_
    rw [hz, (hzero (slotSq M p x) (M.psd_square _)).1]; simp
  have dr := draw_issue (l := d) (tok := tok) hd rides hg hq
  refine ⟨_,dr.mem,⟨rfl,funext fun x => funext (hz x), rfl,rfl⟩,fun x => ?_⟩
  have psd : M.PSD (slotSq M p x) := M.psd_square _
  obtain ⟨hc,hi⟩ := hzero _ psd
  refine (hg.sum_sq_le hd L σ x).trans (le_trans ?_ ((hi _).trans (h.span x)))
  rw [hb.span hd _ _ psd,hc,zero_add]
  exact le_rfl

lemma paid (hb : b.Valid) (ha : a.Valid) :
    s ∈ Paid (store a b) M.a := by
  obtain ⟨g,hg⟩ := l.labels_exists p
  let v x := M.a^2 * l.cool (slotSq M p x) - 2*M.a * l.error p x x
  have q : Quota b l p v := hb.upper h.valid p
  have dr := draw_issue h.valid h.rides hg q
  obtain ⟨d,hd,bd,fd⟩ := back L h hb
  exact ⟨_,dr.placed, _,dr.mem,d,hd, {
    back := bd
    cross := h.cross ha hg
    det := h.penny
    e := h.error L
    v0 := fun x => (l.cool_nn _).trans (q.lower hb h.valid x)
    w0 := (ha.quality h.rides h.valid).2
    v := fun x => by
      rw [← h.error L]
      exact sub_le_sub (mul_le_mul_of_nonneg_left (h.cool hb x) (sq_nonneg _)) le_rfl
    w := h.wB
    g := fun x => by
      rw [h.gAA]
      simp only [← sq]
      exact hg.sum_sq_le h.valid L σ x
    t := fun x => by rw [h.gBB]; simp only [← sq]; exact le_rfl
    dg := fd }⟩

end Coupon

open scoped Matrix.Norms.Elementwise
include L

lemma coupons_stock [StopAPI] {a : Album S} {b : Calorimeter S}
    (hb : b.Valid) (ha : a.Valid) (op : OpenBank (store a b)) (hs : a.Loaded) :
    Stock (store a b) := by
  obtain ⟨s,x,hx,h,hs⟩ := hs
  refine ⟨M.a,s,x,hx,h,closure_mono ?_ hs⟩
  refine convexHull_min ?_ (StopAPI.convex op _)
  rintro y ⟨_,_,_,_,_,_,_,hc⟩
  exact hc.paid L hb ha

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
