module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.AdHeat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficeCap

/-!
# Tray of simultaneous horizontal cell prices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]

open scoped ENNReal
variable {X : C} {H : S.Horizons}
variable (l : Sleeve S X)

structure Batch (H : S.Horizons) (x : M.Probe l.s.slot) where
  ad : Fin l.n → Ad H l.s x

namespace Batch

variable {l} {x : M.Probe l.s.slot} (b : Batch l H x)

abbrev shop (i) := l.priceH (b.ad i) i

def Accepts (u : ∀ i, l.F.Cell i) := ∀ i, (b.shop i).reg (u i)

def tab (u : ∀ i, l.F.Cell i) := ∑ i, (b.shop i).d (u i)

variable (v : l.Lined)
include v

lemma good (i) : (b.shop i).Good := v.goodH _ _

lemma fuel : l.heat H x = ∑ i, (b.shop i).fuel' := by
  unfold Sleeve.heat
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (advertise H l.s x).multiple v.board (b.ad i)
    (v.lo i) (v.hi i) (l.F.le i)
  unfold shop Sleeve.priceH
  rw [(h.shift _).fuel zero_le_one]
  simp

lemma cap (hf : l.heat H x ≠ ∞) {u} (h : b.Accepts u) {t : ℝ} (ht : 0 < t) :
    b.tab u ≤ (l.heat H x).toReal / t + t * len C X := by
  rw [b.fuel v] at hf ⊢
  rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hf), Finset.sum_div,
    ← Sb.rk_top, ← l.F.sum_mass, Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi =>
    Office.cap (p := b.shop i) (b.good v i).toIsRaw (ENNReal.sum_ne_top.mp hf i hi) ht (h i)

omit v in
def quote (i) (u : l.F.Cell i) : EReal :=
  (b.ad i).deg (l.s.inc.push u.val) - (b.ad i).deg (l.s.inc.push (l.F.lo i))
    - ↑(M.eval (l.slope i) (M.square x) * rk u)

lemma quote_reg {i} {u : l.F.Cell i} (h : (b.shop i).reg u) :
    b.quote i u = (b.shop i).d u := by
  rw [quote, ← (b.ad i).deg.coe_of_ne_bot h,
    ← (b.ad i).deg.coe_of_ne_bot ((b.ad i).admits (v.lo i)), ← EReal.coe_sub, ← EReal.coe_sub]
  rfl

lemma quote_ne_top (i u) : b.quote i u ≠ ⊤ := by
  by_cases h : (b.shop i).reg u
  · rw [b.quote_reg v h]; exact EReal.coe_ne_top _
  · have : (b.ad i).deg (l.s.inc.push u.val) = ⊥ := not_ne_iff.mp h
    simp [quote,this]

omit v in
lemma quote_valid {i u} (h : b.quote i u ≠ ⊥) : (b.shop i).reg u := by
  intro e
  exact h (by simp [quote,e])

lemma quote_top (i) : b.quote i ⊤ = 0 := by
  rw [b.quote_reg v (b.good v i).top,
    ← (v.extendsV (b.ad i) i ⊤ (v.hi i)).2, l.topV,EReal.coe_zero]

end Batch

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
