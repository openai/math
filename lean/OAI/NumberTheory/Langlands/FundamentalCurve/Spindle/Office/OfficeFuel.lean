module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficeEcho
import OAI.NumberTheory.Langlands.FuelAlgebra
import OAI.NumberTheory.Langlands.FuelShift

/-!
# Energy and raw offices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped ENNReal
namespace Office

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {p q : Office L}

abbrev Raw (p : Office L) := IsRaw p.reg p.d
abbrev Good (p : Office L) := GoodRaw p.reg p.d

lemma shiftGood (hp : p.Good) (a) : (p.shift a).Good := by
  simpa [Good,shift, sub_eq_add_neg] using hp.shift (-a)

lemma fuel_add (hp : p.Raw) (ht : p.d ⊤ = 0) (a : ℝ)
    (e : L → ℝ) (he : ∀ x, e x = p.d x + a * rk x) :
    fuel p.reg e = p.fuel' + ENNReal.ofReal (a^2 * rk (⊤ : L)) := by
  rw [funext he]
  have nn := mul_nonneg (sq_nonneg a) (rk_nonneg (⊤ : L))
  apply EReal.coe_ennreal_injective
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left nn,
    hp.fuel_shift a, ht, mul_zero, zero_add]
  rfl

lemma fuel_sub (hp : p.Raw) (hq : q.Raw)
    (h : ∀ x, p.reg x → q.reg x ∧ p.d x = q.d x) :
    p.fuel' ≤ q.fuel' :=
  fuel_le (fun t => hp.profit_le fun x hx => by
    rw [(h x hx).2]
    exact hq.net_le (h x hx).1 t) (h _ hp.top).2.ge

end Office

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
