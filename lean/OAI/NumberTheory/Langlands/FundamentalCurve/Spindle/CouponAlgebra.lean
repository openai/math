module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Stamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Coupon

/-!
# The second-gap identity on a coupon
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

open Entangle
open scoped Matrix.Norms.Elementwise

private lemma residual {ι : Type} [Fintype ι] (p : ι → ℝ)
    (κ) (s : Leaf) (h : Correct κ s)
    (a : Fin 2) (f : ι → Plane → ℝ)
    (hf : ∀ x y, s.g (probe a x) (probe a y) = ∑ i, p i * (f i x * f i y))
    (x y : Plane) :
    s.b (probe a x) (probe a y) =
      s.e (probe a x) (probe a y) -
      ∑ i, p i * (f i x * f i y - κ a * ((f i (x+y)-f i x-f i y)/2)^2) := by
  have he : s.g (mix a x y) (mix a x y) =
      ∑ i, p i * ((f i (x+y)-f i x-f i y)/2)^2 := by
    simp only [mix_polar, Form.smul1, Form.sub1, Form.smul2, Form.sub2, hf,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring
  rw [State.b, h.h_eq, Form.sub_app, Form.add_app, cross_probe, ite_eq_left rfl, he, hf]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (κ a), ← Finset.mul_sum]
  ring

namespace Coupon

open CategoryTheory.Langlands

variable {X : C} {b : Album S} {s : Leaf} {l : Sleeve S X}
variable {p : l.Band} {σ : Triple} {tok : b.Token l.s} {t : Fin l.n → Triple} {w : Plane → ℝ}
variable (h : Coupon b s l p σ tok t w)
include h

lemma error [Abel N] [Measured N] [TensorExact C] (L : S.Laws) (x y) :
    l.error p x y = s.b (aFee x) (aFee y) := by
  rw [h.valid.error_shift L p σ, ← h.eAA]
  exact (residual l.prob _ _ h.correct 0 (fun i => fee p σ (l.slope i)) h.gAA x y).symm

lemma penny :
    ∑ i, l.prob i * det (t i) = - s.b (bFee a0) (bFee a1) := by
  have he := residual l.prob _ _ h.correct 1 (fun i => diag (t i)) h.gBB a0 a1
  rw [← bFee, ← bFee, h.eBB] at he
  rw [he, zero_sub, neg_neg]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp [a0,a1,diag,form,det]; ring

end Coupon

lemma rider_mass {X : C} {l : Sleeve S X} {b : Album S} (hb : b.Valid)
    (hl : l.Valid) {tok : b.Token l.s} {t w} (hr : b.rides tok l.F t w) :
    ∑ i, l.prob i • t i = 0 := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Sleeve.prob,
    div_mul_eq_mul_div, ← Finset.sum_div]
  rw [(hb.quality hr hl).1, zero_div]

lemma Coupon.cross {X : C} {b : Album S} {s : Leaf} {l : Sleeve S X}
    {p σ tok t w} (h : Coupon b s l p σ tok t w) (hb : b.Valid)
    {g} (hg : l.Labels p g) (x y) :
    ∑ i, l.prob i * (diag (g i) x * diag (t i) y) = s.g (aFee x) (bFee y) := by
  have e : ∑ i, l.prob i * diag (t i) y = 0 := by
    simpa [← Stamp.read_eq] using congrArg (Stamp.read y) (rider_mass hb h.valid h.rides)
  rw [h.gAB]
  symm
  calc
  _ = ∑ i, l.prob i * ((diag (g i) x + fee p σ l.mean x) * diag (t i) y) :=
    l.prob_congr fun i hi => by rw [hg.fee_eq σ x i hi]
  _ = _ := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib, mul_left_comm _ (fee p σ l.mean x),
      ← Finset.mul_sum, e, mul_zero, add_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
