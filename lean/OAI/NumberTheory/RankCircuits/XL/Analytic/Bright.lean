module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Wired
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Wave

/-!
# Brightness of ratios

A bright element here is Light and nonzero with Light inverse:
a modular unit. Its vertical absolute value is immediately read off
from its leading coefficient.

Apply to the Weierstrass ratios.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open HahnSeries UpperHalfPlane Filter Topology LaurentSeries

structure Bright (x : X) : Prop where
  light : Light x
  ne : x ≠ 0
  back : Light x⁻¹

def wickLead : X →*₀ ℂ where
  toFun x := (qxp x).leadingCoeff
  map_zero' := by rw [map_zero, leadingCoeff_zero]
  map_one' := by rw [map_one, leadingCoeff_one]
  map_mul' x y := by rw [map_mul, leadingCoeff_mul]

lemma wickLead_eq (x : X) : wickLead x = (qxp x).coeff (qxp x).order := leadingCoeff_eq

lemma wickLead_mem {K x} (h : x ∈ based K) : wickLead x ∈ K := by
  rw [wickLead_eq]
  exact mem_based.mp h _

lemma wickLead_res {x} (h : far x = 1) : far (x - constX (wickLead x)) < 1 := by
  rw [wickLead_eq]
  have ho : (qxp x).orderTop = 0 := mag_strictAnti.injective (h.trans mag_zero.symm)
  have : (qxp x).order = 0 := WithTop.coe_eq_coe.mp
    ((order_eq_orderTop_of_ne_zero (by intro e; simp [e] at ho)).trans ho)
  rw [this]
  exact far_sub_coeff h.le

lemma Light.wick_le [Weighted] {x} (hx : Light x)
    {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) :
    v (wickLead x) ≤ gaussV v x := by
  rw [wickLead_eq]
  exact (hx.peak hv).upper _

namespace Bright

variable {x y : X} {v : AbsoluteValue ℂ ℝ}

lemma const {c} (hc : c ≠ 0) : Bright (constX c) where
  light := .const _
  ne := (map_ne_zero _).mpr hc
  back := by rw [← map_inv₀]; exact .const _

lemma one : Bright 1 := map_one constX ▸ const one_ne_zero

lemma mul (hx : Bright x) (hy : Bright y) : Bright (x*y) where
  light := hx.light.mul hy.light
  ne := mul_ne_zero hx.ne hy.ne
  back := by rw [mul_inv]; exact hx.back.mul hy.back

lemma inv (hx : Bright x) : Bright x⁻¹ :=
  ⟨hx.back, inv_ne_zero hx.ne, by rw [inv_inv]; exact hx.light⟩

lemma div (hx : Bright x) (hy : Bright y) : Bright (x/y) :=
  (div_eq_mul_inv x y).symm ▸ hx.mul hy.inv

lemma pow (hx : Bright x) (n : ℕ) : Bright (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hx

lemma of_shape {f} (hf : Works f) (hn : ∀ τ, f τ ≠ 0) : Bright (shape f) where
  light := hf.light
  ne := hf.shape_ne (fun e => hn default (congrFun e _))
  back := hf.light.inv (hf.face_shape.symm ▸ hn)

lemma rotate (hx : Bright x) (γ : SG) : Bright (sgAct γ x) where
  light := hx.light.rat _
  ne := (map_ne_zero _).mpr hx.ne
  back := by rw [← map_inv₀]; exact hx.back.rat _

variable [Weighted]

lemma inside (hx : Bright x) {w} (hw : XPlace w) (hc : ¬ Cusp w) : w x = 1 :=
  hx.light.inside_unit hx.back hx.ne hw hc

lemma smul (hx : Bright x) (a : CX) : Bright (a • x) where
  light := hx.light.ride a
  ne := by rw [← companion_apply]; exact (map_ne_zero _).mpr hx.ne
  back := by
    rw [← companion_apply, ← map_inv₀, companion_apply]
    exact hx.back.ride a

lemma gauss (hx : Bright x) (hv : IsNonarchimedean v) :
    gaussV v x = v (wickLead x) := by
  apply le_antisymm _ (hx.light.wick_le hv)
  have h := hx.back.wick_le hv
  rw [map_inv₀, map_inv₀, map_inv₀,
    inv_le_inv₀ (v.pos ((map_ne_zero _).mpr hx.ne)) ((gaussV _).pos hx.ne)] at h
  exact h

end Bright

variable {N : ℕ} [NeZero N]

lemma Reads.head {x s} (hr : Reads N x s) {f} (hf : HasExpansion N f s)
    (i : ℤ) {a : ℂ} (ha : a ≠ 0)
    (h : Tendsto (fun τ => f τ / q N τ ^ i) atImInfty (𝓝 a)) :
    far x = notch N ^ (-i) ∧ wickLead x = a := by
  have hp : 0 < (s * single (-i) 1 - HahnSeries.C a).orderTop := by
    apply ((hf.mul (.single _)).sub (.C a)).zero_iff.mp
    change Tendsto (fun τ => f τ * q N τ ^ (-i) - a) atImInfty (𝓝 0)
    simpa only [zpow_neg, ← div_eq_mul_inv, sub_self] using h.sub_const a
  have hc (j : ℤ) (hj : j ≤ i) : s.coeff j = if j - i = 0 then a else 0 := by
    have e := coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_le_coe.mpr (sub_nonpos.mpr hj)).trans_lt hp)
    rw [coeff_sub, coeff_mul_single, sub_neg_eq_add, sub_add_cancel, mul_one,
      C_apply, coeff_single, sub_eq_zero] at e
    refine e.trans ?_
    congr 1
  have e : s.coeff i = a := by simpa using hc i le_rfl
  have hn : s ≠ 0 := by rintro rfl; exact ha e.symm
  have ho : s.order = i := by
    rw [← WithTop.coe_eq_coe, order_eq_orderTop_of_ne_zero hn]
    apply orderTop_eq_of_le
    · simpa [mem_support, e]
    intro j hj
    by_contra! hij
    exact hj ((hc j hij.le).trans (ite_eq_right (by omega)))
  constructor
  · rw [hr.far_eq (hr.ne.mp hn), ho]
  change (qxp x).leadingCoeff = _
  rw [hr, widen_lead, leadingCoeff_eq, ho, e]

variable [Weighted] {P Q R S T : Col N}

lemma bright_ratio (h : Apart P Q) (d : Apart R S) : Bright (ratio P Q R S) :=
  .of_shape (works (weak_ratio h.left h.right d)) (fun τ =>
    div_ne_zero (h.tx_ne τ) (d.tx_ne τ))

/-- Order of a coordinate difference. -/
def span2 (P Q : Col N) : ℕ := min (spanZ P.2) (spanZ Q.2)

lemma head_ratio (v : AbsoluteValue ℂ ℝ) (h : Apart P Q) (d : Apart R S) :
    far (ratio P Q R S) = notch N ^ span2 R S / notch N ^ span2 P Q ∧
      v (wickLead (ratio P Q R S)) = bead v P Q / bead v R S := by
  obtain ⟨a,ha,la⟩ := h.cord v
  obtain ⟨b,hb,lb⟩ := d.cord v
  have ha₀ : a ≠ 0 := v.pos_iff.mp (ha.symm ▸ h.bead_pos v)
  have hb₀ : b ≠ 0 := v.pos_iff.mp (hb.symm ▸ d.bead_pos v)
  have hw := weak_ratio h.left h.right d
  rw [← ha, ← hb, ← map_div₀]
  obtain ⟨h₁,h₂⟩ := (Reads.of_shape hw).head hw.has ((span2 P Q : ℤ) - span2 R S)
    (div_ne_zero ha₀ hb₀) ((la.div lb hb₀).congr (fun τ => by
      rw [zpow_sub₀ (q_ne _ _), zpow_natCast, zpow_natCast]; exact div_div_div_comm .. ))
  refine ⟨h₁.trans ?_, congrArg v h₂⟩
  rw [neg_sub, notch, zpow_sub₀ (Real.exp_ne_zero _), zpow_natCast, zpow_natCast]

lemma far_ratio (h : Apart P Q) (d : Apart R S) :
    far (ratio P Q R S) = notch N ^ span2 R S / notch N ^ span2 P Q :=
  (head_ratio AbsoluteValue.trivial h d).1

lemma gauss_ratio {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v)
    (h : Apart P Q) (d : Apart R S) :
    gaussV v (ratio P Q R S) = bead v P Q / bead v R S :=
  ((bright_ratio h d).gauss hv).trans (head_ratio v h d).2

lemma sub_ratio (hP : P ≠ 0) (hQ : Q ≠ 0) (hT : T ≠ 0) (d : Apart R S) :
    ratio P T R S - ratio Q T R S = ratio P Q R S := by
  unfold ratio
  rw [← (works (weak_ratio hP hT d)).shape_sub (works (weak_ratio hQ hT d)),
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, sub_sub_sub_cancel_right]

omit [Weighted] [NeZero N] in
lemma ratio_self (P R S : Col N) : ratio P P R S = 0 := by
  rw [ratio, sub_self, div_eq_mul_inv, zero_mul, shape_zero]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
