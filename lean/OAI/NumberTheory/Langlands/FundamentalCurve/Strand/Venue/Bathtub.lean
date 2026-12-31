module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Fray

/-! Rearrangement for gauge loss. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Filter _root_.Topology

def mixing (D : Venue L) (f : Gauge L.H) (M : L.H.C) (x : L.Pt) :=
  (D.total x (M ⊗ₒ f.U.quot)).toReal / f.B.rank

variable [SlopeTensor B.R] {M : L.H.C} {A : L.H.Bundle} {p : Mor A.obj M}

lemma trace_limit (D : Venue L) (x M) (h : D.total x M ≠ ∞) :
    Tendsto (D.trace x M) atTop (𝓝 (D.total x M).toReal) := by
  have k : Tendsto (fun s => ENNReal.ofReal (D.trace x M s)) atTop (𝓝 (D.total x M)) :=
    tendsto_atTop_iSup (fun _ _ e => ENNReal.ofReal_le_ofReal (D.trace_mono _ _ e))
  simpa [Function.comp_def,ENNReal.toReal_ofReal (D.trace_nonneg ..)] using
    (ENNReal.tendsto_toReal h).comp k

lemma slope_limit (D : Venue L) (e : p.Epic) (x s) : D.slope x M s ≤ A.rank :=
  ((D.eye x).slope_le_of_epic ((realizer L).exactC.map_epic e) s).trans_eq
    (Gauge.eval_slope_bundle (i := (realizer L).toTMap) (realizer L).rank_eq ..)

namespace Heights
open intervalIntegral

variable (P : D.Heights)
include P

omit [SlopeTensor B.R] in
lemma spread (x M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    D.trace x M t - D.trace x M s = ∫ u in s..t, D.slope x M u := by
  rw [P.integral _ _ ht, P.integral _ _ hs,
    sub_eq_iff_eq_add',integral_add_adjacent_intervals
      ((P.anti ..).intervalIntegrable) ((P.anti ..).intervalIntegrable)]

omit [SlopeTensor B.R] in
private lemma core (x) (f : Gauge L.H) (M) (a : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    D.trace x (M ⊗ₒ f.U.quot) s - f.B.rank * D.trace x M s -
      a * (D.trace x f.U.quot s - f.B.rank * s) =
      ∫ u in 0..s, D.slope x (M ⊗ₒ f.U.quot) u - f.B.rank * D.slope x M u -
        a * (D.slope x f.U.quot u - f.B.rank) := by
  have i X : IntervalIntegrable (D.slope x X) volume 0 s := (P.anti ..).intervalIntegrable
  rw [intervalIntegral.integral_sub ((i _).sub ((i _).const_mul _))
    (((i _).sub intervalIntegrable_const).const_mul _),
    intervalIntegral.integral_sub (i _) ((i _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (i _) intervalIntegrable_const,intervalIntegral.integral_const,
    P.integral _ _ hs,P.integral _ _ hs,P.integral _ _ hs]
  simp [mul_comm]

lemma shallow (e : p.Epic) (x) (f : Gauge L.H) {s : ℝ} (hs : 0 ≤ s) :
    D.trace x M s - A.rank * (s - D.thread f x s) ≤
      D.trace x (M ⊗ₒ f.U.quot) s / f.B.rank := by
  have h : 0 ≤ D.trace x (M ⊗ₒ f.U.quot) s - f.B.rank * D.trace x M s -
      A.rank * (D.trace x f.U.quot s - f.B.rank * s) := by
    rw [P.core _ _ _ _ hs]
    apply intervalIntegral.integral_nonneg hs
    intro u _
    rw [P.mul]
    linarith only [mul_nonneg (sub_nonneg.mpr (D.slope_limit e x u))
      (sub_nonneg.mpr (D.slope_quot f x u))]
  unfold thread
  rw [le_div_iff₀' f.pos,mul_sub,mul_left_comm _ A.rank,mul_sub, mul_div_cancel₀ _ f.pos.ne']
  linarith

private lemma deep (x) (f : Gauge L.H) (M) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    D.trace x (M ⊗ₒ f.U.quot) t ≤ f.B.rank * D.trace x M s +
      D.slope x M s * (D.trace x f.U.quot t - f.B.rank * s) := by
  have h : D.trace x (M ⊗ₒ f.U.quot) s - f.B.rank * D.trace x M s -
      D.slope x M s * (D.trace x f.U.quot s - f.B.rank * s) ≤ 0 := by
    rw [P.core _ _ _ _ hs]
    rw [← neg_nonneg,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg hs
    intro u hu
    rw [P.mul]
    linarith only [mul_nonneg (sub_nonneg.mpr (P.anti x M hu.2))
      (sub_nonneg.mpr (D.slope_quot f x u))]
  have k : D.trace x (M ⊗ₒ f.U.quot) t - D.trace x (M ⊗ₒ f.U.quot) s ≤
      D.slope x M s * (D.trace x f.U.quot t - D.trace x f.U.quot s) := by
    rw [P.spread _ _ hs (hs.trans ht),P.spread _ _ hs (hs.trans ht),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht (P.anti ..).intervalIntegrable
      ((P.anti ..).intervalIntegrable.const_mul _) ?_
    intro u hu
    rw [P.mul]
    exact mul_le_mul_of_nonneg_right (P.anti x M hu.1) (P.nonneg ..)
  linarith

end Heights

namespace Budgeted

variable (P : D.Budgeted)
include P

lemma mixing_lower (e : p.Epic) (f : Gauge L.H) :
    ∀ᵐ x ∂eta L, ∀ s, 0 ≤ s →
      D.trace x M s - A.rank * (s - D.thread f x s) ≤ D.mixing f M x := by
  filter_upwards [P.ae_finite (M ⊗ₒ f.U.quot)] with x hx
  intro s hs
  exact (P.shallow e x f hs).trans (div_le_div_of_nonneg_right
    ((ENNReal.ofReal_le_iff_le_toReal hx).mp (D.trace_le ..)) f.pos.le)

lemma mixing_upper (f : Gauge L.H) (M) :
    ∀ᵐ x ∂eta L, ∀ s, 0 ≤ s →
      D.mixing f M x ≤ D.trace x M s + D.slope x M s * (D.depth f x - s) := by
  filter_upwards [P.ae_finite (M ⊗ₒ f.U.quot),P.ae_finite f.U.quot] with x hx h
  intro s hs
  have r := le_of_tendsto_of_tendsto (D.trace_limit _ _ hx)
    (tendsto_const_nhds.add (((D.trace_limit _ _ h).sub_const _).const_mul _))
    ((eventually_ge_atTop s).mono (fun _ => P.deep x f M hs))
  unfold mixing depth
  rw [div_le_iff₀' f.pos,mul_add,mul_left_comm _ (D.slope x M s),mul_sub, mul_div_cancel₀ _ f.pos.ne']
  exact r

end Budgeted
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
