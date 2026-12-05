module

public import OAI.Yamabe.TorusCap.Spectrum.OperatorSign
public import OAI.Yamabe.TorusCap.TangentialTrace.Components

namespace OAI

/-!
# Reassembly from signs
-/

namespace Yamabe.TorusCap.Spectrum
public noncomputable section

open TangentialTrace (SpectralComponent)
open Index
open scoped Topology

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure OrthogonalSplitting (p : X → SpectralComponent → E →L[ℝ] E) : Prop where
  orth : ∀ t s r x, p t s (p t r x) = if s = r then p t s x else 0
  total : ∀ t x, p t .positive x + p t .negative x + p t .longitudinal x + p t .low x = x
  comm : ∀ t s r x, p t s (p r .low x) = p r .low (p t s x)

namespace OrthogonalSplitting

variable {p : X → SpectralComponent → E →L[ℝ] E} (h : OrthogonalSplitting p)
include h

lemma intertwine (t r) (A : E →L[ℝ] E)
    (hmap : ∀ s x, p r s (A (p t s x)) = A (p t s x)) (s x) :
    p r s (A x) = A (p t s x) := by
  have hs i : p r s (A (p t i x)) = A (p t s (p t i x)) := by
    by_cases hi : s = i
    · subst i; rw [hmap, h.orth, ite_eq_left rfl]
    · rw [← hmap i, h.orth, h.orth, ite_eq_right hi, ite_eq_right hi, map_zero]
  rw [← h.total t x]
  simp only [map_add, hs]

local notation:max "a" t:arg => (p t SpectralComponent.positive - p t SpectralComponent.negative)
local notation:max "c" r:arg => (1 - p r SpectralComponent.low)

lemma sq (t) : a t * a t = p t .positive + p t .negative :=
  ContinuousLinearMap.ext fun x => by simp [h.orth]

lemma pos_eq (t) : p t .positive = (1/2 : ℝ) • (a t * a t + a t) := by
  rw [h.sq]; module

lemma neg_eq (t) : p t .negative = (1/2 : ℝ) • (a t * a t - a t) := by
  rw [h.sq]; module

lemma longitudinal_eq (t) : p t .longitudinal = 1 - a t * a t - p t .low := by
  rw [h.sq]
  have e : p t .positive + p t .negative + p t .longitudinal + p t .low = 1 :=
    ContinuousLinearMap.ext (h.total t)
  rw [← e]
  abel

lemma mod {t r} (ha : a t ≈ₖ a r) (hs : p t .low ≈ₖ p r .low) (s) :
    p t s ≈ₖ p r s := by
  cases s with
  | positive =>
    rw [h.pos_eq t, h.pos_eq r]
    exact ((mod_mul ha ha).add ha).smul _
  | negative =>
    rw [h.neg_eq t, h.neg_eq r]
    exact ((mod_mul ha ha).sub ha).smul _
  | longitudinal =>
    rw [h.longitudinal_eq t, h.longitudinal_eq r]
    exact ((CompactDifference.rfl _).sub (mod_mul ha ha)).sub hs
  | low => exact hs

lemma clip (t r) : a t * c r * (a t * c r) = a t * a t * c r := by
  have idem : c r * c r = c r :=
    ContinuousLinearMap.ext fun x => by simp [h.orth]
  have commute s : c r * p t s = p t s * c r :=
    ContinuousLinearMap.ext fun x => by
      simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, map_sub]
      rw [h.comm t s r x]
  have e : c r * a t = a t * c r := by rw [mul_sub, commute, commute, sub_mul]
  rw [mul_assoc, ← mul_assoc (c r), e, mul_assoc (a t) (c r), idem, mul_assoc]

lemma analytic [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r) (ha : AnalyticAt ℝ (fun t => a t * c r) r)
    (hp : ∀ᶠ t in 𝓝 r, ∀ x, p t .low (p r .low x) = p t .low x)
    (s) : AnalyticAt ℝ (fun t => p t s * c r) r := by
  have hb : AnalyticAt ℝ (fun t => a t * a t * c r) r := by
    simp_rw [← h.clip]; exact ha.mul ha
  have hs : AnalyticAt ℝ (fun t => p t .low * c r) r := by
    apply (analyticAt_const (v := 0)).congr
    filter_upwards [hp] with t ht
    exact ContinuousLinearMap.ext fun x => by simp [ht]
  cases s with
  | positive =>
    apply ((analyticAt_const (v := (1/2 : ℝ))).smul (hb.add ha)).congr
    filter_upwards with t
    symm
    nth_rw 1 [h.pos_eq]; rw [smul_mul_assoc, add_mul]; rfl
  | negative =>
    apply ((analyticAt_const (v := (1/2 : ℝ))).smul (hb.sub ha)).congr
    filter_upwards with t
    symm
    nth_rw 1 [h.neg_eq]; rw [smul_mul_assoc, sub_mul]; rfl
  | longitudinal =>
    apply (((analyticAt_const (v := c r)).sub hb).sub hs).congr
    filter_upwards with t
    dsimp only [Pi.sub_apply]
    symm
    rw [h.longitudinal_eq, sub_mul, sub_mul, one_mul]
  | low => exact hs

end OrthogonalSplitting

open scoped RealInnerProductSpace

lemma norm_idem {p : E →L[ℝ] E} (hs : ∀ x y, ⟪p x, y⟫ = ⟪x, p y⟫)
    (h : ∀ x, p (p x) = p x) : ‖p‖ ≤ 1 := by
  apply p.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  by_cases hz : p x = 0
  · rw [hz, norm_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  rw [← pow_two, ← real_inner_self_eq_norm_sq, hs, h]
  exact real_inner_le_norm ..
end
end Yamabe.TorusCap.Spectrum

end OAI
