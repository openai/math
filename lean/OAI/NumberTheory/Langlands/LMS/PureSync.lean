module

public import OAI.NumberTheory.Langlands.LMS.SyncAPI
public import OAI.NumberTheory.Langlands.LMS.ConeWeight
public import OAI.NumberTheory.Langlands.LMS.DeterminationAPI
public import OAI.NumberTheory.Langlands.LMS.Subsystem
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.Geometry.Langlands.BTDilations
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Generating a pure system

Deterministic pairings with tests on a tensor-stable seed imply purity on the
generated subsystem. Compare with reweightings via synchronization.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

section

variable {C : Ac} [Tensor C] [Rows C] {S T : LMS C} {A B : Row C}

theorem grading_maps {f : ∀ {A}, S A → T A}
    (hs : ∀ {A} (x y : S A), f (x ⊔ y) = f x ⊔ f y)
    (hi : ∀ {A} (x y : S A), f (x ⊓ y) = f x ⊓ f y)
    (hm : ∀ {A B} (h : Row.Same A B) (x : S A) (y : S B), f (S.sum h x y) = T.sum h (f x) (f y))
    (h : A.Same B) (z : S h.sum) :
    f (S.proj h z) = T.proj h (f z) ∧ f (S.rest h z) = T.rest h (f z) := by
  have mono : Monotone (@f h.sum) := by
    intro x y h
    rw [← sup_eq_right, ← hs, sup_eq_right.mpr h]
  obtain ⟨a, b, hab⟩ := S.exists_sum_le h z
  obtain ⟨x, y, hxy⟩ := S.exists_sum_ge h z
  have hl := hm h a b ▸ mono hab
  have hu := hm h x y ▸ mono hxy
  constructor
  · have := congrArg f (S.sup_sum_cut h hab hxy)
    rw [hs, hm, hm, T.sup_sum_cut h hl hu] at this
    simpa only [T.proj_sum] using congrArg (T.proj h) this.symm
  · have := congrArg f (S.inf_sum_cut h hab hxy)
    rw [hi, hm, hm, T.inf_sum_cut h hl hu] at this
    simpa only [T.rest_sum] using congrArg (T.rest h) this.symm

end

open MeasureTheory NNReal

variable {C : Ac.{0}} [Tensor C] [Rows C] {S T : LMS C}
  {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma certain {f : Ω → ℝ}
    (h : ∀ ν : Measure Ω, ∀ [IsProbabilityMeasure ν], ∀ c : ℝ≥0, ν ≤ c • μ → Average ν 0 f) :
    ∀ᵐ ω ∂μ, f ω = 0 := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq f (fun _ => 0)
    (h μ 1 (by simp)).integrable (integrable_const _) ?_
  intro s _ _
  rw [integral_zero]
  by_cases hs : μ s = 0
  · rw [Measure.restrict_eq_zero.mpr hs, integral_zero_measure]
  let c := (μ s).toNNReal⁻¹
  have : IsProbabilityMeasure (c • μ.restrict s) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ, ENNReal.smul_def, smul_eq_mul]
    simp [c, ENNReal.coe_inv, ENNReal.toNNReal_ne_zero, hs, measure_ne_top,
      ENNReal.inv_mul_cancel]
  have hle : c • μ.restrict s ≤ c • μ := by
    intro t
    rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, ENNReal.smul_def,
      smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_le_self t) _
  have he := (h _ _ hle).integral_eq
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by
    simp [c, ENNReal.toNNReal_ne_zero, hs, measure_ne_top])

namespace Disintegration

open Geometry.Langlands

variable {A : Row C} {L : Ω → LMS C}
  {d : S.Disintegration μ L} {d' : T.Disintegration ν L}
  (w : d.WeightMap d')

private def following {c : ℝ≥0} (h : ν ≤ c • μ) {r : S.Rel T} (hr : r.AllClosed) :
    S.Subsys where
  has x := r.has x (w x)
  zero _ := by rw [w.map_zero]; exact r.zero _
  act hx e := by rw [w.map_act]; exact r.act hx _
  shift hx t := by rw [w.map_shift]; exact r.shift hx _
  sum hx hy k := by rw [w.map_sum]; exact r.sum hx hy _
  mul hx hy := by rw [w.map_mul]; exact r.mul hx hy
  sup hx hy := by rw [w.map_sup]; exact hr.sup hx hy
  inf hx hy := by rw [w.map_inf]; exact hr.inf hx hy
  proj k z hz := by
    rw [(grading_maps w.map_sup w.map_inf w.map_sum k z).1]
    exact hr.proj k hz
  rest k z hz := by
    rw [(grading_maps w.map_sup w.map_inf w.map_sum k z).2]
    exact hr.rest k hz
  closed A := by
    have hw : LipschitzWith (NNReal.sqrt c) (fun x : S A => w x) := by
      refine .of_dist_le_mul fun x y => le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, ← NNReal.coe_pow, NNReal.sq_sqrt]
      exact w.dist_sq_le h x y
    exact (hr.closed A).preimage (continuous_id.prodMk hw.continuous)

private lemma map_test (m : Test A) : w (m.eval S) = m.eval T := by
  induction m with
  | zero => exact w.map_zero _
  | shift m t ih => rw [Test.eval, Test.eval, w.map_shift, ih]
  | sum k m n im jn => rw [Test.eval, Test.eval, w.map_sum, im, jn]
  | act e m ih => rw [Test.eval, Test.eval, w.map_act, ih]

variable (d)

/-- Deterministic pairing with every test. -/
@[expose] def Calibrated (x : S A) : Prop :=
  ∀ m : Test A, ∀ᵐ ω ∂μ, pairing x (m.eval S) = pairing (d.rep x ω) (d.rep (m.eval S) ω)

variable {d} {x : S A}

lemma Calibrated.center [∀ ω, (L ω).Pure] (hx : d.Calibrated x) :
    S.Centered (shift x (-rk x)) := by
  have h := hx ((Test.zero A).shift 1)
  rw [Test.eval, Test.eval] at h
  rw [((d.rel_rep x).shift _).centered_iff]
  filter_upwards [h, (d.rel_zero A).shift 1] with ω h hz
  rw [hz, pairing_shift_right, pairing_shift_right, pairing_zero, pairing_zero] at h
  rw [rk_zero, rk_zero] at h
  rw [rk_shift, mass]
  linarith

private lemma good_image (hx : d.Calibrated x) :
    (∀ m : Test A, pairing x (m.eval S) = pairing (w x) (m.eval T)) ∧ d'.Calibrated (w x) := by
  have ht (m : Test A) :
      ∀ᵐ ω ∂ν, pairing x (m.eval S) = pairing (d'.rep (w x) ω) (d'.rep (m.eval T) ω) := by
    rw [← map_test w m]
    filter_upwards [w.rel x, w.rel (m.eval S), w.ac.ae_le (hx m)] with ω h₁ h₂ h
    rw [h₁, h₂, h]
  have he (m : Test A) := (Average.const _).eq (d'.avg_pairing ..) (ht m)
  exact ⟨he, fun m => he m ▸ ht m⟩

variable [HaveSync.{0}] [RelTheory.{0}] [S.Cone] [∀ ω, (L ω).Pure]

structure Series (d : S.Disintegration μ L) (P : ∀ {A}, S A → Prop) : Prop where
  test {A : Row C} (m : Test A) : P (m.eval S)
  mul {A B : Row C} {x : S A} {y : S B} : P x → P y → P (S.mul x y)
  calibrated {A : Row C} {x : S A} : P x → d.Calibrated x

variable {P : ∀ {A}, S A → Prop}

private lemma fixed [T.Cone] (hp : d.Series P) {c : ℝ≥0} (h : ν ≤ c • μ)
    (hx : (S.span P).has x) (m : Test A) :
    pairing x (m.eval S) = pairing (w x) (w (m.eval S)) := by
  have hs : Synchronized S T (fun y z => P y ∧ w y = z) := by
    constructor
    · exact fun m => ⟨hp.test m, map_test w m⟩
    · rintro _ _ _ _ _ _ ⟨hy, rfl⟩ ⟨hz, rfl⟩
      exact ⟨hp.mul hy hz, w.map_mul ..⟩
    · exact fun hy => (hp.calibrated hy.1).center
    · rintro _ _ _ ⟨hy, rfl⟩
      exact (good_image w (hp.calibrated hy)).2.center
    · rintro _ _ _ ⟨hy, rfl⟩ n
      exact (good_image w (hp.calibrated hy)).1 n
  obtain ⟨f, hf, hf'⟩ := HaveSync.extend hs
  obtain ⟨r, hr, hi, ha⟩ := RelTheory.extend f hf
  have sub : S.span P ≤ following w h ha :=
    span_le.mpr (fun _ _ hy => hr (hf' ⟨hy, rfl⟩))
  have rx : r.has x (w x) := sub hx
  have rm := hr (hf' ⟨hp.test m, rfl⟩)
  rw [pairing, pairing, hi rx rm, hi rx (r.zero _), hi rm (r.zero _)]

variable [HaveAggregation.{0,0}] [TitsTheory.{0}] [HaveTitsDisintegration.{0,0}]
  [∀ ω, (L ω).Cone]

lemma Series.span (hp : d.Series P) (hx : (S.span P).has x) : d.Calibrated x := by
  intro m
  refine (certain ?_).mono fun ω => sub_eq_zero.mp
  intro ν _ c h
  obtain ⟨_, _, _, w⟩ := d.exists_weight_map_cone h
  obtain ⟨w⟩ := w
  have h₁ := (Average.const (pairing x (m.eval S))).sub
    ((w.rel x).avg_pairing (w.rel (m.eval S)))
  rwa [← fixed w hp h hx m, sub_self] at h₁

theorem Series.span_pure (hp : d.Series P) : (S.span P).system.Pure where
  centered z hz := by
    let U := S.span P
    have hc := (hp.span (U.has_incl z)).center
    rw [U.incl.rk_map, hz, neg_zero, shift_zero] at hc
    exact (U.incl.toSolar.centered_iff z).mp hc

end Disintegration
end OAI.NumberTheory.Langlands.LMS
