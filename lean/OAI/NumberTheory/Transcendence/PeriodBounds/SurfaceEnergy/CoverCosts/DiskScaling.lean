module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.ClosedConvexity

/-!
# Passing boundary inequalities to closed disks and scaling costs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

open scoped unitInterval

section

variable {X U : Type*} [MetricSpace X] [WSpace X]

/-- Given the pointwise W disk hypothesis and a uniform bound/property,
obtain the boundary loops with uniform and exact center field. -/
theorem rings {good : (U → X) → Prop}
    {o : ℂ} {r : ℝ} (hr : 0 ≤ r) {F : ℂ → U → X}
    (hw : ∀ x, WHolo (F · x) (closedBall o r))
    (hg : ∀ z ∈ closedBall o r, good (F z)) :
    ∃ a : U → C(Circle, X),
      (∀ z : Circle, good fun x => a x z) ∧ good (fun x => wCenter (a x)) ∧
      (∀ z : Circle, (fun x => a x z) = F (o + r * (z : ℂ))) ∧
      (fun x => wCenter (a x)) = F o := by
  have hφ : MapsTo (o + r * ·) (closedBall 0 1 : Set ℂ) (closedBall o r) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    simpa [dist_eq_norm, abs_of_nonneg hr] using mul_le_of_le_one_right hr hz
  have hb (z : Circle) := hφ (sphere_subset_closedBall z.property)
  let a (x : U) : C(Circle, X) :=
    ⟨fun z => F (o + r * (z : ℂ)) x, (hw x).continuousOn.comp_continuous
      (show Continuous (fun z : Circle => o + r * (z : ℂ)) by fun_prop) hb⟩
  have hc : (fun x => wCenter (a x)) = F o := by
    funext x
    simpa only [mul_zero, add_zero] using (hw x).center _ ⟨by fun_prop, by fun_prop⟩ hφ
      (a x) (fun _ => rfl)
  exact ⟨a, fun z => hg _ (hb z), hc.symm ▸ hg _ (mem_closedBall_self hr), fun _ => rfl, hc⟩

end

section

variable {X : Type*} [MetricSpace X] [WSpace X] {U : Type}

/-- It suffices to prove the inequality at the center of boundary loops. -/
theorem hasSubmean_of_rings {good : (U → X) → Prop} {J : (U → X) → ℝ≥0∞}
    (hfin : ∀ f : U → X, good f → J f ≠ ⊤)
    (h : ∀ a : U → C(Circle, X), (∀ z : Circle, good fun x => a x z) →
      good (fun x => wCenter (a x)) →
      Integrable (fun z => (J fun x => a x z).toReal) OAI.Analysis.Harmonic.circleMeasure ∧
      (J fun x => wCenter (a x)).toReal ≤ ∫ z, (J fun x => a x z).toReal ∂OAI.Analysis.Harmonic.circleMeasure) :
    HasSubmean good J := by
  intro o r hr F hw hg
  obtain ⟨a, ha, hc, he, he'⟩ := rings hr.le hw hg
  specialize h a ha hc
  simp_rw [he, he'] at h
  exact ⟨fun z hz => hfin _ (hg z hz), h.1, h.2⟩

end

theorem ConvexCurve.div {j : I → ℝ≥0∞} (h : ConvexCurve j) (c : ℝ≥0∞) :
    ConvexCurve (fun t => j t / c) := by
  intro s t r
  simp only [div_eq_mul_inv, ← mul_assoc, ← add_mul]
  exact mul_le_mul_left (h s t r) _

theorem SubmeanAt.div {o : ℂ} {r : ℝ} {j : ℂ → ℝ≥0∞} (h : SubmeanAt o r j)
    {c : ℝ≥0∞} (hc : c ≠ 0) :
    SubmeanAt o r (fun z => j z / c) where
  finite z hz := ENNReal.div_ne_top (h.finite z hz) hc
  integrable := by
    simp only [ENNReal.toReal_div]
    exact h.integrable.div_const _
  le := by
    simp only [ENNReal.toReal_div, integral_div]
    exact div_le_div_of_nonneg_right h.le ENNReal.toReal_nonneg

theorem TwoLaws.div {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {X : Type*} [MetricSpace X] [WSpace X] [Space X] {J : (S → X) → ℝ≥0∞}
    (h : TwoLaws J) {c : ℝ≥0∞} (hc : c ≠ 0) :
    TwoLaws (fun f => J f / c) where
  convex f g hf hg :=
    ⟨(h.convex f g hf hg).1, (h.convex f g hf hg).2.div c⟩
  submean hp L o r hr F hw hg :=
    (h.submean hp L o r hr F hw hg).div hc

theorem hasConvexity_iff {X : Type*} [MetricSpace X] [Space X] {U : Type}
    {good : (U → X) → Prop} {J : (U → X) → ℝ≥0∞} :
    HasConvexity good J ↔
    ∀ f g, good f → good g → ∀ t : I,
      good (fun x => chord (f x) (g x) t) ∧
      J (fun x => chord (f x) (g x) t) ≤
        ENNReal.ofReal (1 - (t : ℝ)) * J f + ENNReal.ofReal (t : ℝ) * J g := by
  refine ⟨fun h f g hf hg t => ⟨(h f g hf hg).1 t, ?_⟩, ?_⟩
  · simpa using (h f g hf hg).2 0 1 t
  · intro h f g hf hg
    refine ⟨fun t => (h f g hf hg t).1, fun s t r => ?_⟩
    simp_rw [chord_convexComb]
    exact (h _ _ (h f g hf hg s).1 (h f g hf hg t).1 r).2

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
