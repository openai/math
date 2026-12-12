module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatUniformRegularity

/-!
# Exponential mass tallies
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

variable {k : Kind}

structure Tally (m : Face k) (D : ℝ → k.Plane → ℝ) : Prop where
  int (x) : ∀ t ≥ 0, IntegrableOn (D t) (closedBall x 1) m.g.area
  bound (q : k.Plane) (T : ℝ) : ∃ r ≥ 0, ∃ B ≥ 0, ∀ t ∈ Icc 0 T, ∀ x,
    (∫ y in closedBall x 1, D t y ∂m.g.area) ≤ B * halo q r x

namespace Tally
variable {m : Face k} {D E : ℝ → k.Plane → ℝ}

lemma mono (h : Tally m D)
    (i : ∀ x, ∀ t ≥ 0, IntegrableOn (E t) (closedBall x 1) m.g.area)
    (le : ∀ t x, E t x ≤ D t x) : Tally m E := by
  refine ⟨i,fun q T => ?_⟩
  obtain ⟨r,hr,B,hB,b⟩ := h.bound q T
  exact ⟨r,hr,B,hB,fun t ht x =>
    (integral_mono (i x t ht.1) (h.int x t ht.1) (le t)).trans (b t ht x)⟩

lemma mul (h : Tally m D) {c : ℝ} (hc : 0 ≤ c) : Tally m (fun t x => c * D t x) := by
  refine ⟨fun x t ht => (h.int x t ht).const_mul _,fun q T => ?_⟩
  obtain ⟨r,hr,B,hB,b⟩ := h.bound q T
  exact ⟨r,hr,c*B,mul_nonneg hc hB,fun t ht x => by
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (b t ht x) hc⟩

lemma add (h : Tally m D) (g : Tally m E) : Tally m (fun t x => D t x + E t x) := by
  refine ⟨fun x t ht => (h.int x t ht).add (g.int x t ht),fun q T => ?_⟩
  obtain ⟨r,hr,B,hB,b⟩ := h.bound q T
  obtain ⟨a,_,C,hC,c⟩ := g.bound q T
  refine ⟨max r a,le_max_of_le_left hr,B+C,add_nonneg hB hC,fun t ht x => ?_⟩
  rw [integral_add (h.int x t ht.1) (g.int x t ht.1),add_mul]
  exact add_le_add
    ((b t ht x).trans (mul_le_mul_of_nonneg_left (radialWeight_mono _ _ (le_max_left ..)) hB))
    ((c t ht x).trans (mul_le_mul_of_nonneg_left (radialWeight_mono _ _ (le_max_right ..)) hC))

variable [Keel]

lemma comp (h : Tally m D) (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) :
    Tally m (fun t => D t ∘ a) := by
  have p (x) : MeasurePreserving a (m.g.area.restrict (closedBall x 1))
      (m.g.area.restrict (closedBall (a x) 1)) := by
    rw [show closedBall x 1 = a ⁻¹' closedBall (a x) 1 by ext; simp]
    exact (m.pres a ha).restrict_preimage measurableSet_closedBall
  refine ⟨fun x t ht =>
    let i := (h.int (a x) t ht).integrable
    ((p x).integrable_comp i.aestronglyMeasurable).mpr i,fun q T => ?_⟩
  obtain ⟨r,hr,B,hB,b⟩ := h.bound (a q) T
  refine ⟨r,hr,B,hB,fun t ht x =>
    ((p x).integral_comp a.toHomeomorph.measurableEmbedding (D t)).trans_le ?_⟩
  simpa [halo,soft,gauge,a.dist_eq] using b t ht (a x)

lemma pointwise [QuotientMetricLaws] (m : Face k) {f} (hc : Continuous f)
    (le : ∀ q : k.Plane, ∃ r ≥ 0, ∃ B ≥ 0, ∀ x, f x ≤ B * halo q r x) :
    Tally m (fun _ => f) := by
  have := Keel.proper k
  have i x := hc.continuousOn.integrableOn_compact (isCompact_closedBall x 1) (μ := m.g.area)
  obtain ⟨a,b,vol⟩ := QuotientMetricLaws.volume m.fits
  let c := Real.exp (a*1+b)
  have cp : 0 ≤ c := (Real.exp_pos _).le
  refine ⟨fun x _ _ => i x,fun q _ => ?_⟩
  obtain ⟨r,hr,B,hB,w⟩ := le q
  refine ⟨r,hr,c * B * Real.exp (r*1), by positivity,fun _ _ x => ?_⟩
  let M := B * (halo q r x * Real.exp (r*1))
  apply (setIntegral_mono_on (i x)
    (continuousOn_const (c := M) |>.integrableOn_compact (isCompact_closedBall ..))
    measurableSet_closedBall
    (fun y hy => (w y).trans (mul_le_mul_of_nonneg_left (radialWeight_shift q hr x y
      (r := 1) (by rw [dist_comm]; exact hy)) hB))).trans
  rw [setIntegral_const,smul_eq_mul]
  have mn : 0 ≤ M := by have := halo_pos q r x; unfold M; positivity
  have v : m.g.area.real (closedBall x 1) ≤ c :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (vol x 1 zero_le_one)).trans_eq
      (ENNReal.toReal_ofReal cp)
  exact (mul_le_mul_of_nonneg_right v mn).trans_eq (by unfold M; ring)

variable {X : Type*} [MetricSpace X]

omit [Keel] in
lemma tri (x y z : X) : dist x z ^ 2 ≤ 2 * (dist x y ^ 2 + dist y z ^ 2) := by
  apply (pow_le_pow_left₀ dist_nonneg (dist_triangle x y z) 2).trans
  nlinarith [sq_nonneg (dist x y - dist y z)]

lemma veil [QuotientMetricLaws] (m : Face k) {a P} {f : k.Plane → X} (w : GrowthWeight a P) (hf : SupportedAction P 1 f)
    (z : X) : Tally m (fun _ x => dist (f x) z ^ 2) := by
  apply pointwise m ((hf.lip.continuous.dist continuous_const).pow 2)
  intro q
  let r := 2*a+2
  have hr : 0 ≤ r := by unfold r; linarith [w.nn]
  refine ⟨r,hr,2 * ((1 * P q * Real.exp a)^2 + dist (f q) z ^ 2),by positivity,fun x => ?_⟩
  apply (tri _ (f q) z).trans
  rw [dist_comm (f x) (f q)]
  linarith [hf.square w zero_lt_one q x, sq_nonneg (1 * P q * Real.exp a),
    le_mul_of_one_le_right (sq_nonneg (dist (f q) z)) (radialWeight_one q hr x)]

lemma sketchMono {D E} (hd : Sketch m univ D) (he : Tally m E)
    (le : ∀ t x, D t x ≤ E t x) : Tally m D :=
  letI := Keel.proper k
  he.mono (fun x => hd.int (subset_univ _) (isCompact_closedBall x 1)) le

end Tally
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
