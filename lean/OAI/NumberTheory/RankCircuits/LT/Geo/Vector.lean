module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import OAI.NumberTheory.RankCircuits.LT.Geo.Pulse
public import OAI.NumberTheory.RankCircuits.LT.Geo.Modulus
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ENNReal

/-- Local Jacobian law for vector spaces. -/
class VectorJac (K : Type) [NontriviallyNormedField K] : Prop where
  pulse {E : Type} [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {x : E} {L : E →L[K] E}
    (hc : AnalyticAt K f x) (hs : HasFDerivAt f L x)
    (hn : LinearMap.det (L : E →ₗ[K] E) ≠ 0) :
    Pulse μ μ f x ‖LinearMap.det (L : E →ₗ[K] E)‖

instance : VectorJac ℝ where
  pulse {E} _ _ _ _ _ μ _ {f x L} hc hs hn := by
    rw [← hs.fderiv] at hn ⊢
    let e := ((fderiv ℝ f x).toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
    have hd : HasStrictFDerivAt f (e : E →L[ℝ] E) x := hc.hasStrictFDerivAt
    let j (y) := |(fderiv ℝ f y).det|
    have jc (y) (hy : AnalyticAt ℝ f y) : ContinuousAt j y :=
      (ContinuousLinearMap.continuous_det.continuousAt.comp hy.fderiv.continuousAt).abs
    let S := {y | AnalyticAt ℝ f y ∧ 0 < j y}
    have hx : x ∈ interior S := mem_interior_iff_mem_nhds.mpr
      (hc.eventually_analyticAt.and ((jc _ hc).eventually
        (lt_mem_nhds (show 0 < j x from abs_pos.mpr hn))))
    let d := (hd.toOpenPartialHomeomorph f).restr S
    refine ⟨d,j,⟨?_,?_,?_⟩, ⟨hd.mem_toOpenPartialHomeomorph_source,hx⟩,rfl,fun _ _ => rfl⟩
    · exact fun y hy => (show y ∈ S from interior_subset hy.2).2
    · exact fun y hy => (jc _ (show y ∈ S from interior_subset hy.2).1).continuousWithinAt
    · intro t ht sub
      exact (lintegral_abs_det_fderiv_eq_addHaar_image μ (f' := fderiv ℝ f) ht
        (fun y hy => (show y ∈ S from interior_subset (sub hy).2).1.differentiableAt.hasFDerivAt.hasFDerivWithinAt)
        (d.injOn.mono sub)).symm

open IsUltrametricDist

private theorem tide_ball {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    [IsUltrametricDist E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : OpenPartialHomeomorph E E) {x y : E} {r : ℝ}
    (h : ∀ x ∈ e.source, ∀ y ∈ e.source, dist (e x) (e y) = dist x y)
    (hs : e.source = ball x r) (ht : e.target = ball y r) :
    Tide μ μ e (fun _ => 1) := by
  let C : Set (Set E) := {s | ∃ z a, s = ball z a}
  have hb : TopologicalSpace.IsTopologicalBasis C := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ ⟨_,_,h⟩ => h ▸ isOpen_ball) ?_
    intro z s hz h
    obtain ⟨a,ha,hsub⟩ := Metric.isOpen_iff.mp h z hz
    exact ⟨_,⟨_,_,rfl⟩,mem_ball_self ha,hsub⟩
  have inter {z w v : E} {a b} (h : v ∈ ball z a ∩ ball w b) :
      ball z a ∩ ball w b = ball v (min a b) := by
    rw [ball_eq_of_mem h.1, ball_eq_of_mem h.2]
    ext; simp
  have hp : IsPiSystem C := by
    rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩ ⟨v,hv⟩
    exact ⟨_,_,inter hv⟩
  refine Tide.of_gen (fun _ _ => zero_lt_one) continuousOn_const
      (ht.symm ▸ measure_ball_lt_top)
      (BorelSpace.measurable_eq.trans hb.borel_eq_generateFrom) hp ?_
  have same (z w : E) (a) : μ (ball z a) = μ (ball w a) := by
    rw [← measure_preimage_add μ (z-w) (ball z a), preimage_add_ball]
    simp
  intro s hs'
  rw [ENNReal.ofReal_one, setLIntegral_one]
  rcases hs' with ⟨z,a,rfl⟩ | rfl
  swap
  · rw [inter_univ, e.image_source_eq_target, hs, ht]
    exact same ..
  obtain hempty | ⟨v,hv,hz⟩ := (e.source ∩ ball z a).eq_empty_or_nonempty
  · simp [hempty]
  rw [ball_eq_of_mem hz]
  have im : e '' (e.source ∩ ball v a) = e.target ∩ ball (e v) a := by
    conv_rhs =>
      rw [← e.image_source_eq_target, ← image_inter_preimage]
    congr 1
    ext w
    by_cases hw : w ∈ e.source
    · simp [hw,h w hw v hv]
    · simp [hw]
  rw [im, hs, ht]
  have ev := ht ▸ e.map_source hv
  have aa : 0 < a := pos_of_mem_ball hz
  rw [inter ⟨ev,mem_ball_self aa⟩, inter ⟨hs ▸ hv,mem_ball_self aa⟩]
  exact same ..

private theorem pulse_id_ultra {K E : Type} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E] [ProperSpace E]
    [IsUltrametricDist E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {x} (h : HasStrictFDerivAt f (.id K E) x) :
    Pulse μ μ f x 1 := by
  obtain ⟨s,hs,hf⟩ := h.approximates_deriv_on_nhds (c := 1/2) (.inr (by norm_num))
  change HasStrictFDerivAt f (ContinuousLinearEquiv.refl K E : E →L[K] E) x at h
  let e := (h.toOpenPartialHomeomorph f).restr s
  have hx : x ∈ e.source := ⟨h.mem_toOpenPartialHomeomorph_source, mem_interior_iff_mem_nhds.mpr hs⟩
  have iso (a) (ha : a ∈ e.source) (b) (hb : b ∈ e.source) :
      dist (e a) (e b) = dist a b := by
    by_cases hab : a = b
    · simp [hab]
    have hlt : dist (e a - e b) (a - b) < ‖a - b‖ := by
      rw [dist_eq_norm_sub]
      exact (hf a (interior_subset ha.2) b (interior_subset hb.2)).trans_lt
        (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hab)) (by norm_num))
    rw [dist_eq_norm_sub, dist_eq_norm_sub]
    by_contra hn
    rw [dist_eq_max_of_dist_ne_dist _ 0 _ (by rw [dist_zero_right,dist_zero_left]; exact hn),
      dist_zero_left] at hlt
    exact (not_lt_of_ge (le_max_right ..)) hlt
  obtain ⟨a,ha,sa⟩ := Metric.isOpen_iff.mp e.open_source x hx
  obtain ⟨b,hb,sb⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let r := min a b
  let d := e.restr (ball x r)
  have ds : d.source = ball x r := by
    rw [show d.source = _ from e.restr_source _, isOpen_ball.interior_eq]
    exact inter_eq_self_of_subset_right ((ball_subset_ball (min_le_left ..)).trans sa)
  refine ⟨d,_,tide_ball μ d (y := e x) (fun a ha b hb => iso a ha.1 b hb.1) ds ?_,
    ds.symm ▸ mem_ball_self (lt_min ha hb),rfl,fun _ _ => rfl⟩
  ext y
  change (y ∈ e.target ∧ e.symm y ∈ interior (ball x r)) ↔ _
  rw [isOpen_ball.interior_eq]
  constructor
  · rintro ⟨hy,hby⟩
    rwa [mem_ball, ← e.right_inv hy, iso _ (e.map_target hy) x hx]
  · intro hy
    have ty := sb (ball_subset_ball (min_le_right ..) hy)
    refine ⟨ty, ?_⟩
    rwa [mem_ball, ← iso _ (e.map_target ty) x hx, e.right_inv ty]

theorem tide_homeo {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (e : X ≃ₜ Y)
    {c : ℝ} (hc : 0 < c) (hm : ∀ s, ν (e '' s) = ENNReal.ofReal c * μ s) :
    Tide μ ν e.toOpenPartialHomeomorph (fun _ => c) :=
  ⟨fun _ _ => hc,continuousOn_const, fun {s} _ _ => (hm s).trans (setLIntegral_const ..).symm⟩

theorem pulse_homeo {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (e : X ≃ₜ Y)
    {c : ℝ} (hc : 0 < c) (hm : ∀ s, ν (e '' s) = ENNReal.ofReal c * μ s) (x : X) :
    Pulse μ ν e x c :=
  ⟨_,_, tide_homeo μ ν e hc hm,trivial,rfl,fun _ _ => rfl⟩

section

variable {K E : Type} [NontriviallyNormedField K] [ProperSpace K] [IsUltrametricDist K]
  [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem pulse_id_fd {f : E → E} {x} (h : HasStrictFDerivAt f (.id K E) x) :
    Pulse μ μ f x 1 := by
  borelize K
  let ι := Fin (Module.finrank K E)
  let e : E ≃L[K] (ι → K) := (Module.finBasis K E).equivFun.toContinuousLinearEquiv
  let ν := Measure.map e μ
  have : ν.IsAddHaarMeasure :=
    e.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map μ e.continuous e.symm.continuous
  have image (s) : ν (e '' s) = μ s := by
    have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    rw [show ν = _ from rfl, he.map_apply, preimage_image_eq _ e.injective]
  have p : Pulse μ ν e x 1 :=
    pulse_homeo μ ν e.toHomeomorph zero_lt_one (fun s => (image s).trans (by simp)) x
  have q (y) : Pulse ν μ e.symm y 1 :=
    pulse_homeo ν μ e.symm.toHomeomorph zero_lt_one (fun s => by
      change μ (e.symm '' s) = _
      rw [← image]; simp [← image_comp]) y
  have hd : HasStrictFDerivAt (fun y => e (f (e.symm y))) (.id K _) (e x) := by
    rw [← e.symm_apply_apply x] at h
    simpa using (e.hasStrictFDerivAt.comp (e x) (h.comp (e x) e.symm.hasStrictFDerivAt))
  have : IsUltrametricDist (ι → K) :=
    ⟨fun x y z => (dist_pi_le_iff (by positivity)).mpr fun i =>
      (IsUltrametricDist.dist_triangle_max _ (y i) _).trans (max_le_max (dist_le_pi_dist ..) (dist_le_pi_dist ..))⟩
  have middle := pulse_id_ultra ν hd
  simpa [Function.comp_def] using ((p.trans middle).trans (q _))

private theorem pulse_fd [JacGround K] {f : E → E} {x} {L : E →L[K] E}
    (h : HasStrictFDerivAt f L x) (hn : LinearMap.det (L : E →ₗ[K] E) ≠ 0) :
    Pulse μ μ f x ‖LinearMap.det (L : E →ₗ[K] E)‖ := by
  let e := (L.toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
  change HasStrictFDerivAt f e.toContinuousLinearMap x at h
  have hd : HasStrictFDerivAt (fun y => e.symm (f y)) (.id K _) x := by
    simpa using e.symm.hasStrictFDerivAt.comp x h
  have p (y) : Pulse μ μ e y ‖LinearMap.det (L : E →ₗ[K] E)‖ :=
    pulse_homeo μ μ e.toHomeomorph (norm_pos_iff.mpr hn) (JacGround.image_det μ hn) y
  simpa [Function.comp_def] using ((pulse_id_fd μ hd).trans (p _))

end

instance (p : ℕ) [Fact p.Prime] : VectorJac ℚ_[p] where
  pulse {_} _ _ _ _ _ μ _ {_ _ _} hc hs hn := pulse_fd μ (hs.fderiv ▸ hc.hasStrictFDerivAt) hn

end OAI.NumberTheory.RankCircuits.LT.Geo
