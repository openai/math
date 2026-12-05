module

public import OAI.Yamabe.Uhlenbeck.LocalCompactnessDefs
import OAI.Yamabe.Uhlenbeck.InteriorJetEstimates
import OAI.Yamabe.Uhlenbeck.RadialPuncture
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.SectionNorm
import OAI.Yamabe.Manifolds.Bundle.SpinConnection
import OAI.Yamabe.Monopole.EquationRegular
import OAI.Yamabe.Monopole.DualityComponents
import OAI.Yamabe.Uhlenbeck.Augmented
import OAI.Yamabe.Uhlenbeck.AugmentedBound
import OAI.Yamabe.Uhlenbeck.LpIntegral
import OAI.Yamabe.Uhlenbeck.RadialCompactness
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.BundleParametricSections
import OAI.Yamabe.Manifolds.BundleTangentFrame
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Riemannian.Riemannian
import OAI.Yamabe.Manifolds.Density.MetricMeasure

namespace OAI

/-!
Local compactness and extension over a puncture follow from the estimates in radial gauge.
-/

set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

noncomputable section

namespace Yamabe.Uhlenbeck.LocalCompactness
open Monopole Manifolds Set
open Yamabe.Uhlenbeck.Estimates RadialGauge MeasureTheory Filter Topology Metric

/-!
## Passing a local energy bound to a full coordinate component

Elementary L² estimates used in the local proof.
-/

section

variable {δ : ℝ}

/-- A constant is small in L² on some neighborhood of zero. -/
lemma small_lp_constant (hδ : 0 < δ) (B : ℝ) :
    ∃ s ∈ 𝓝 (0 : E4), LpBound (volume.restrict s) 2 (fun _ ↦ B) δ := by
  let c := δ ^ 2 / (B ^ 2 + 1)
  have hc : 0 < c := by unfold c; positivity
  have h : volume {(0 : E4)} < ENNReal.ofReal c := by
    rw [measure_singleton, ENNReal.ofReal_pos]
    exact hc
  obtain ⟨s, hzs, ho, hs⟩ := Set.exists_isOpen_lt_of_lt _ _ h
  refine ⟨s, ho.mem_nhds (hzs rfl), ?_⟩
  have hfin : volume s < ⊤ := hs.trans ENNReal.ofReal_lt_top
  have := (isFiniteMeasure_restrict.mpr hfin.ne)
  refine LpBound.of_integral_norm_pow 2 hδ.le (integrable_const _) ?_
  rw [setIntegral_const, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  apply (mul_le_mul_of_nonneg_left (show B ^ 2 ≤ B ^ 2 + 1 by linarith)
    measureReal_nonneg).trans
  apply (le_div_iff₀ (by positivity : 0 < B ^ 2 + 1)).mp
  exact ENNReal.toReal_le_of_le_ofReal hc.le hs.le

variable {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]

/-- Energy bounds are on compact subsets; Estimates estimates use all of a possibly
punctured ball. -/
lemma lp_of_energy {s : Set E4} {f : E4 → V}
    (hs : IsOpen s) (hδ : 0 ≤ δ)
    (hc : ContinuousOn (fun x ↦ ‖f x‖) s)
    (he : ∀ K, IsCompact K → K ⊆ s → (∫ x in K, ‖f x‖ ^ 2) ≤ δ ^ 2) :
    LpBound (volume.restrict s) 2 f δ := by
  refine LpBound.of_compact hs (by norm_num) fun K hK hKs ↦ ?_
  exact LpBound.of_integral_norm_pow 2 hδ
    (((hc.pow 2).mono hKs).integrableOn_compact hK)
    (he K hK hKs)

/-- Pass from bounds on the two parts to a coordinate component. -/
lemma lp_component {s : Set E4} {f : E4 → V} {g : E4 → W} {B C : ℝ}
    (hs : MeasurableSet s)
    (hf : LpBound (volume.restrict s) 2 f δ)
    (hB : LpBound (volume.restrict s) 2 (fun _ ↦ B) δ)
    (hC : 0 ≤ C)
    (hg : ∀ x ∈ s, ‖g x‖ ≤ C * (B + ‖f x‖)) :
    LpBound (volume.restrict s) 2 g (C * (δ + δ)) :=
  ((hB.add hf.norm).const_mul_of_nonneg hC).mono_on' hs hg

end

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]
variable {ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)}

/-!
## Viewing the local problem in a gauge group bundle

As the problem is normalized to trivial rotation, the combined
bundle strictly lifts to a gauge bundle. The covariant jet
estimates are for gauge derivatives on this bundle.
-/

section

/-- LiftedFields off the gauge group bundle (in the trivial-rotation case). -/
def base (B : Bundle E4 SpinGaugeGroup) : Bundle E4 GaugeGroup :=
  B.push SpinGaugeGroup.vert

/-- A frame in this bundle gives a vertical combined spin and gauge group gauge. -/
def backGauge (g : E4 → GaugeGroup) (x : E4) : SpinGaugeGroup := SpinGaugeGroup.gauge ((g x)⁻¹)

/-- Viewpoint needed to invoke DiracClosure and RadialGauge. -/
structure LiftedFields (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) (B : Bundle E4 SpinGaugeGroup)
    (z : Configuration E4) (y : E4 → W)
    (s : Set E4) : Prop where
  push : (base B).push SpinGaugeGroup.gauge = B
  regularConnection : RegularConnection (base B) z.A s
  sec : SmoothSection (base B) (SpinGaugeGroup.pos.comp SpinGaugeGroup.gauge) z.v s
  extra : SmoothSection (base B) (ρ.comp SpinGaugeGroup.gauge) y s

variable {B : Bundle E4 SpinGaugeGroup} {z : Configuration E4} {y : E4 → W} {s : Set E4}

omit [FiniteDimensional ℝ W] in
theorem adj_eq (h : LiftedFields ρ B z y s) : B.adjointGaugeBundle =
    (base B).push AdjointGaugeGroup.proj := by
  rw [← Bundle.adjointGaugeBundle_push_gauge, h.push]

theorem SmallEnergySolution.split {ε C : ℝ} {q : AugmentedEquation E4 W}
    (h : SmallEnergySolution ρ ε C q B z y s) (hs : IsOpen s) :
    LiftedFields ρ B z y s := by
  have hpb : (base B).RegularOn ⊤ s :=
    fun x hx ↦ (h.solves.b x hx).push_vert h.rot
  have he : (base B).push SpinGaugeGroup.gauge = B := Bundle.push_gauge_vert h.rot
  refine ⟨he, ⟨hs, hpb, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [← Bundle.smoothConnectionWithin_gauAdjProj hx (uniqueDiffOnLeaves_of_isOpen hs) ((hpb x hx).of_le le_top)]
    rw [← Bundle.adjointGaugeBundle_push_gauge, he]
    exact h.solves.conf.A x hx
  · change ((base B).push SpinGaugeGroup.gauge).positiveSpinors.SmoothSectionOn _ _ _
    rw [he]
    exact h.solves.conf.v
  · change (((base B).push SpinGaugeGroup.gauge).push ρ).SmoothSectionOn _ _ _
    rw [he]
    exact h.solves.aux

omit [FiniteDimensional ℝ W] in
theorem LiftedFields.curvature (h : LiftedFields ρ B z y s) {x : E4} (hx : x ∈ s) :
    (base B).curvature z.A x = B.adjointGaugeBundle.curvature z.A x := by
  have hn := h.regularConnection.op.mem_nhds hx
  rw [adj_eq h]
  exact (Bundle.curvatureWithin_gauAdjProj (mem_univ x) uniqueDiffOnLeaves_univ
    (((h.regularConnection.pb x hx).of_le le_top).regularAt hn)
    ((Bundle.smoothConnectionWithin_of_mem_nhds hn).mp ((h.regularConnection.conn x hx).of_le le_top))).symm

omit [FiniteDimensional ℝ W] in
theorem LiftedFields.inGauge (h : LiftedFields ρ B z y s)
    {g : E4 → GaugeGroup} (hg : (base B).SmoothFrameOn ⊤ g s)
    {a' : Connection E4 GaugeGroup} {v' : E4 → Spinor} {y' : E4 → W}
    (ha : EqOn ((base B).potential g z.A) a' s)
    (hv : EqOn (fun x ↦ SpinGaugeGroup.pos (backGauge g x) (z.v x)) v' s)
    (hy : EqOn (fun x ↦ ρ (backGauge g x) (y x)) y' s) :
    InGauge ρ B z y (backGauge g) (Configuration.pair a' v') y' s := by
  have hg' := hg.smoothBundleMapOn.inv
  refine ⟨?_, fun x ↦ SpinGaugeGroup.rot_gauge _, ?_, hy⟩
  · have := hg'.push SpinGaugeGroup.gauge
    rw [h.push, Bundle.push_one] at this
    exact this
  · intro x hx
    apply Prod.ext _ (hv hx)
    have hu := ((hg' x hx).of_le (show 1 ≤ ⊤ from le_top)).smoothBundleMapAt (h.regularConnection.op.mem_nhds hx)
    have := Bundle.gaugeWithin_gauAdjProj (mem_univ x) uniqueDiffOnLeaves_univ hu z.A
    rw [← adj_eq h, Bundle.push_one, ← Bundle.adjointGaugeBundle_one] at this
    have eq : AdjointGaugeGroup.proj ∘ (fun x ↦ (g x)⁻¹) = SpinGaugeGroup.adj ∘ backGauge g :=
      funext fun x ↦ (SpinGaugeGroup.adj_gauge _).symm
    rw [eq] at this
    exact this.trans (ha hx)

end

/-! ## Data controlled near the base point -/

/-- Volume comparison to Euclidean measure incurs at most a factor of two. -/
def VolumeBounds (T : E4 →L[ℝ] E4) : Prop :=
  1 / 2 ≤ Gram.relativeDensity ((Gram.std E4).pull T) (Gram.std E4)

/-- The controls on the coefficients of the system we use when passing
to a smaller ball. "Frame" below is the inverse solder applied to the
standard basis. -/
structure FrameBounds (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) (q : AugmentedEquation E4 W)
    (d C K : ℝ) (x : E4) : Prop where
  norm : ‖q.solderForm x‖ ≤ 2
  frame : ∀ j, ‖q.solderForm.frame x j - E4.basis j‖ ≤ d
  vol : VolumeBounds (q.solderForm x)
  plus : ∀ B z y, q.res B ρ z y x = 0 → ‖z.v x‖ ≤ C → ‖y x‖ ≤ C →
    ‖q.Fplus B z.A x‖ ≤ K

lemma standard_rw {X : Type} [TopologicalSpace X] [Space X] [Model X E4]
    (ht : tangentBundle X = 1) {s : Set X} {x : X} :
    Riemannian.SmoothMetricWithin ⊤ (fun _ ↦ Gram.std E4) s x := by
  change (tangentBundle X).SmoothFiberMetricWithin _ _ _ _
  rw [ht]
  exact Bundle.smoothFiberMetricWithin_const (.std E4)

lemma near {X : Type} [TopologicalSpace X] [Space X] [Model X E4]
    (ht : tangentBundle X = 1) {s : Set X} {x : X} (hs : s ∈ 𝓝 x)
    {θ : Solder X E4} (h : θ.RegularWithin 1 ⊤ s x) (h0 : θ x = .id ℝ E4)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ y in 𝓝 x, ‖θ y‖ ≤ 2 ∧
      (∀ j, ‖θ.frame y j - E4.basis j‖ ≤ d) ∧ VolumeBounds (θ y) := by
  rw [eventually_and, eventually_and]
  refine ⟨?_, ?_, ?_⟩
  · have hc := h.smoothSectionWithin
    rw [ht, Bundle.hom_one_one, Bundle.smoothSectionWithin_one] at hc
    have := hc.continuousWithinAt.continuousAt hs
    exact this.norm.eventually (ge_mem_nhds (by simp [h0]))
  · rw [eventually_all]
    intro j
    have hc := h.smoothSectionWithin_inverse
    rw [ht, Bundle.hom_one_one, Bundle.smoothSectionWithin_one] at hc
    have := hc.continuousWithinAt.continuousAt hs
    have hcj : ContinuousAt (fun y ↦ θ.frame y j) x :=
      this.clm_apply continuousAt_const
    have z : ‖θ.frame x j - E4.basis j‖ < d := by
      simpa [Solder.frame, h0] using hd
    exact (hcj.sub continuousAt_const).norm.eventually (ge_mem_nhds z)
  · have hc := (h.metric_one.smoothWithin_relativeDensity (standard_rw ht)).continuousWithinAt.continuousAt hs
    have e : θ.metric x = Gram.std E4 := by
      change (Gram.std E4).pull (θ x) = _
      rw [h0]
      rfl
    have z : 1 / 2 < θ.metric.relativeDensity (fun _ ↦ Gram.std E4) x := by
      rw [Riemannian.relativeDensity, e, IsGram.rel_self (.std E4)]
      norm_num
    exact hc.eventually (le_mem_nhds z)

lemma eventually_frameBounds
    {L : Type} [TopologicalSpace L] {p : Param L}
    {s : Set (Param L × E4)} {q : AugmentedEquation (Param L × E4) W}
    (hs : s ∈ 𝓝 (p,0)) (hq : q.RegularBackgroundOn 1 ρ s) (hθ : q.solderForm (p,0) = .id ℝ E4)
    {d : ℝ} (hd : 0 < d) (C : ℝ) :
    ∃ K : ℝ, ∀ᶠ x in 𝓝 ((p,0) : Param L × E4), FrameBounds ρ (q.slice x.1) d C K x.2 := by
  have hm := mem_of_mem_nhds hs
  obtain ⟨K, hK⟩ := hq.exists_Fplus_bound isCompact_singleton (singleton_subset_iff.mpr hm) C
  specialize hK _ (mem_singleton _)
  rw [nhdsWithin_eq_nhds.mpr hs] at hK
  refine ⟨K, ?_⟩
  have ht : tangentBundle (Param L × E4) = 1 := by
    rw [tangentBundle_param, tangentBundle_self]; rfl
  have hn := near ht hs (Solder.smoothSolderWithin_one.mp (hq.equation.solder _ hm)) hθ hd
  filter_upwards [hn, hK] with x hx hk
  exact ⟨hx.1, hx.2.1, hx.2.2, hk⟩

lemma cov_rel {s : Set E4} {g : Riemannian E4} (hs : IsOpen s) (hg : g.SmoothMetricOn ⊤ s) :
    ChangeOfVariables volume g.volumeMeasure id s (g.relativeDensity fun _ ↦ Gram.std E4) := by
  refine (Riemannian.volumeMeasure_std E4) ▸ ?_
  exact Riemannian.cov_relativeDensity hs.measurableSet (fun _ _ ↦ standard_rw (tangentBundle_self _)) hg

omit [FiniteDimensional ℝ W] in
lemma energy_transfer {s : Set E4} {q : AugmentedEquation E4 W}
    (hs : IsOpen s) (hq : q.RegularBackgroundOn 1 ρ s)
    (hv : ∀ x ∈ s, VolumeBounds (q.solderForm x))
    {f : E4 → ℝ} (hf : ContinuousOn f s)
    {k : Set E4} (hk : IsCompact k) (hks : k ⊆ s) :
    (∫ x in k, f x ^ 2) ≤ 2 * ∫ x in k, f x ^ 2 ∂q.metric.volumeMeasure := by
  have hg : q.metric.SmoothMetricOn ⊤ s := fun x hx ↦ (hq.equation.solder x hx).metric
  let w := q.metric.relativeDensity fun _ ↦ Gram.std E4
  have cw : ContinuousOn w s :=
    (hg.smoothOn_relativeDensity (fun _ _ ↦ standard_rw (tangentBundle_self _))).continuousOn
  have he : (∫ x in k, f x ^ 2 ∂q.metric.volumeMeasure) = (∫ x in k, w x * f x ^ 2) := by
    have he := ((cov_rel hs hg).mono hks hk.measurableSet).integral_image (fun x ↦ f x ^ 2)
    rw [image_id] at he
    exact he
  rw [he, ← integral_const_mul]
  refine setIntegral_mono_on (((hf.pow 2).mono hks).integrableOn_compact hk)
    (((continuousOn_const.mul (cw.mul (hf.pow 2))).mono hks).integrableOn_compact hk)
    hk.measurableSet ?_
  intro x hx
  have hw : 1 / 2 ≤ w x := hv x (hks hx)
  simpa only [← mul_assoc] using
    (le_mul_of_one_le_left (sq_nonneg (f x)) (show 1 ≤ 2 * w x by linarith))

lemma continuousOn_minus {s : Set E4} {q : AugmentedEquation E4 W}
    (hs : IsOpen s) (hq : q.RegularBackgroundOn 1 ρ s)
    {B : Bundle E4 SpinGaugeGroup} {z : Configuration E4} {y : E4 → W} {ε C : ℝ}
    (h : SmallEnergySolution ρ ε C q B z y s) :
    ContinuousOn (fun x ↦ ‖q.Fminus B z.A x‖) s := by
  intro x hx
  have hn := hs.mem_nhds hx
  have ha : B.antiSelfDualForms.SmoothSectionAt ⊤ (q.Fminus B z.A) x := by
    refine Equation.vw_FminusWithin (mem_univ x) uniqueDiffOnLeaves_univ (h.solves.b.regularAt hn) ?_ ?_
    · rw [h.rot]
      exact (hq.equation.solder x hx).regularAt hn
    · exact (Bundle.smoothConnectionWithin_of_mem_nhds hn).mp (h.solves.conf.A x hx)
  exact (ha.continuous_norm B.isometric_antiSelfDualForms).continuousWithinAt

/-- Pointwise algebraic control of full components by chiral components. -/
def ComponentBound (D : ℝ) : Prop :=
  ∀ (θ : Solder E4 E4) (ω : Form E4 GaugeAlgebra 2) (x : E4), (θ x).IsInvertible → ‖θ x‖ ≤ 2 →
    ∀ i j, ‖ω x ![E4.basis i, E4.basis j]‖ ≤ D * (‖θ.sd ω x‖ + ‖θ.asd ω x‖)

lemma exists_cost : ∃ D, 0 < D ∧ ComponentBound D := by
  obtain ⟨C, hp, hC⟩ := DualityComponents.exists_norm_le_via (E := E4) (V := GaugeAlgebra)
  refine ⟨2 ^ 2 * C, by positivity, ?_⟩
  intro θ ω x hi hnorm i j
  have he : ‖ω x ![E4.basis i, E4.basis j]‖ ≤ ‖ω x‖ := by
    refine ((ω x).le_opNorm _).trans ?_
    simp [Fin.prod_univ_two]
  refine he.trans ((hC (θ x) hi (ω x)).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hp.le)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

lemma component_pointwise {q : AugmentedEquation E4 W}
    {B : Bundle E4 SpinGaugeGroup} {z : Configuration E4} {y : E4 → W} {s : Set E4}
    {ε C D d K : ℝ} {x : E4}
    (hD : ComponentBound D) (hD0 : 0 < D)
    (hs : IsOpen s) (hq : q.RegularBackgroundOn 1 ρ s)
    (hc : SmallEnergySolution ρ ε C q B z y s)
    (hx : x ∈ s) (hr : FrameBounds ρ q d C K x)
    (i j : Fin 4) :
    ‖curvatureComponents (base B) z.A i j x‖ ≤ D * (K + ‖q.Fminus B z.A x‖) := by
  have hinv := (hq.equation.solder x hx).isInvertible
  have plus := hr.plus B z y (hc.solves.zero x hx) (hc.bv x hx) (hc.bw x hx)
  unfold curvatureComponents
  rw [(hc.split hs).curvature hx]
  exact (hD _ _ _ hinv hr.norm i j).trans
    (mul_le_mul_of_nonneg_left (add_le_add plus le_rfl) hD0.le)

/-!
## Reduction from the geometric energy hypothesis to covariant jet bounds

Common to both compactness and removability.
-/

section

variable {I : Type}

/-- Output for local compactness and removability, to be fed to
the radial gauge theorems. -/
structure UniformJetBounds (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) (l : Filter I)
    (B : I → Bundle E4 SpinGaugeGroup) (z : I → Configuration E4) (y : I → E4 → W) (s : Set E4) :
    Prop where
  split : ∀ᶠ i in l, LiftedFields ρ (B i) (z i) (y i) s
  curvature : CurvatureBounds l (base ∘ B) (fun i ↦ (z i).A) s
  v : BoundedCovariantJets l (base ∘ B) (fun i ↦ (z i).A)
    (SpinGaugeGroup.pos.comp SpinGaugeGroup.gauge) (fun i ↦ (z i).v) s
  extra : BoundedCovariantJets l (base ∘ B) (fun i ↦ (z i).A) (ρ.comp SpinGaugeGroup.gauge) y s

/-- A uniform energy threshold ε selected small enough in terms of d. -/
structure ThresholdBounds (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) (D d δ ε : ℝ) : Prop where
  cost : ComponentBound D
  Dpos : 0 < D
  works : Estimates.DiracClosure.InteriorJetEstimate ρ d
  dpos : 0 < d
  δpos : 0 < δ
  cheap : D * (δ + δ) ≤ d
  energy : 2 * ε ≤ δ ^ 2

variable {D d δ ε C K : ℝ}

theorem exists_small (hd : 0 < d) (hw : Estimates.DiracClosure.InteriorJetEstimate ρ d) :
    ∃ D δ ε, 0 < ε ∧ ThresholdBounds ρ D d δ ε := by
  obtain ⟨D, hD, hc⟩ := exists_cost
  let δ := d / (2 * D)
  have hp : 0 < δ := div_pos hd (by positivity)
  have h : δ * (2 * D) = d := div_mul_cancel₀ _ (by positivity)
  exact ⟨D, δ, δ ^ 2 / 2, by positivity, hc, hD, hw, hd, hp, by linarith, by linarith⟩

theorem SmallEnergySolution.mono {s t : Set E4} {q : AugmentedEquation E4 W}
    {B : Bundle E4 SpinGaugeGroup} {z : Configuration E4} {y : E4 → W}
    (h : SmallEnergySolution ρ ε C q B z y s) (ht : IsOpen t) (hts : t ⊆ s) :
    SmallEnergySolution ρ ε C q B z y t where
  rot := h.rot
  solves := h.solves.mono ht hts
  bv x hx := h.bv x (hts hx)
  bw x hx := h.bw x (hts hx)
  energy k hk hkt := h.energy k hk (hkt.trans hts)

theorem ThresholdBounds.component
    (small : ThresholdBounds ρ D d δ ε)
    {s : Set E4} {q : AugmentedEquation E4 W}
    {B : Bundle E4 SpinGaugeGroup} {z : Configuration E4} {y : E4 → W}
    (hs : IsOpen s) (hq : q.RegularBackgroundOn 1 ρ s)
    (hr : ∀ x ∈ s, FrameBounds ρ q d C K x)
    (hk : LpBound (volume.restrict s) 2 (fun _ ↦ K) δ)
    (hc : SmallEnergySolution ρ ε C q B z y s)
    (i j : Fin 4) :
    LpBound (volume.restrict s) 2 (curvatureComponents (base B) z.A i j) d := by
  have cont := continuousOn_minus hs hq hc
  have lp : LpBound (volume.restrict s) 2 (q.Fminus B z.A) δ := by
    refine lp_of_energy hs small.δpos.le cont (fun k ck sk ↦
      (energy_transfer hs hq (fun x hx ↦ (hr x hx).vol) cont ck sk).trans ?_)
    exact (mul_le_mul_of_nonneg_left (hc.energy k ck sk) (by norm_num)).trans small.energy
  refine (lp_component hs.measurableSet lp hk small.Dpos.le ?_).trans small.cheap
  intro x hx
  exact component_pointwise small.cost small.Dpos hs hq hc hx (hr x hx) i j

lemma region_sub {p : Bool} {r : ℝ} : region p r ⊆ ball 0 r :=
  fun _ h ↦ by simpa [mem_ball] using h.1

theorem gain
    (small : ThresholdBounds ρ D d δ ε)
    {l : Filter I}
    (orth : ∀ k v, ‖ρ k v‖ = ‖v‖)
    {q : AugmentedEquation (FilterLimit l × E4) W} {s : Set (FilterLimit l × E4)}
    (hs : s ∈ 𝓝 (.limitPoint, 0))
    (hq : q.RegularBackgroundOn 1 ρ s)
    (hθ : q.solderForm (.limitPoint, 0) = .id ℝ E4)
    {r : ℝ} (hr : 0 < r) {p : Bool}
    {B : I → Bundle E4 SpinGaugeGroup} {z : I → Configuration E4} {y : I → E4 → W}
    (inp : ∀ᶠ i in l,
      SmallEnergySolution ρ ε C (q.slice (FilterLimit.at i)) (B i) (z i) (y i) (region p r)) :
    ∃ r', 0 < r' ∧ r' ≤ r ∧ UniformJetBounds ρ l B z y (region p r') := by
  /- Shrink the ball for control of coefficients and L² on the RHS
     of the F⁺ equation. -/
  obtain ⟨K, hready⟩ := eventually_frameBounds hs hq hθ small.dpos C
  obtain ⟨V, hV, hlp⟩ := small_lp_constant small.δpos K
  obtain ⟨T, hT, U, hU, hsub⟩ := mem_nhds_prod_iff.mp (inter_mem hs hready)
  have hTo := (FilterLimit.isClopen_mem_nhds_limitPoint hT).isOpen
  obtain ⟨b, hb, hbr, hbu, hbv⟩ :
      ∃ b : ℝ, 0 < b ∧ b ≤ r ∧ ball 0 b ⊆ U ∧ ball 0 b ⊆ V := by
    obtain ⟨a, ha, has⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hV)
    have := (ball_subset_ball (min_le_left a r)).trans has
    exact ⟨_, lt_min ha hr, min_le_right .., this.trans inter_subset_left,
      this.trans inter_subset_right⟩
  have ho := hTo.prod (isOpen_ball (x := (0 : E4)) (ε := b))
  have hq' : q.RegularBackgroundOn 1 ρ (T ×ˢ ball 0 b) :=
    hq.mono ho (fun _ hx ↦ (hsub ⟨hx.1, hbu hx.2⟩).1)
  have hlate : ∀ᶠ i in l, FilterLimit.at i ∈ T := FilterLimit.tendsto_at hT

  have ho' := isOpen_region p b
  have ready : ∀ᶠ i in l, ∀ x ∈ region p b, FrameBounds ρ (q.slice (FilterLimit.at i)) d C K x :=
    hlate.mono fun i hi x hx ↦ (@hsub (.at i, x) ⟨hi, hbu (region_sub hx)⟩).2
  have cells : ∀ᶠ i in l,
      SmallEnergySolution ρ ε C (q.slice (FilterLimit.at i)) (B i) (z i) (y i) (region p b) :=
    inp.mono fun _ h ↦ h.mono ho' (region_mono hbr)

  /- Apply the DiracClosure theorem. -/
  have a : 0 < b / 2 := half_pos hb
  have ab := half_lt_self hb
  obtain ⟨curv, matter, extra⟩ :=
    small.works (punc := p) (P := base ∘ B) (z := z) (y := y) (C := C)
      orth hTo (mem_of_mem_nhds hT) hq'
      (ready.mono fun _ h x hx ↦ (h x hx).frame)
      (cells.mono fun _ h ↦ (h.split ho').regularConnection.pb)
      (cells.mono fun _ h ↦ by simp only [Function.comp_apply, (h.split ho').push]; exact h.solves)
      (cells.mono fun _ h x hx ↦ ⟨h.bv x hx, h.bw x hx⟩)
      (by
        filter_upwards [hlate, ready, cells] with i hi hi' cell
        have hg : (q.slice (FilterLimit.at i)).RegularBackgroundOn 1 ρ (region p b) :=
          (hq'.slice ho Bundle.regularOn_one _).mono ho' fun _ hx ↦ ⟨hi, region_sub hx⟩
        exact small.component ho' hg hi' (hlp.subset (region_sub.trans hbv)) cell) a ab
  refine ⟨_, a, ab.le.trans hbr, ?_, curv, matter, extra⟩
  have ho'' := isOpen_region p (b/2)
  exact cells.mono fun _ h ↦ (h.mono ho'' (region_mono ab.le)).split ho''

end

/-! ## Applying the radial gauge theorems -/

theorem region_false (r : ℝ) : region false r = ball 0 r := by
  ext x
  simp [region, mem_ball]

theorem region_true (r : ℝ) : region true r = ball 0 r \ {0} := by
  ext x
  simp [region, mem_ball]

omit [FiniteDimensional ℝ W] in
/-- View a single equation as a constant family. -/
theorem exists_const
    (L : Type) [TopologicalSpace L] {q : AugmentedEquation E4 W} {s : Set E4}
    (hs : IsOpen s) (hq : q.RegularBackgroundOn 1 ρ s) :
    ∃ q' : AugmentedEquation (Param L × E4) W, (∀ p, q'.slice p = q) ∧
      q'.RegularBackgroundOn 1 ρ (Prod.snd ⁻¹' s) := by
  have hd (x : Param L × E4) : Manifolds.diff Prod.snd x = .id ℝ E4 := by
    rw [diff_param]
    exact diff_id x.2
  refine ⟨q.pull Prod.snd, fun p ↦ AugmentedEquation.ext (Equation.ext ?_ ?_ rfl) rfl, ?_⟩
  · funext x
    change q.solderForm x ∘L Manifolds.diff Prod.snd (p,x) = q.solderForm x
    rw [hd]; rfl
  · funext x
    change q.rotationConnection x ∘L Manifolds.diff Prod.snd (p,x) = q.rotationConnection x
    rw [hd]; rfl
  · exact hq.pull (hs.preimage continuous_snd) hs Bundle.regularOn_one smoothOn_snd
      (fun _ ↦ id) (fun x _ ↦ by rw [hd]; exact ⟨.refl ℝ E4, rfl⟩)

theorem gain_puncture
    {D d δ ε : ℝ}
    (small : ThresholdBounds ρ D d δ ε)
    (orth : ∀ k v, ‖ρ k v‖ = ‖v‖)
    {q : AugmentedEquation E4 W} {s : Set E4}
    (hs : s ∈ 𝓝 0)
    (hq : q.RegularBackgroundOn 1 ρ s)
    (hθ : q.solderForm 0 = .id ℝ E4)
    {r C : ℝ} (hr : 0 < r)
    {B : Bundle E4 SpinGaugeGroup} {z : Configuration E4} {y : E4 → W}
    (inp : SmallEnergySolution ρ ε C q B z y (region true r)) :
    ∃ r', 0 < r' ∧ r' ≤ r ∧
      UniformJetBounds ρ (pure ()) (fun _ ↦ B) (fun _ ↦ z) (fun _ ↦ y) (region true r') := by
  obtain ⟨q', he, hq'⟩ :=
    exists_const (FilterLimit.Base (pure ())) isOpen_interior
      (hq.mono isOpen_interior interior_subset)
  have hθ' : q'.solderForm (FilterLimit.limitPoint, 0) = .id ℝ E4 := by
    change (q'.slice FilterLimit.limitPoint).solderForm 0 = _
    rw [he, hθ]
  refine gain (C := C) small orth ?_ hq' hθ' hr ?_
  · exact continuous_snd.continuousAt (interior_mem_nhds.mpr hs)
  · exact Eventually.of_forall fun i ↦ by rw [he]; exact inp

theorem pair_xa
    {a : Connection E4 GaugeGroup} {v : E4 → Spinor}
    (ha : SmoothAt ⊤ a 0) (hv : SmoothAt ⊤ v 0) :
    (1 : Bundle E4 SpinGaugeGroup).SmoothConfigAt ⊤ (Configuration.pair a v) 0 := by
  exact (Bundle.smoothConfigWithin_one_iff (tangentBundle_self _)).mpr (ha.prodMk hv)

theorem pair_xa_cloud
    {L : Type} [TopologicalSpace L] {p : Param L}
    {a : Connection (Param L × E4) GaugeGroup} {v : Param L × E4 → Spinor}
    (ha : SmoothAt ⊤ a (p,0)) (hv : SmoothAt ⊤ v (p,0)) :
    (1 : Bundle (Param L × E4) SpinGaugeGroup).SmoothConfigAt ⊤ (Configuration.pair a v) (p,0) := by
  have ht : tangentBundle (Param L × E4) = 1 := by rw [tangentBundle_param, tangentBundle_self]; rfl
  exact (Bundle.smoothConfigWithin_one_iff ht).mpr (ha.prodMk hv)

theorem finish_puncture
    {r : ℝ} (hr : 0 < r)
    {B : Bundle E4 SpinGaugeGroup} {z : Configuration E4} {y : E4 → W}
    (h : UniformJetBounds ρ (pure ()) (fun _ ↦ B) (fun _ ↦ z) (fun _ ↦ y)
      (ball 0 r \ {0})) :
    ∃ (z' : Configuration E4) (y' : E4 → W) (k : E4 → SpinGaugeGroup),
      (1 : Bundle E4 SpinGaugeGroup).SmoothConfigAt ⊤ z' 0 ∧ SmoothAt ⊤ y' 0 ∧
      InGauge ρ B z y k z' y' (ball 0 r \ {0}) := by
  have sp : LiftedFields ρ B z y (ball 0 r \ {0}) := h.split
  obtain ⟨g, a', hg, ha', hag, more⟩ := RadialGauge.removable hr sp.regularConnection h.curvature
  obtain ⟨v', hv', hvg⟩ := more _ sp.sec h.v
  obtain ⟨y', hy', hyg⟩ := more _ sp.extra h.extra
  have hmem := ball_mem_nhds (0 : E4) hr
  exact ⟨_, _, _, pair_xa (ha'.smoothAt hmem) (hv'.smoothAt hmem), hy'.smoothAt hmem,
    sp.inGauge hg hag hvg hyg⟩

theorem finish_cloud
    {I : Type} {U : Ultrafilter I} {r : ℝ} (hr : 0 < r)
    {B : I → Bundle E4 SpinGaugeGroup} {z : I → Configuration E4} {y : I → E4 → W}
    (h : UniformJetBounds ρ U B z y (ball 0 r)) :
    ∃ (z' : Configuration (FilterLimit U.toFilter × E4)) (y' : FilterLimit U.toFilter × E4 → W)
      (k : I → E4 → SpinGaugeGroup),
      (1 : Bundle _ SpinGaugeGroup).SmoothConfigAt ⊤ z' (.limitPoint, 0) ∧ SmoothAt ⊤ y' (.limitPoint, 0) ∧
      ∀ᶠ i in (U : Filter I),
        InGauge ρ (B i) (z i) (y i) (k i)
          (z' ∘ (.at i, ·)) (y' ∘ (.at i, ·)) (ball 0 r) := by
  have hmem := mem_ball_self (x := (0 : E4)) hr
  obtain ⟨g, hg, ⟨a, ha⟩, more⟩ := RadialGauge.exists_limits U isOpen_ball isBounded_ball hmem
    ((convex_ball ..).starConvex hmem)
    (h.split.mono fun _ h ↦ h.regularConnection) h.curvature
  obtain ⟨v, hv⟩ := more _ _ (h.split.mono fun _ h ↦ h.sec) h.v
  obtain ⟨ym, hym⟩ := more _ _ (h.split.mono fun _ h ↦ h.extra) h.extra
  refine ⟨_, _, fun i ↦ backGauge (g i),
    pair_xa_cloud (ha _ hmem) (hv _ hmem), hym _ hmem, ?_⟩
  filter_upwards [h.split, hg] with i sp hgi
  exact sp.inGauge hgi (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Both local compactness conclusions hold with a uniform positive
threshold (for a fixed representation). -/
public theorem estimates (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) :
    Estimates ρ (eps ρ) := by
  apply Classical.epsilon_spec
  obtain ⟨D, δ, ε, hε, hsmall⟩ :=
    exists_small (Estimates.DiracClosure.threshold_pos ρ) (Estimates.DiracClosure.close_jet ρ)
  refine ⟨ε, hε, ?_, ?_⟩
  · intro I U orth q s hs hq hθ r C hr B z y inp
    rw [← region_false] at inp
    obtain ⟨r', hp, hle, h⟩ := gain hsmall orth hs hq hθ hr inp
    rw [region_false] at h
    obtain ⟨z', y', k, hh⟩ := finish_cloud hp h
    exact ⟨_, z', y', k, hp, hle, hh⟩
  · intro orth q s hs hq hθ r C hr B z y inp
    rw [← region_true] at inp
    obtain ⟨r', hp, hle, h⟩ := gain_puncture hsmall orth hs hq hθ hr inp
    rw [region_true] at h
    obtain ⟨z', y', k, hh⟩ := finish_puncture hp h
    exact ⟨_, z', y', k, hp, hle, hh⟩

end Yamabe.Uhlenbeck.LocalCompactness

end

end OAI
