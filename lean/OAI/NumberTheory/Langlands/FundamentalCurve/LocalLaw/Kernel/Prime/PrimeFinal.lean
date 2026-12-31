module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Prime.PrimeBranch
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Engine
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Classification
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.PoissonPW
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Prime.PrimeAcross
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Radial

/-!
# Contact law on time slices at a prime

Combines angular engine and Lie endgame with source coefficients and
self comparison.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Prime

open MeasureTheory.Langlands

open Set Filter Topology _root_.MeasureTheory

attribute [local irreducible] score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] [AtPrime D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
variable {K : Kernel D G} {E : Experiments D}

open scoped Analysis.Langlands.Frobenius
variable {Q : D →ₜ* G} {d : UDual G → ℝ} {p q t : ℝ}

open scoped ENNReal

omit [AtPrime D] in
private lemma vol_left (a : D) (t) :
    (vol.restrict (slice t)).map (fun x => a*x) = vol.restrict (slice (time a+t)) := by
  have pre : (fun x => a*x) ⁻¹' slice (time a+t) = slice t := by
    ext; simp [slice,time_mul]
  conv_rhs => rw [← map_mul_left_eq_self vol a]
  rw [Measure.restrict_map (by fun_prop) (isCompact_slice _).measurableSet, pre]

private lemma vol_right (a : D) (ha : time a = 0) (t) :
    (vol.restrict (slice t)).map (fun x => x*a) = vol.restrict (slice t) := by
  have pre t : (fun x => x*a) ⁻¹' slice t = slice t := by
    ext; simp [slice,time_mul,ha]
  have eq : vol.map (fun x => x*a) = vol := by
    obtain ⟨c,hc⟩ : ∃ c : ℝ≥0∞, vol.map (fun x => x*a) = c • vol :=
      ⟨↑(Measure.haarScalarFactor _ _), Measure.isMulLeftInvariant_eq_smul _ _⟩
    have h := congrArg (fun m => m (slice 0)) hc
    rw [Measure.map_apply (by fun_prop) (isCompact_slice _).measurableSet, pre,
      Measure.smul_apply, smul_eq_mul] at h
    rw [show vol (slice 0) = ENNReal.ofReal (period D) from (finiteHyp D).volume] at h
    have c1 : c = 1 :=
      (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr period_pos).ne' ENNReal.ofReal_ne_top).mp
        (h.symm.trans (one_mul _).symm)
    rw [hc,c1,one_smul]
  conv_rhs => rw [← eq]
  rw [Measure.restrict_map (by fun_prop) (isCompact_slice _).measurableSet, pre]

private lemma wdMap {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A → B} (hf : Measurable f) {d : B → ℝ≥0∞} (h : Measurable d) :
    (μ.map f).withDensity d = (μ.withDensity (d ∘ f)).map f :=
  Measure.ext (fun _ hs => by
    rw [Measure.map_apply hf hs, withDensity_apply _ hs, withDensity_apply _ (hf hs)]
    exact setLIntegral_map hs h hf)

variable (H : K.Prime E Q d)
include H
section
variable [MeasurableSpace G] [BorelSpace G]

private lemma q_vol (ht : t ∈ range (time : D → ℝ)) :
    (vol.restrict (slice t)).map Q = ENNReal.ofReal (period D) • haarProb G := by
  obtain ⟨a,rfl⟩ := ht
  have m : Measurable Q := Q.continuous.measurable
  let μ := (vol.restrict (slice (time a))).map Q
  have mass : μ univ = ENNReal.ofReal (period D) := by
    unfold μ
    rw [Measure.map_apply m MeasurableSet.univ, preimage_univ]
    rw [← add_zero (time a), ← vol_left, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
    exact (finiteHyp D).volume
  have : IsFiniteMeasure μ := ⟨mass ▸ ENNReal.ofReal_lt_top⟩
  have : μ.IsMulLeftInvariant := ⟨by
    intro g
    obtain ⟨b,rfl⟩ := H.onto g
    unfold μ
    have w := vol_left (b : D) (time a)
    rw [time_ker,zero_add] at w
    conv_rhs => rw [← w]
    rw [Measure.map_map (by fun_prop) m, Measure.map_map m (by fun_prop)]
    exact congrArg (fun f => Measure.map f _) (funext fun x => (map_mul Q _ _).symm)⟩
  obtain ⟨c,hc⟩ : ∃ c : ℝ≥0∞, μ = c • haarProb G :=
    ⟨↑(Measure.haarScalarFactor _ _), Measure.isMulLeftInvariant_eq_smul _ _⟩
  have eq : c = ENNReal.ofReal (period D) := by simpa [hc] using mass
  exact eq ▸ hc

private lemma law_on [MeasurePW G] [RowPW G] (fusion : FusionTheorem)
    {σ : SU2 →ₜ* G} (ps : PoissonData σ)
    (deg : ∀ X : UDual G, d X = (X.dim - 1 : ℝ)/2)
    (ht : 0 ≤ t) :
    (K.S 1 1 1 1).restrict (slice t) = baseSlice σ Q t := by
  let den (x) := ENNReal.ofReal (pDensity σ t x)
  have m : Measurable den := (ps.measurable ht).ennreal_ofReal
  have q : Measurable Q := Q.continuous.measurable
  let ν := vol.withDensity (den ∘ Q)
  change _ = (vol.restrict (slice t)).withDensity (den ∘ Q)
  have res : ν.restrict (slice t) = _ :=
    restrict_withDensity (isCompact_slice t).measurableSet _
  rw [← res]
  by_cases hz : t ∈ range (time : D → ℝ)
  swap
  · have : slice (D := D) t = ∅ := eq_empty_of_forall_notMem (fun a e => hz ⟨a,e⟩)
    simp [this]
  have map : (ν.restrict (slice t)).map Q =
      ENNReal.ofReal (period D) • pMeasure σ t := by
    rw [res, ← wdMap _ q m, H.q_vol hz, withDensity_smul_measure]
    rfl
  refine moment_ext (H.addr hz) (H.slice_fin zero_lt_one zero_lt_one 1 1 t) ?_
    (H.saturated zero_lt_one zero_lt_one 1 1 t) ?_ ?_
  · have := ps.prob ht
    have e := congrArg (fun μ => μ univ) map
    simp [Measure.map_apply q] at e
    rw [e]
    exact ENNReal.ofReal_lt_top
  · intro v hv ev
    rw [res]
    have e := wdMap (vol.restrict (slice t)) (show Measurable (·*v) by fun_prop) (m.comp q)
    rwa [vol_right _ hv,
      show (den ∘ Q) ∘ (·*v) = den ∘ Q by ext; simp [ev], eq_comm] at e
  · intro X
    have b : moment Q X t ν = period D • pRate X.dim t • 1 := by
      calc
        _ = ∫ g, X.ρ g ∂(ν.restrict (slice t)).map Q :=
          (integral_map q.aemeasurable (continuous_ρ X).aestronglyMeasurable).symm
        _ = _ := by
          rw [map, integral_smul_measure, ps.fourier ht, ENNReal.toReal_ofReal period_nonneg]
    rw [b, H.reveal X zero_lt_one zero_lt_one _ _ hz, mul_one,
      H.amp_right X zero_lt_one (Real.exp_pos _) (Real.one_le_exp ht),
      Real.log_one, Real.log_exp, sub_zero, one_mul, inv_one, one_mul, map_one]
    have mpos : (0:ℝ) < X.dim := Nat.cast_pos.mpr (RowPW.pos X)
    have src : (X.dim : ℝ) • K.amp Q X 1 1 = (period D : ℂ) := by
      rw [← H.source fusion X, deg]; congr 1; ring
    apply smul_right_injective _ mpos.ne'
    dsimp only
    rw [← smul_assoc, smul_comm (X.dim : ℝ) (Real.exp _), src,
      smul_assoc, Complex.coe_smul, smul_comm, smul_comm (X.dim : ℝ),
      smul_smul (X.dim : ℝ), pRate, mul_div_cancel₀ _ mpos.ne', deg]
end

variable [RowPW G] [MeasurePW G]

private lemma conclusion (fusion : FusionTheorem) (poisson : PoissonPW)
    (deg : ∀ X : UDual G, d X = (X.dim-1 : ℝ)/2)
    (σ : SU2 →ₜ* G) (onto : Function.Surjective σ) :
    SliceLaw σ Q := by
  borelize G
  have ps := poisson onto
  refine ⟨onto,
    fun g => let ⟨b,hb⟩ := H.onto g; ⟨b,b.property,hb⟩, fun t ht =>
      (H.positive fusion ht).trans (H.law_on fusion ps deg ht.le), ?_, ?_⟩
  · have c : IsOpen {a | Q a ≠ 1} := isOpen_ne_fun Q.continuous continuous_const
    rw [← H.law_on fusion ps deg le_rfl, Measure.restrict_restrict c.measurableSet,
      inter_comm]
    exact (H.compare fusion ((isClopen_slice 0).isOpen.inter c) inter_subset_left
      (by rintro _ h rfl; exact h.2 (map_one _))).2 (fun _ h e => h.2 e.2)
  · have c : IsOpen ({1}ᶜ : Set D) := isClosed_singleton.isOpen_compl
    rw [← H.law_on fusion ps deg le_rfl, Measure.restrict_restrict c.measurableSet,
      inter_comm]
    exact (H.compare fusion ((isClopen_slice 0).isOpen.inter c) inter_subset_left
      inter_subset_right).1.trans Measure.restrict_le_self

lemma wide (fusion : FusionTheorem) (X : UDual G) : K.Wide X := by
  obtain ⟨a,_,ha⟩ := (finiteHyp D).central
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log 8 / time a)
  let t := (n:ℝ) * time a
  have big : 8 ≤ Real.exp t := (Real.log_le_iff_le_exp (by norm_num)).mp ((div_lt_iff₀ ha).mp hn).le
  have ht : t ∈ range (time : D → ℝ) := by
    change t ∈ times D
    simpa [t] using (times D).nsmul_mem (show time a ∈ times D from ⟨_,rfl⟩) n
  obtain ⟨f,hf,c⟩ := H.witness X ht zero_lt_one zero_lt_one
    ((H.amp_ne X zero_lt_one (mul_pos (Real.exp_pos t) zero_lt_one)).mpr
      (H.amp_one_ne fusion X))
  refine ⟨f, right_slice zero_lt_one zero_lt_one (by linarith) hf,
    fun a ha => ?_, c⟩
  have ta : time a = t := hf.support ha
  rwa [LocalLaw.scale, ta]

theorem law (engine : Engine) (rigid : AngularFinite) (poisson : PoissonPW)
    (fusion : FusionTheorem) (adaptive : E.Adaptive) :
    ∃ σ : SU2 →ₜ* G, SliceLaw σ Q := by
  obtain ⟨W⟩ := engine K E d H.toPresents H.ord adaptive
    (H.recovery_all _ (singleton_subset_iff.mpr (by simp))) H.toRadial
  let c : Cut G := { H := G, q := ContinuousMonoidHom.id G, onto := fun g => ⟨g,rfl⟩ }
  let o (X : UDual G) : OnCut c X := ⟨X.ρ, continuous_ρ X, fun _ => rfl⟩
  have hc : c.Detected K.Wide :=
    fun g h => H.detect_g g fun X _ => h X (H.wide fusion X) (o X)
  obtain ⟨⟨σ,onto⟩,deg⟩ := rigid G W.V (W.j c) d (W.angular c hc)
    (fun X => W.square c hc X (H.wide fusion X) (o X)) H.nonneg (H.strict fusion)
  exact ⟨σ, H.conclusion fusion poisson deg σ onto⟩

lemma solid : K.Solid where
  totals {p r} hp hr x y t ht := by
    let z : Bool → ℝ := fun i => if i then p else r
    have hz : ∀ i, 0 < z i := by rintro (_|_); exact hr; exact hp
    obtain ⟨u,e⟩ := (H.calls z hz).realize (H.cread z hz) (H.ord.good _ hz).continuous
      (full_haar _) (fun i => if i then x else y)
    have ne : true ≠ false := by decide
    have eq : K.S p r x y = (E.atPrice z).S true false u :=
      (H.loc hp hr x y).ext ((H.ord.good z hz).local_edge ne u)
        (isOpen_allowed ..) (fun f hf => by
          have := e ⟨_,_,f,ne,hf⟩
          unfold Kernel.read Kernel.score Edges.read Edges.score at this
          exact this)
    rw [eq, H.branch.totals z hz _ _ ne u t ht]
    simp [z]
  relative hp hr _ _ _ _ := (H.read_rel hp hr ..).mp

omit H

omit [RowPW G] [MeasurePW G] [AtPrime D] in
private lemma twist_lift (h : K.FiniteLift Q) {c} (hc : Phase c) :
    ∃ Q', (K.twist c).FiniteLift Q' ∧ ∀ a, Q' a = c (time a) * Q a := by
  let Q' : D →ₜ* G :=
    { toFun := fun a => c (time a) * Q a
      map_one' := by simp [hc.zero]
      map_mul' := by
        intro a b
        rw [time_mul,hc.add,map_mul,mul_assoc,mul_assoc,
          ← mul_assoc (c (time b)),hc.central _ (Q a),mul_assoc]
      continuous_toFun := (hc.continuous.comp continuous_time).mul Q.continuous }
  refine ⟨Q', ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro g
    obtain ⟨a,ha⟩ := h.onto g
    exact ⟨a, show c (time (a:D))*Q a = g from by simp [hc.zero, ha]⟩
  intro a b s t p r hp hr hs ht f hf x y
  have eq a s p (hp : 0 < p) (hs : s * scale a = p) x :
      c (Real.log s) * (x * Q' a) = c (Real.log p) * x * Q a := by
    have ne : s ≠ 0 := left_ne_zero_of_mul (hs ▸ hp.ne')
    rw [← hs, Real.log_mul ne (scale_pos _).ne', scale, Real.log_exp, hc.add,
      mul_assoc _ _ x, hc.central (time a) x, mul_assoc, mul_assoc]
    rfl
  rw [score_twist, score_twist, eq a s p hp hs, eq b t r hr ht]
  exact h.lift a b hp hr hs ht hf _ _

/-- Finite contact law from a presentation. -/
public theorem law_of (model : K.Good E) (lift : K.FiniteLift Q) (b : E.Branched)
    (engine : Engine) (rigid : AngularFinite) (poisson : PoissonPW)
    (fusion : FusionTheorem) (adaptive : E.Adaptive) :
    ∃ c d Q' σ, K.Classification E Q c d Q' σ := by
  have ties : Ties D := by
    intro _ a
    filter_upwards [(isClopen_slice (time a)).isOpen.mem_nhds (show a ∈ slice (time a) from rfl)]
      with b hb using congrArg Real.exp hb
  obtain ⟨c,hc,d,hd⟩ := model.radial ties
  obtain ⟨Q',hQ,eq⟩ := twist_lift lift hc
  have h : (K.twist c).Prime E Q' d := ⟨model.twist_good hc, hQ, hd, b⟩
  obtain ⟨σ, sl⟩ := h.law engine rigid poisson fusion adaptive
  exact ⟨c,d,Q',σ, model.toPresents, lift, hc, hd, h.toPresents, hQ, eq, h.solid, sl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Prime
