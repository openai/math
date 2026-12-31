module

public import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
public import OAI.NumberTheory.Langlands.Plaques.Kernel
import OAI.NumberTheory.Langlands.Jordan.Subdivision
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Weight pairings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Plaque.Geo.OK

open Topology.Langlands

open _root_.MeasureTheory Filter _root_.Topology Set MulOpposite

variable {J D H : Type} [Group J] [Group H] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
  [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [Nonempty D] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]

set_option linter.unusedSectionVars false

variable {G : Geo J D H} {s t : Set D} {K : Subgroup J} (ok : G.OK)

include ok

local notation "W" => G.plaques.weights

lemma closure_of_C₀ [TotallyDisconnectedSpace J]
    (x : Plaques.BFun D) (c : Continuous x)
    (v : Tendsto x (cocompact _) (𝓝 0))
    (blur : ∀ d w, x (G.blur d w) = x d) : x ∈ G.plaques.simple.topologicalClosure := by
  refine G.plaques.closure_of_patches x v ?_
  intro ε hε d
  let := ok.topGroup
  let f (p : H × J) := G.view d (p.1,p.2,1)
  have cf : Continuous f := ok.continuous.comp
    (continuous_const.prodMk (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have hc : Tendsto (fun p => x (f p)) (𝓝 (1,1)) (𝓝 (x d)) := by
    have e : f (1,1) = d := by simp [f, view, ok.shift_one, ok.blur_one]
    simpa only [ContinuousAt, Function.comp_def, e] using
      (c.comp cf).continuousAt (x := (1,1))
  obtain ⟨s,hs,t,ht,h⟩ := mem_nhds_prod_iff.mp (hc (Metric.ball_mem_nhds _ hε))
  obtain ⟨K,hK,hKt⟩ := exists_isCO_le ht
  obtain ⟨m,hm,_,h'⟩ := ok.nhds_reads hK d hs
  refine ⟨_,(ok.matches.small _).mpr (ok.small_tube hK _), h', ?_⟩
  intro y hy
  obtain ⟨g,hg,j,hj,w,rfl⟩ := Foot.mem_tube _ |>.mp hy
  have he := @h (g,j) ⟨hm (subset_closure hg),hKt hj⟩
  simpa [Metric.mem_ball, f, view, blur] using he

lemma weight_of_C₀ (x : Plaques.BFun D) (c : Continuous x)
    (v : Tendsto x (cocompact _) (𝓝 0))
    (blur : ∀ d w, x (G.blur d w) = x d) (hK : IsCO K)
    (fixed : ∀ d, ∀ j ∈ K, x (op j • d) = x d) : x ∈ W := by
  refine ⟨G.plaques.closure_of_patches x v ?_, ?_⟩
  · intro ε hε d
    let f := G.shift d
    have cf : Continuous f := ok.continuous_shift.comp
      (continuous_const.prodMk continuous_id')
    have mem : f ⁻¹' (x ⁻¹' Metric.ball (x d) ε) ∈ 𝓝 (1 : H) :=
      cf.continuousAt (c.continuousAt (by
        simp only [f, ok.shift_one]
        exact Metric.ball_mem_nhds _ hε))
    obtain ⟨m,hm,_,h⟩ := ok.nhds_reads hK d mem
    refine ⟨_,(ok.matches.small _).mpr (ok.small_tube hK _),h,?_⟩
    intro y hy
    obtain ⟨g,hg,j,hj,w,rfl⟩ := Foot.mem_tube _ |>.mp hy
    rw [view, blur, fixed _ j hj]
    exact hm (subset_closure hg)
  · exact mem_of_superset hK.mem_nhds fun _ hj => Plaques.bfun_ext fun d => fixed d _ hj

lemma meas : G.plaques.Meas :=
  fun _ h => ((ok.matches.small _).mp h).measurableSet

/-- Diagonal pairing. -/
def selfKernel : W →L[ℂ] W →L[ℂ] ℂ :=
  letI := ok.prob
  ok.meas.kernel G.μ measurable_id measurable_id

lemma selfKernel_apply (x y : W) :
    ok.selfKernel x y = ∫ d, x.val d * y.val d ∂G.μ := rfl

/-- Integrated offset pairing. -/
def offsetKernel (Ω : Jordan G.ν) : W →L[ℂ] W →L[ℂ] ℂ :=
  letI := ok.prob
  letI := ok.isHaarMeasure
  letI : IsFiniteMeasure (G.ν.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact Ω.isJordan.measure_lt_top⟩
  ok.meas.kernelOffset G.μ (G.ν.restrict Ω) ok.continuous_shift.measurable

variable (Ω : Jordan G.ν)

private lemma fin : IsFiniteMeasure (G.ν.restrict Ω) :=
  letI := ok.isHaarMeasure
  ⟨by rw [Measure.restrict_apply_univ]; exact Ω.isJordan.measure_lt_top⟩

lemma offsetKernel_apply (x y : W) :
    ok.offsetKernel Ω x y = ∫ g in (Ω : Set H), ∫ d, x.val d * y.val (G.shift d g) ∂G.μ ∂G.ν :=
  letI := ok.prob
  letI := ok.fin Ω
  ok.meas.kernelOffset_apply _ _ ok.continuous_shift.measurable x y

lemma offsetKernel_add (x y : W) :
    Mask.Add fun Ω => ok.offsetKernel Ω x y := by
  let := ok.prob
  refine ⟨by simp [offsetKernel_apply], ?_⟩
  intro a b disj
  have h (c : Jordan G.ν) :
      IntegrableOn (fun g => ∫ d, x.val d * y.val (G.shift d g) ∂G.μ) c G.ν :=
    letI := ok.fin c
    ok.meas.kernelOffset_int _ _ ok.continuous_shift.measurable x y
  simp only [offsetKernel_apply, Jordan.coe_sup]
  exact setIntegral_union (Jordan.disjoint.mp disj) b.measurableSet (h a) (h b)

lemma right_invariant (f : D → ℂ) (b : G.Frame) :
    (∫ d, f (G.view d b) ∂G.μ) = ∫ d, f d ∂G.μ :=
  (ok.invariant b).integral_comp (ok.move b).toMeasurableEquiv.measurableEmbedding f

lemma selfKernel_invariant (j : J) (x y : W) :
    ok.selfKernel (G.plaques.rep j x) (G.plaques.rep j y) = ok.selfKernel x y := by
  simpa [selfKernel_apply, Plaques.rep_val, ok.as_smul] using
    ok.right_invariant (fun d => x.val d * y.val d) (1,j,1)


lemma offsetKernel_invariant (j : J) (x y : W) :
    ok.offsetKernel Ω (G.plaques.rep j x) (G.plaques.rep j y) = ok.offsetKernel Ω x y := by
  rw [offsetKernel_apply, offsetKernel_apply]
  congr 1
  ext g
  simpa [Plaques.rep_val, ok.as_smul, ok.shift_smul] using
    ok.right_invariant (fun d => x.val d * y.val (G.shift d g)) (1,j,1)

/-- If the second plaque pulls into the first for every offset, its diagonal
pairing approximates the first's offset pairing with error controlled just by
the plaque volume loss. This allows any quadrature rule meeting this condition.
-/
lemma approximation (y : W) {δ : ℝ} (hs : s ∈ G.plaques.small)
    (ht : t ∈ G.plaques.small)
    (inc : ∀ g ∈ Ω, (G.shift · g) ⁻¹' t ⊆ s)
    (loss : G.μ.real s - G.μ.real t ≤ δ) :
    ‖ok.offsetKernel Ω (G.plaques.chip hs) y -
       (G.ν.real Ω : ℂ) * ok.selfKernel (G.plaques.chip ht) y‖ ≤
      ‖y‖ * δ * G.ν.real Ω := by
  let := ok.prob
  let := ok.isHaarMeasure
  let := ok.fin Ω
  let f := ok.selfKernel (G.plaques.chip ht) y
  have k : (G.ν.real Ω : ℂ) * f = ∫ _g in (Ω : Set H), f ∂G.ν := by
    simp [Complex.real_smul]
  rw [k, offsetKernel_apply,
    ← integral_sub (ok.meas.kernelOffset_int _ _ ok.continuous_shift.measurable _ _)
      (integrable_const _)]
  apply norm_setIntegral_le_of_norm_le_const Ω.isJordan.measure_lt_top
  intro g hg
  let a : D → D := (G.shift · g)
  have ma : MeasurePreserving a G.μ G.μ := by
    have h : (G.view · (g,1,1)) = a := funext fun _ => ok.as_shift ..
    rw [← h]; exact ok.invariant _
  let z : D → ℂ := fun d => y.val (a d)
  have zm : Integrable z G.μ :=
    Integrable.of_bound ((ok.meas.weight y).comp ma.measurable).aestronglyMeasurable ‖y‖
      (Eventually.of_forall fun _ => Plaques.norm_apply_le _ _)
  let u := a ⁻¹' t
  have ms := ok.meas s hs
  have mt := ok.meas t ht
  have mu := mt.preimage ma.measurable
  have eq : f = ∫ d in u, z d ∂G.μ := by
    unfold f
    rw [selfKernel_apply, ← ok.right_invariant _ (g,1,1), ← integral_indicator mu]
    congr 1
    ext d
    simp [ok.as_shift, Plaques.chip_val, Plaques.ind_apply, z, a, indicator]; rfl
  have e (d : D) : (G.plaques.chip hs).val d * y.val (G.shift d g) = s.indicator z d := by
    simp [Plaques.chip_val,Plaques.ind_apply,z,a,indicator]
  simp_rw [e, eq]
  rw [integral_indicator ms, ← setIntegral_sdiff mu zm.integrableOn (inc g hg)]
  have bd := norm_setIntegral_le_of_norm_le_const (measure_lt_top G.μ (s \ u)) (f := z)
    (C := ‖y‖) (fun d _ => Plaques.norm_apply_le _ _)
  refine bd.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [measureReal_sdiff (inc g hg) mu, ma.measureReal_preimage mt.nullMeasurableSet]
  exact loss
lemma compact_core (hs : G.Small s) (hK : IsCO K)
    (fix : Plaques.Fixed K s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, t ⊆ interior s ∧ G.Small t ∧ Plaques.Fixed K t ∧ IsCompact t ∧
      G.μ.real s - G.μ.real t ≤ δ := by
  let := ok.isHaarMeasure; let := ok.prob
  have patch (x : D) (hx : x ∈ interior s) :
      ∃ u, u ⊆ interior s ∧ G.Small u ∧ Plaques.Fixed K u ∧ IsCompact u ∧ u ∈ 𝓝 x := by
    have ct : Continuous (G.shift x) :=
      ok.continuous_shift.comp (continuous_const.prodMk continuous_id')
    obtain ⟨m,hm,_,h⟩ := ok.nhds_reads hK x (ct.continuousAt (x := 1)
      (isOpen_interior.mem_nhds (by rwa [ok.shift_one])))
    let c : Jordan G.ν :=
      ⟨closure ↑m,⟨⟨isClosed_closure.measurableSet,
        measure_mono_null frontier_closure_subset m.isJordan.null⟩,
        by rw [closure_closure]; exact m.isJordan.compact⟩⟩
    let a : G.Foot := ⟨x,c⟩
    refine ⟨a.tube K, ?_,ok.small_tube hK a, ok.fixed_tube a K,?_,?_⟩
    · intro d hd
      obtain ⟨g,hg,j,hj,v,rfl⟩ := a.mem_tube.mp hd
      have fix' : (ok.move (1,j,v)) ⁻¹' s = s := by
        ext y
        change G.blur (op j • G.shift y 1) v ∈ s ↔ y ∈ s
        rw [ok.shift_one, hs.mem_blur]
        exact Set.ext_iff.mp (fix j hj) _
      have pre : G.shift x g ∈ (ok.move (1,j,v)) ⁻¹' interior s := by
        rw [Homeomorph.preimage_interior, fix']
        exact hm hg
      change G.view (G.shift x g) (1,j,v) ∈ interior s at pre
      simpa [view,ok.shift_one,a] using pre
    · let := ok.compact
      exact (m.isJordan.compact.prod (hK.isCompact.prod isCompact_univ)).image
        (ok.continuous_view x)
    · exact mem_of_superset h (image_mono (prod_mono subset_closure Subset.rfl))
  obtain ⟨A,hA,ca,_,err⟩ :=
    isOpen_interior.measurableSet.exists_isCompact_isClosed_sdiff_lt
      (measure_ne_top G.μ (interior s)) (ENNReal.ofReal_pos.mpr hδ).ne'
  choose! u sub hu fu cu uh using patch
  obtain ⟨l,hl,cov⟩ := ca.elim_nhds_subcover u (fun x hx => uh x (hA hx))
  let t := ⋃ x ∈ l, u x
  have ht : t ⊆ interior s := iUnion₂_subset (fun x hx => sub x (hA (hl x hx)))
  have st : G.Small t := (ok.matches.small _).mp
    (G.plaques.ring.biUnion_mem l (fun x hx =>
      (ok.matches.small _).mpr (hu x (hA (hl x hx)))))
  refine ⟨_,ht,st,?_,l.isCompact_biUnion fun x hx => cu x (hA (hl x hx)),?_⟩
  · intro j hj
    dsimp [t]
    simp only [preimage_iUnion]
    exact iUnion₂_congr fun x hx => fu x (hA (hl x hx)) j hj
  · rw [← measureReal_sdiff (ht.trans interior_subset) st.measurableSet]
    have sub : s \ t ⊆ (interior s \ A) ∪ frontier s := by
      intro x hx
      by_cases hi : x ∈ interior s
      · exact .inl ⟨hi,fun h => hx.2 (cov h)⟩
      · exact .inr ⟨subset_closure hx.1, hi⟩
    refine ENNReal.toReal_le_of_le_ofReal hδ.le ?_
    apply le_trans ((measure_mono sub).trans (measure_union_le ..))
    rw [hs.null,add_zero]
    exact err.le

lemma eventually_incident (hs : s ∈ G.plaques.small) (hK : IsCO K)
    (fix : Plaques.Fixed K s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : Finpartition Ω in atBot, ∀ c ∈ p.parts,
      ∃ t ∈ G.plaques.small, Plaques.Fixed K t ∧ IsCompact t ∧
        (∀ g ∈ closure (c : Set H), (G.shift · g) ⁻¹' t ⊆ s) ∧
        G.μ.real s - G.μ.real t ≤ δ := by
  let := ok.isHaarMeasure
  obtain ⟨t,ts,h,f,cp,b⟩ := ok.compact_core ((ok.matches.small _).mp hs) hK fix hδ
  obtain ⟨A,B,_,ho,ha,hb,sub⟩ := generalized_tube_lemma cp
    (isCompact_singleton (x := (1 : H)))
    (isOpen_interior.preimage ok.continuous_shift (t := interior s))
    (by rintro ⟨x,y⟩ ⟨hx,hy : y = 1⟩; subst y; simpa [Function.uncurry,ok.shift_one] using ts hx)
  filter_upwards [Ω.eventually_small (fun x => (fun g => x*g⁻¹) ⁻¹' B)
    (fun x _ => (ho.preimage (by fun_prop)).mem_nhds
      (show x*x⁻¹ ∈ B by simpa using hb (mem_singleton _)))] with p hp
  intro c hc
  obtain ⟨x,_,xs⟩ := hp c hc
  have mt := ok.small_move h (x⁻¹,1,1)
  refine ⟨_,(ok.matches.small _).mpr mt,?_,(ok.move _).isCompact_preimage.mpr cp,?_,?_⟩
  · intro j hj
    ext d
    simp only [mem_preimage,ok.as_shift,ok.shift_smul]
    exact Set.ext_iff.mp (f j hj) _
  · intro g hg d hd
    simp only [mem_preimage,ok.as_shift] at hd
    apply interior_subset
    have : G.shift (G.shift (G.shift d g) x⁻¹) (x*g⁻¹) ∈ interior s :=
      sub (show (_,_) ∈ _ from ⟨ha hd, xs hg⟩)
    simpa [ok.shift_shift,ok.shift_one] using this
  · rwa [(ok.invariant _).measureReal_preimage h.measurableSet.nullMeasurableSet]

end OAI.NumberTheory.Langlands.Plaque.Geo.OK
