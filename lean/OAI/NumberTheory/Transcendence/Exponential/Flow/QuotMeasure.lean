module

public import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Topology.Covering.Quotient
public import OAI.NumberTheory.Transcendence.Exponential.Flow.HaarDefs
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Invariant measures on homogeneous spaces

For a locally compact Polish group G and discrete Γ:

* uniqueness of invariant probability;
* lift invariant probability under finite-index passage;
* if unimodular, Haar normalization on every orbit patch;
* if unimodular, existence of nonzero invariant locally finite measure.

For lifting we use counting measures on fibers. For existence we complete
an injective patch to a fundamental domain and use the Mathlib quotient
measure theorem. Compare also the tile methods in the OAI BorderVNP
CoverFrame and CoverHecke files.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Flow

open MeasureTheory
open Matrix
open scoped Matrix.Norms.Operator
open Set Filter Topology
open scoped ENNReal Pointwise


namespace CountLift
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Maps for which counting measures on fibers vary measurably. -/
structure Split (f : X → Y) : Prop where
  image : ∀ ⦃s⦄, MeasurableSet s → MeasurableSet (f '' s)
  cover : ∃ U : ℕ → Set X, (∀ n, MeasurableSet (U n) ∧ InjOn f (U n)) ∧ (⋃ n, U n) = univ

def fiber (f : X → Y) (y : Y) : Measure X := Measure.count.restrict (f ⁻¹' {y})

def lift (f : X → Y) (μ : Measure Y) : Measure X := μ.bind (fiber f)

variable [MeasurableSingletonClass X] {f : X → Y}

omit [MeasurableSpace Y] in
lemma fiber_patch {s} (hs : MeasurableSet s) (hi : InjOn f s) (y) :
    fiber f y s = (f '' s).indicator (fun _ => 1) y := by
  rw [fiber, Measure.restrict_apply hs]
  by_cases hy : y ∈ f '' s
  · rw [indicator_of_mem hy]
    obtain ⟨x,hx,rfl⟩ := hy
    rw [show s ∩ f ⁻¹' {f x} = {x} from Set.ext fun z =>
      ⟨fun hz => hi hz.1 hx hz.2, by rintro rfl; exact ⟨hx,rfl⟩⟩, Measure.count_singleton]
  · rw [indicator_of_notMem hy, Measure.count_eq_zero_iff]
    exact eq_empty_of_forall_notMem fun x hx => hy ⟨x,hx.1,hx.2⟩

lemma measurable_eval (h : Split f) {s} (hs : MeasurableSet s) :
    Measurable (fun y => fiber f y s) := by
  obtain ⟨U,hU,hu⟩ := h.cover
  let S := disjointed (fun n => s ∩ U n)
  have hm (n) : MeasurableSet (S n) :=
    MeasurableSet.disjointed (fun n => hs.inter (hU n).1) _
  rw [show s = ⋃ n, S n by rw [iUnion_disjointed,← inter_iUnion,hu,inter_univ]]

  have hi (n) : InjOn f (S n) :=
    (hU n).2.mono ((disjointed_subset _ _).trans inter_subset_right)
  have hd : Pairwise (Function.onFun Disjoint S) := disjoint_disjointed _
  simp_rw [measure_iUnion hd hm]
  have hp (n) := fiber_patch (hm n) (hi n)
  simp_rw [hp]
  exact Measurable.tsum fun n => measurable_const.indicator (h.image (hm n))

lemma measurable_fiber (h : Split f) : Measurable (fiber f) :=
  Measure.measurable_of_measurable_coe _ (fun _ => measurable_eval h)

lemma lift_apply (h : Split f) (μ : Measure Y) {s} (hs : MeasurableSet s) :
    lift f μ s = ∫⁻ y, fiber f y s ∂μ :=
  Measure.bind_apply hs (measurable_fiber h).aemeasurable

lemma patch (h : Split f) (μ : Measure Y) {s} (hs : MeasurableSet s) (hi : InjOn f s) :
    lift f μ s = μ (f '' s) := by
  simp_rw [lift_apply h μ hs, fiber_patch hs hi]
  rw [lintegral_indicator (h.image hs), setLIntegral_one]

variable (G : Type*) [Group G] [MulAction G X] [MulAction G Y]
    [MeasurableConstSMul G X] [MeasurableConstSMul G Y]

omit [MeasurableSpace Y] [MeasurableConstSMul G Y] in
lemma fiber_action (he : ∀ (g : G) x, f (g • x) = g • f x)
    {s} (hs : MeasurableSet s) (g : G) (y : Y) :
    fiber f y ((fun x => g • x) ⁻¹' s) = fiber f (g • y) s := by
  rw [fiber,fiber,Measure.restrict_apply ((measurable_const_smul g) hs),
    Measure.restrict_apply hs, ← Measure.count_injective_image (MulAction.injective g)]
  congr 1
  ext x
  constructor
  · rintro ⟨x,⟨hx,(h : f x = y)⟩,rfl⟩
    exact ⟨hx,show f (g • x) = g • y from by rw [he,h]⟩
  · rintro ⟨hx,(h : f x = g • y)⟩
    exact ⟨g⁻¹ • x, ⟨by simpa using hx,show f (g⁻¹ • x) = y from by rw [he,h,inv_smul_smul]⟩,
      smul_inv_smul g x⟩

lemma invariant (h : Split f) (he : ∀ (g : G) x, f (g • x) = g • f x)
    (μ : Measure Y) [SMulInvariantMeasure G Y μ] :
    SMulInvariantMeasure G X (lift f μ) := by
  constructor
  intro g s hs
  rw [lift_apply h μ ((measurable_const_smul g) hs), lift_apply h μ hs]
  simp_rw [fiber_action G he hs]
  exact (measurePreserving_smul g μ).lintegral_comp (measurable_eval h hs)

omit [MeasurableConstSMul G Y] in
lemma total (h : Split f) (he : ∀ (g : G) x, f (g • x) = g • f x)
    (y : Y) (hy : ∀ z, ∃ g : G, g • y = z)
    (μ : Measure Y) [IsProbabilityMeasure μ] :
    lift f μ univ = Measure.count (f ⁻¹' {y}) := by
  have hf (z) : fiber f z univ = Measure.count (f ⁻¹' {y}) := by
    obtain ⟨g,rfl⟩ := hy z
    rw [← fiber_action G he .univ, preimage_univ, fiber, Measure.restrict_apply .univ, univ_inter]
  simp_rw [lift_apply h μ .univ,hf]
  simp

omit [MeasurableSingletonClass X] in
lemma transversal (h : Split f) (hm : Measurable f) (surj : Function.Surjective f)
    {s} (hs : MeasurableSet s) (hi : InjOn f s) :
    ∃ t, s ⊆ t ∧ MeasurableSet t ∧ BijOn f t univ := by
  obtain ⟨U,hU,hc⟩ := h.cover
  let V : ℕ → Set X := fun n => Nat.casesOn n s U
  have hv (n) : MeasurableSet (V n) ∧ InjOn f (V n) := by
    cases n
    · exact ⟨hs,hi⟩
    · exact hU _
  let A := disjointed (fun n => f '' V n)
  have ha : (⋃ n, A n) = univ := by
    rw [iUnion_disjointed]
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x,rfl⟩ := surj y
    obtain ⟨n,hx⟩ := mem_iUnion.mp (show x ∈ ⋃ n, U n by rw [hc]; trivial)
    exact mem_iUnion.mpr ⟨n+1,x,hx,rfl⟩
  refine ⟨⋃ n, V n ∩ f ⁻¹' A n, ?_, ?_, (mapsTo_univ _ _), ?_, ?_⟩
  · intro x hx
    refine mem_iUnion.mpr ⟨0,hx,?_⟩
    unfold A
    rw [disjointed_zero]
    exact ⟨x,hx,rfl⟩
  · exact MeasurableSet.iUnion fun n => (hv n).1.inter
      (hm (MeasurableSet.disjointed (fun i => h.image (hv i).1) n))
  · intro x hx y hy he
    obtain ⟨i,hxi,hxa⟩ := mem_iUnion.mp hx
    obtain ⟨j,hyj,hya⟩ := mem_iUnion.mp hy

    have : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (show Disjoint (A i) (A j) from disjoint_disjointed _ hne)
        (show f x ∈ A i from hxa) (by rw [he]; exact hya)
    subst j
    exact (hv i).2 hxi hyj he
  · intro y hy
    rw [←ha] at hy
    obtain ⟨i,hyi⟩ := mem_iUnion.mp hy
    obtain ⟨x,hx,rfl⟩ := (show A i ⊆ f '' V i from disjointed_subset _ _) hyi
    exact ⟨x,mem_iUnion.mpr ⟨i,hx,hyi⟩,rfl⟩

omit [MeasurableSingletonClass X] in
lemma Split.right {Z : Type*} [MeasurableSpace Z] (h : Split f)
    {g : X → Z} (hg : Split g) (hm : Measurable g) (hs : Function.Surjective g)
    {q : Z → Y} (he : f = q ∘ g) : Split q := by
  subst f
  obtain ⟨U,hU,hc⟩ := h.cover
  refine ⟨?_, (fun n => g '' U n), fun n => ⟨hg.image (hU n).1,?_⟩, ?_⟩
  · intro s hs'
    rw [← image_preimage_eq s hs, ← image_comp]
    exact h.image (hm hs')
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact congrArg g ((hU n).2 hx hy hxy)
  · rw [← image_iUnion,hc,image_univ,hs.range_eq]

end CountLift

namespace HaarProb
open CountLift QuotientGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]

omit [PolishSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma locally_inj : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn (mk (s := Γ)) U := by
  have h := Γ.isQuotientCoveringMap DiscreteTopology.isDiscrete
  exact h.isCoveringMap.isLocalHomeomorph.isLocallyInjective

lemma split_mk : Split (mk (s := Γ)) := by
  choose U ho hx hi using locally_inj Γ
  obtain ⟨g,hg⟩ := isLindelof_univ.indexed_countable_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  have hu := hg.antisymm (subset_univ _)
  refine ⟨fun s hs => ?_, fun n => U (g n), fun n => ⟨(ho _).measurableSet,hi _⟩, hu.symm⟩
  rw [← inter_univ s, hu, inter_iUnion,image_iUnion]
  exact MeasurableSet.iUnion fun n =>
    (hs.inter (ho _).measurableSet).image_of_continuousOn_injOn
      continuous_mk.continuousOn ((hi _).mono inter_subset_right)

lemma exists_transversal {s} (hs : MeasurableSet s) (hi : InjOn (mk (s := Γ)) s) :
    ∃ t, s ⊆ t ∧ MeasurableSet t ∧ BijOn (mk (s := Γ)) t univ :=
  transversal (split_mk Γ) continuous_mk.measurable mk_surjective hs hi

variable {Γ} {μ : Measure (G ⧸ Γ)}

variable [LocallyCompactSpace G]

lemma lift_haar (h : HaarProb Γ μ) : (CountLift.lift mk μ).IsHaarMeasure := by
  let ν := CountLift.lift mk μ
  have := h.1
  have := h.2
  have : SMulInvariantMeasure G G ν :=
    invariant G (split_mk Γ) (fun _ _ => rfl) μ
  have : ν.IsMulLeftInvariant := ⟨fun g => (measurePreserving_smul g ν).map_eq⟩
  have : IsLocallyFiniteMeasure ν := by
    constructor
    intro x
    obtain ⟨U,ho,hx,hi⟩ := locally_inj Γ x
    exact ⟨U,ho.mem_nhds hx,(patch (split_mk Γ) μ ho.measurableSet hi).trans_lt
      (measure_lt_top _ _)⟩
  have : NeZero ν := by
    obtain ⟨D,_,hm,hb⟩ := exists_transversal Γ .empty (injOn_empty _)
    have he : ν D = 1 := by
      unfold ν
      rw [patch (split_mk Γ) μ hm hb.injOn,hb.image_eq,measure_univ]
    exact ⟨fun h0 => by simp [h0] at he⟩
  exact (show ν.IsHaarMeasure from ⟨⟩)

lemma openPos (h : HaarProb Γ μ) : μ.IsOpenPosMeasure := by
  have := h.1
  have := h.2
  exact ⟨fun _ hU hn =>
    (measure_isOpen_pos_of_smulInvariant_of_ne_zero G (NeZero.ne μ) hU hn).ne'⟩

lemma unique {ν} (h : HaarProb Γ μ) (k : HaarProb Γ ν) : μ = ν := by
  have := h.lift_haar
  have := k.lift_haar
  have := h.1
  have := k.1
  have e := Measure.isMulLeftInvariant_eq_smul (CountLift.lift mk μ) (CountLift.lift mk ν)
  generalize Measure.haarScalarFactor (CountLift.lift mk μ) (CountLift.lift mk ν) = c at e
  obtain ⟨D,_,hm,hb⟩ := exists_transversal Γ .empty (injOn_empty _)
  have he (s) (hs : MeasurableSet s) : μ s = c • ν s := by
    have hp (ρ : Measure (G ⧸ Γ)) : CountLift.lift mk ρ (D ∩ mk ⁻¹' s) = ρ s := by
      rw [patch (split_mk Γ) ρ (hm.inter (continuous_mk.measurable hs))
        (hb.injOn.mono inter_subset_left), image_inter_preimage,hb.image_eq,univ_inter]
    rw [←hp μ,e,Measure.smul_apply,hp]
  have hc := he univ .univ
  have : c = 1 := by simpa [ENNReal.smul_def] using hc.symm
  ext s hs
  rw [he s hs, this, one_smul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [BorelSpace G]
  [DiscreteTopology Γ] [LocallyCompactSpace G] in
lemma normalize (ρ : Measure (G ⧸ Γ)) (hpos : ρ univ ≠ 0) (hfin : ρ univ ≠ ⊤)
    (hinv : SMulInvariantMeasure G _ ρ) : ∃ ν, HaarProb Γ ν := by
  refine ⟨(ρ univ)⁻¹ • ρ, ⟨?_⟩, ⟨fun g s hs => ?_⟩⟩
  · rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hpos hfin]
  · simp only [Measure.smul_apply, measure_preimage_smul]

omit [LocallyCompactSpace G] in
lemma finiteIndex (h : HaarProb Γ μ) {Δ : Subgroup G} [DiscreteTopology Δ]
    (hΔ : Δ ≤ Γ) (hfin : (Δ.subgroupOf Γ).FiniteIndex) :
    ∃ ν, HaarProb Δ ν := by
  have := h.1
  have := h.2
  let e := Subgroup.quotientEquivProdOfLE hΔ
  let q := Subgroup.quotientMapOfLE hΔ
  let y := (mk (1 : G) : G ⧸ Γ)
  have hh : Split q := (split_mk Γ).right (split_mk Δ)
    continuous_mk.measurable mk_surjective rfl
  have he (g : G) (x : G ⧸ Δ) : q (g • x) = g • q x := by
    obtain ⟨x,rfl⟩ := mk_surjective x
    rfl
  have hy := total G hh he y (MulAction.exists_smul_eq G y) μ

  refine normalize _ ?_ ?_ (invariant G hh he μ)
  · rw [hy]
    exact Measure.count_ne_zero ⟨mk (1:G),rfl⟩
  · rw [hy, ← lt_top_iff_ne_top, Measure.count_apply_lt_top]
    refine (((finite_singleton y).prod finite_univ).preimage e.injective.injOn).subset ?_
    intro x hx
    have : (e x).1 = q x := by
      obtain ⟨x,rfl⟩ := mk_surjective x
      rfl
    exact ⟨this.trans hx,trivial⟩

open scoped NNReal

def NoChar (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ χ : G →* ℝ≥0, Continuous χ → ∀ g, χ g = 1

lemma continuous_modular (ν : Measure G) [ν.IsHaarMeasure] :
    Continuous (Measure.modularCharacter (G := G)) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun g : G => (Measure.modularCharacterFun g : ℝ))
  obtain ⟨f,hf⟩ := exists_continuous_nonneg_pos (1:G)
  have he (g : G) :
      (Measure.modularCharacterFun g : ℝ) = (∫ x, f (x*g) ∂ν) / ∫ x, f x ∂ν := by
    rw [Measure.modularCharacterFun_eq_haarScalarFactor ν,
      Measure.haarScalarFactor_eq_integral_div_of_continuous_nonneg_pos _ _ hf,
      integral_map ((measurable_id'.mul_const g).aemeasurable) f.continuous.aestronglyMeasurable]
  simp_rw [he]
  refine Continuous.div_const (continuous_iff_continuousAt.mpr fun g => ?_) _
  obtain ⟨K,hK,hm⟩ := exists_compact_mem_nhds g
  refine (continuousOn_integral_of_compact_support
    ((show IsCompact (tsupport f) from hf.1).mul hK.inv)
    ?_ ?_).continuousAt hm
  · exact (f.continuous.comp (continuous_snd.mul continuous_fst)).continuousOn
  · intro p x hp hx
    by_contra h
    exact hx ⟨x*p, subset_tsupport _ h,p⁻¹,by simpa,mul_inv_cancel_right _ _⟩

lemma rightInvariant (h : NoChar G) (ν : Measure G) [ν.IsHaarMeasure] :
    ν.IsMulRightInvariant := by
  constructor
  intro g
  have he : Measure.modularCharacterFun g = 1 :=
    h Measure.modularCharacter (continuous_modular ν) g
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul,he,one_smul]

lemma normalization (h : HaarProb Γ μ) (hu : NoChar G) :
    ∃ ν : Measure G, ν.IsHaarMeasure ∧
      ∀ (x : G ⧸ Γ) {s : Set G}, MeasurableSet s → InjOn (fun g => g • x) s →
        μ ((fun g => g • x) '' s) = ν s := by
  let ν := CountLift.lift mk μ
  have := h.lift_haar
  have := rightInvariant hu ν
  refine ⟨ν,h.lift_haar, fun x s hs hi => ?_⟩
  obtain ⟨g,rfl⟩ := mk_surjective x
  let e := Homeomorph.mulRight g
  have hm : MeasurableSet (e '' s) := e.toMeasurableEquiv.measurableSet_image.mpr hs
  have hi' : InjOn (mk (s := Γ)) (e '' s) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    exact congrArg e (hi hx hy he)
  change μ ((mk ∘ e) '' s) = ν s
  rw [image_comp,←patch (split_mk Γ) μ hm hi']
  have hp : MeasurePreserving e ν ν := measurePreserving_mul_right ν g
  rw [← hp.measure_preimage hm.nullMeasurableSet,preimage_image_eq _ e.injective]

variable (Γ)

omit [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [BorelSpace G]
  [DiscreteTopology Γ] [LocallyCompactSpace G] in
private lemma transversal_fund {s} (hm : MeasurableSet s)
    (h : BijOn (mk (s := Γ)) s univ) (ν : Measure G) :
    IsFundamentalDomain Γ.op s ν := by
  refine IsFundamentalDomain.mk' hm.nullMeasurableSet (fun x => ?_)
  obtain ⟨y,hy,he⟩ := h.surjOn (mem_univ (mk x))
  let g : Γ.op := ⟨MulOpposite.op (x⁻¹*y), QuotientGroup.eq.mp he.symm⟩
  have hg : g • x = y := mul_inv_cancel_left x y
  refine ⟨g,(show g • x ∈ s by rwa [hg]),fun k hk => ?_⟩
  have hk' : (k • x : G) = g • x := by
    rw [hg]
    refine h.injOn hk hy ?_
    rw [he, eq_comm, QuotientGroup.eq]
    change x⁻¹ * (x * k.val.unop) ∈ Γ
    rw [inv_mul_cancel_left]
    exact k.property
  exact Subtype.ext (MulOpposite.unop_injective (mul_left_cancel hk'))

lemma exists_measure (hu : NoChar G) :
    ∃ μ : Measure (G ⧸ Γ), μ ≠ 0 ∧ SMulInvariantMeasure G _ μ ∧ IsLocallyFiniteMeasure μ := by
  let ν : Measure G := Measure.haar
  have := rightInvariant hu ν
  obtain ⟨U,hU,h1,hi⟩ := locally_inj Γ 1
  obtain ⟨V,hV,hV'⟩ := IsLocallyFiniteMeasure.finiteAtNhds (μ := ν) (1:G)
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds h1) hV)
  obtain ⟨D,hs,hm,hb⟩ := exists_transversal Γ ho.measurableSet
    (hi.mono (hW.trans inter_subset_left))
  let μ : Measure (G ⧸ Γ) := (ν.restrict D).map mk
  have hf := transversal_fund Γ hm hb ν
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have : Countable Γ.op :=
    Function.Injective.countable (f := fun x => (⟨x.val.unop,x.property⟩ : Γ))
      (fun _ _ h => Subtype.ext (MulOpposite.unop_injective (congrArg Subtype.val h)))
  have : QuotientMeasureEqMeasurePreimage ν μ :=
    hf.quotientMeasureEqMeasurePreimage_quotientMeasure
  have : HasFundamentalDomain Γ.op G ν := ⟨D,hf⟩
  have : SMulInvariantMeasure G _ μ :=
    QuotientMeasureEqMeasurePreimage.smulInvariantMeasure_quotient ν

  have hom : IsOpen ((mk (s := Γ)) '' W) := isOpenMap_coe _ ho
  have he : μ (mk '' W) = ν W := by
    unfold μ
    rw [Measure.map_apply continuous_mk.measurable hom.measurableSet,
      Measure.restrict_apply (continuous_mk.measurable hom.measurableSet)]
    congr 1
    ext x
    exact ⟨by rintro ⟨⟨y,hy,hxy⟩,hx⟩; rwa [←hb.injOn (hs hy) hx hxy],
      fun hx => ⟨⟨x,hx,rfl⟩,hs hx⟩⟩
  refine ⟨μ,fun hz => ?_, inferInstance, ⟨fun x => ?_⟩⟩
  · have := (ho.measure_pos ν ⟨_,hw⟩)
    simp [←he,hz] at this
  · obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G x (mk 1)
    refine ⟨(fun y => g • y) ⁻¹' (mk '' W),
      ((continuous_const_smul g).tendsto x) (hom.mem_nhds (by rw [hg]; exact ⟨_,hw,rfl⟩)), ?_⟩
    rw [measure_preimage_smul,he]
    exact lt_of_le_of_lt (measure_mono (hW.trans inter_subset_right)) hV'

end HaarProb

end OAI.NumberTheory.Transcendence.Exponential.Flow
