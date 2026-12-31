module

public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import Mathlib.Topology.Algebra.MulAction

/-!
# Borel framing for compact group actions, and factoring through observables
-/

@[expose] public section
noncomputable section

open MeasureTheory Set TopologicalSpace

namespace OAI.Probability.Langlands.GridSpectrum

/-- Borel choice for compact targets, canonical w.r.t. equality of fibers. -/
lemma select_closed {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MetrizableSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (R : Set (X × Y)) (h : IsClosed R) (hr : ∀ x, ∃ y, (x,y) ∈ R) :
    ∃ f : X → Y, Measurable f ∧ (∀ x, (x,f x) ∈ R) ∧
      ∀ x z, (∀ y, (x,y) ∈ R ↔ (z,y) ∈ R) → f x = f z := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let := metrizableSpaceMetric Y
  obtain ⟨g,cg,sg⟩ := exists_nat_bool_continuous_surjective_of_compact Y
  let p := g ∘ cantorSetHomeomorphNatToBool
  have cp : Continuous p := cg.comp cantorSetHomeomorphNatToBool.continuous
  have sp : Function.Surjective p := sg.comp cantorSetHomeomorphNatToBool.surjective
  have ex (x : X) : ∃ t : cantorSet, (x,p t) ∈ R ∧
      ∀ u : cantorSet, (x,p u) ∈ R → t.val ≤ u.val := by
    have c : IsCompact {t | (x,p t) ∈ R} :=
      (h.preimage (continuous_const.prodMk cp)).isCompact
    obtain ⟨y,hy⟩ := hr x
    obtain ⟨t,rfl⟩ := sp y
    obtain ⟨u,h₁,h₂⟩ := c.exists_isMinOn ⟨t,hy⟩ continuous_subtype_val.continuousOn
    exact ⟨u,h₁,fun _ hu ↦ h₂ hu⟩
  choose t ht least using ex
  have mt : Measurable (fun x ↦ (t x).val) := by
    refine measurable_of_Iic fun a ↦ ?_
    let K := {z : X × cantorSet | (z.1,p z.2) ∈ R ∧ z.2.val ≤ a}
    have c : IsClosed K := (h.preimage
      (continuous_fst.prodMk (cp.comp continuous_snd))).inter
        (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
    have e : (fun x ↦ (t x).val) ⁻¹' Iic a = Prod.fst '' K := by
      ext x
      constructor
      · exact fun hx ↦ ⟨(x,t x),⟨ht x,hx⟩,rfl⟩
      · rintro ⟨⟨x,u⟩,⟨hu,le⟩,rfl⟩
        exact (least x u hu).trans le
    rw [e]
    exact (isClosedMap_fst_of_compactSpace _ c).measurableSet
  exact ⟨p ∘ t, cp.measurable.comp mt.subtype_mk, ht,
    fun x z e ↦ congrArg p (Subtype.ext (le_antisymm
      (least x _ ((e _).mpr (ht z))) (least z _ ((e _).mp (ht x)))))⟩

lemma framing (G X : Type*)
    [Group G] [TopologicalSpace G] [MetrizableSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X] :
    ∃ f : X → G, Measurable f ∧ ∀ (g : G) x, f (g • x) • (g • x) = f x • x := by
  let K := {z : (X × X) × G | z.2 • z.1.1 = z.1.2}
  let R := Prod.fst '' K
  have e (x y) : (x,y) ∈ R ↔ ∃ g : G, g • x = y := by simp [R,K]
  have c : IsClosed K := isClosed_eq
    (continuous_snd.smul (continuous_fst.comp continuous_fst))
    (continuous_snd.comp continuous_fst)
  obtain ⟨p,mp,hp,ep⟩ := select_closed R (isClosedMap_fst_of_compactSpace _ c)
    (fun x ↦ ⟨x,(e ..).mpr ⟨1,one_smul G x⟩⟩)
  obtain ⟨u,mu,hu,-⟩ := select_closed
    ((fun z : R × G ↦ (z.1.val,z.2)) ⁻¹' K) (c.preimage (by fun_prop))
    (fun z ↦ (e ..).mp z.property)
  let j (x : X) : R := ⟨(x,p x),hp x⟩
  have v (x) : (u ∘ j) x • x = p x := hu (j x)
  refine ⟨u ∘ j, mu.comp (measurable_id.prodMk mp).subtype_mk, fun g x ↦ ?_⟩
  rw [v,v]
  apply ep; intro y
  rw [e,e]
  exact ⟨fun ⟨k,h⟩ ↦ ⟨k*g,by rwa [mul_smul]⟩,
    fun ⟨k,h⟩ ↦ ⟨k*g⁻¹,by rwa [mul_smul,inv_smul_smul]⟩⟩

/-- Factor one observation through another on a Borel set, via analytic separation. -/
lemma factor_on {X Y Z : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {s : Set X} (ms : MeasurableSet s)
    {f : X → Y} {g : X → Z} (mf : Measurable f) (mg : Measurable g)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y) :
    ∃ a : Y → Z, Measurable a ∧ ∀ x ∈ s, a (f x) = g x := by
  let := upgradeStandardBorel Y
  have meas : Measurable[MeasurableSpace.comap (s.domRestrict f) inferInstance] (s.domRestrict g) := by
    intro t mt
    have h₁ := (ms.inter (mg mt)).analyticSet_image mf
    have h₂ := (ms.inter (mg mt.compl)).analyticSet_image mf
    have dis : Disjoint (f '' (s ∩ g ⁻¹' t)) (f '' (s ∩ g ⁻¹' tᶜ)) := by
      rw [disjoint_left]
      rintro _ ⟨x,⟨xs,xt⟩,rfl⟩ ⟨y,⟨ys,yt⟩,e⟩
      apply yt
      rw [h y ys x xs e]
      exact xt
    obtain ⟨u,sub,du,mu⟩ := h₁.measurablySeparable h₂ dis
    refine ⟨u,mu,?_⟩
    ext x
    change f x ∈ u ↔ g x ∈ t
    refine ⟨fun hu ↦ ?_, fun ht ↦ sub ⟨_,⟨x.property,ht⟩,rfl⟩⟩
    by_contra hn
    exact disjoint_left.mp du.symm hu ⟨_,⟨x.property,hn⟩,rfl⟩
  obtain ⟨a,ma,e⟩ := meas.exists_eq_measurable_comp
  exact ⟨a,ma,fun x hx ↦ congrFun e.symm ⟨x,hx⟩⟩

end OAI.Probability.Langlands.GridSpectrum
