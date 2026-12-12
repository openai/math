module

public import OAI.NumberTheory.Transcendence.Arcs.T.Pair
public import Mathlib.Topology.Homotopy.Lifting

/-!
# The one-marked square torus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.T

open Set MeasureTheory Topology Filter Surface
open Curves (πpath)
open scoped unitInterval

namespace Square

variable {x y : X}

lemma oq : IsOpenQuotientMap proj := by
  have h : IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (h.prodMap h).comp Complex.equivRealProdCLM.toHomeomorph.isOpenQuotientMap

lemma qc : IsAddQuotientCoveringMap proj proj.ker := by
  have h := AddCircle.isCoveringMap_coe (p := (1:ℝ))
  apply oq.isQuotientMap.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro z hz
  have hl := h.isLocalHomeomorph.isLocallyInjective
  obtain ⟨u,hu,hx,hi⟩ := hl z.re
  obtain ⟨v,hv,hy,hj⟩ := hl z.im
  refine ⟨_, (hu.preimage Complex.continuous_re).inter (hv.preimage Complex.continuous_im),
    Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨⟨hx,hy⟩,hz⟩)⟩
  rintro w ⟨⟨hw,hw'⟩,hwz⟩
  have e : proj w = proj z := (show proj w = 0 from hwz).trans (show proj z = 0 from hz).symm
  exact Complex.ext (hi hw hx (congrArg Prod.fst e)) (hj hw' hy (congrArg Prod.snd e))

lemma cover : IsCoveringMap proj := qc.isCoveringMap

def sectionPt (x : X) : (proj ⁻¹' {x}) := ⟨_, (oq.surjective x).choose_spec⟩

def increment (p : πpath x y) : ℂ :=
  (cover.monodromy p (sectionPt x)).val - (sectionPt x).val

lemma increment_eq (p : πpath x y) (e : proj ⁻¹' {x}) :
    increment p = (cover.monodromy p e).val - e.val := by
  let b := sectionPt x
  let d : proj.ker := ⟨b.val - e.val, show proj _ = 0 by rw [map_sub,
    show proj b = x from b.prop, show proj e = x from e.prop, sub_self]⟩
  have h := qc.monodromy_toPermFiber (g := d) (γ := p) (e := e)
  have eb : (qc.toMultiplicative.toPermFiber x d) e = b :=
    Subtype.ext (sub_add_cancel b.val e.val)
  rw [eb] at h
  have eb' : (cover.monodromy p b).val = b.val - e.val + (cover.monodromy p e).val :=
    congrArg Subtype.val h
  unfold increment
  rw [eb']
  change _ - b.val = _
  abel

def cocycle : Cocycle X ℂ where
  ev := increment
  trans {x _ _} p q := by
    rw [increment_eq q (cover.monodromy p (sectionPt x))]
    unfold increment
    rw [cover.monodromy_trans_apply]; abel

lemma displacement (p : Path x y) (f : C(I, ℂ)) (h : ∀ t, proj (f t) = p t) :
    cocycle.ev (.mk p) = f 1 - f 0 := by
  rw [show cocycle.ev _ = increment (.mk p) from rfl,
    increment_eq _ ⟨f 0, (h 0).trans p.source⟩]
  congr 1
  exact congrFun ((cover.eq_liftPath_iff (γ := p.toContinuousMap) (h 0).symm).mpr
    ⟨f.continuous, funext h, rfl⟩).symm 1

lemma prim (e : OpenPartialHomeomorph X ℂ)
    (h : ∀ x ∈ e.source, proj (e x) = x) :
    Primitive cocycle e.source e := by
  intro x y p hp
  rw [displacement p ⟨e ∘ p, e.continuousOn.comp_continuous p.continuous
    (fun _ => hp (mem_range_self _))⟩ (fun _ => h _ (hp (mem_range_self _)))]
  simp

def raw : Raw profile where
  c := cocycle
  isForm x := by
    obtain ⟨z,rfl⟩ := oq.surjective x
    obtain ⟨e,hz,he⟩ := cover.isLocalHomeomorph z
    have hp := prim e.symm (fun y hy => by rw [he]; exact e.right_inv hy)
    refine ⟨e.symm.transHomeomorph (Homeomorph.subRight z), ?_, ?_, ?_⟩
    · rw [he]; exact e.map_source hz
    · change e.symm (proj z) - z = 0
      rw [he, e.left_inv hz, sub_self]
    · intro x y p h
      rw [hp p h]
      change _ = (_ - z) ^ 1 - (_ - z) ^ 1
      simp

lemma square : IsSquare raw := @displacement

lemma period (p : πpath x x) : proj (raw.c.ev p) = 0 :=
  (map_sub _ _ _).trans (sub_eq_zero.mpr ((show proj (cover.monodromy p _) = x from
    (cover.monodromy p (sectionPt x)).prop).trans
    (show proj (sectionPt x) = x from (sectionPt x).prop).symm))

variable {μ : Measure X}

lemma patch (hμ : raw.AreaMeasure μ) (e : OpenPartialHomeomorph ℂ X)
    (he : (proj : ℂ → X) = e) {s : Set ℂ} (hs : s ⊆ e.source) (h0 : ∀ z ∈ s, proj z ≠ 0) :
    μ (proj '' s) = volume s := by
  let f := e.symm.restr ({0}ᶜ)
  have hf : f.source = e.target ∩ {0}ᶜ := e.symm.restr_source' _ isOpen_compl_singleton
  have hp : Primitive raw.c f.source f :=
    prim f (fun x hx => by rw [hf] at hx; rw [he]; exact e.right_inv hx.1)
  have hsub : proj '' s ⊆ f.source := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hf]
    exact ⟨by rw [he]; exact e.map_source (hs hz), h0 z hz⟩
  rw [hμ.chart f (by rw [hf]; exact inter_subset_right) hp hsub, he]
  exact congrArg volume (e.symm_image_image_of_subset_source hs)

lemma volume_on (hμ : raw.AreaMeasure μ) {s : Set ℂ} (hm : MeasurableSet s)
    (hi : InjOn proj s) (h0 : ∀ z ∈ s, proj z ≠ 0) :
    μ (proj '' s) = volume s := by
  choose e hz he using cover.isLocalHomeomorph
  obtain ⟨Z,hZ,hc⟩ := TopologicalSpace.countable_cover_nhds
    (fun z => (e z).open_source.mem_nhds (hz z))
  have : Z.Nonempty := by
    obtain ⟨z,h,_⟩ := mem_iUnion₂.mp (hc.symm ▸ mem_univ (0 : ℂ))
    exact ⟨z,h⟩
  obtain ⟨z,rfl⟩ := hZ.exists_eq_range this
  rw [biUnion_range] at hc
  let t := disjointed (fun i => s ∩ (e (z i)).source)
  have ht : ⋃ i, t i = s := by rw [iUnion_disjointed, ← inter_iUnion, hc, inter_univ]
  have hs (i) : t i ⊆ s ∩ (e (z i)).source := disjointed_subset _ _
  have htm (i) : MeasurableSet (t i) :=
    MeasurableSet.disjointed (fun _ => hm.inter (e _).open_source.measurableSet) _
  rw [← ht, measure_iUnion (disjoint_disjointed _) htm, image_iUnion, measure_iUnion]
  · exact tsum_congr (fun i => patch hμ _ (he (z i)) ((hs i).trans inter_subset_right)
      (fun w hw => h0 w (hs i hw).1))
  · intro i j h
    have hd : Disjoint (t i) (t j) := disjoint_disjointed _ h
    apply disjoint_left.mpr
    rintro _ ⟨w,hw,rfl⟩ ⟨w',hw',eq⟩
    exact disjoint_left.mp hd hw (hi (hs _ hw').1 (hs _ hw).1 eq ▸ hw')
  · exact fun i => (htm i).image_of_continuousOn_injOn oq.continuous.continuousOn
      (hi.mono ((hs i).trans inter_subset_left))

lemma total (hμ : raw.AreaMeasure μ) : μ univ = 1 := by
  let D := Ico (0:ℝ) (0+1)
  let e := Complex.measurableEquivRealProd
  let s := e ⁻¹' (D ×ˢ D)
  have hm : MeasurableSet (D ×ˢ D) := measurableSet_Ico.prod measurableSet_Ico
  have hd : BijOn ((↑) : ℝ → UnitAddCircle) D univ := by
    let f := (AddCircle.equivIco (1:ℝ) 0).symm
    refine ⟨mapsTo_univ _ _, ?_, ?_⟩
    · intro x hx y hy h
      exact congrArg Subtype.val (f.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)
    · intro x _
      exact ⟨_, (f.symm x).prop, f.apply_symm_apply x⟩
  have hb : BijOn proj s univ := by
    have h := hd.prodMap hd
    rw [univ_prod_univ] at h
    exact h.comp e.toEquiv.bijective.bijOn_preimage
  have h0 : 0 ∈ s := by
    change (0:ℝ) ∈ D ∧ (0:ℝ) ∈ D
    simp [D]
  have hp := volume_on hμ ((hm.preimage e.measurable).diff (measurableSet_singleton 0))
    (hb.injOn.mono sdiff_subset)
    (fun z hz eq => hz.2 (hb.injOn hz.1 h0 (eq.trans (map_zero proj).symm)))
  rw [hb.injOn.image_sdiff, hb.image_eq, inter_eq_self_of_subset_right (singleton_subset_iff.mpr h0),
    image_singleton, map_zero, measure_sdiff_null (show μ {0} = 0 from hμ.marks),
    measure_sdiff_null (measure_singleton _)] at hp
  rw [hp, Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet]
  simp [D, Measure.volume_eq_prod, Real.volume_Ico]

abbrev B : Profiles := ⟨profile, ⟨raw⟩⟩

def start (P : Presentations) : (P.C B).Y := ⟨(P.realize B).q raw, by
  rw [(P.realize B).area, Raw.area, measureReal_def,
    total (((P.realize B).volume _ _).mpr rfl)]
  simp⟩

lemma gaussian (P : Presentations) (j) :
    ∃ m n : ℤ, (P.C B).p (start P) j = (m:ℂ) + (n:ℂ) * Complex.I := by
  obtain ⟨x,y,hx,hy,p,h⟩ := (P.realize B).frame.sample j
  obtain rfl : y = x := (show y = (0:X) from hy).trans (show x = (0:X) from hx).symm
  let z := raw.c.ev p
  have hz : (↑z.re,↑z.im) = (0 : X) := period p
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (congrArg Prod.fst hz)
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (congrArg Prod.snd hz)
  refine ⟨m,n,?_⟩
  change (P.C B).p ((P.realize B).q raw) j = _
  rw [(P.realize B).period, h]
  change z = _
  simpa [← hm, ← hn] using (Complex.re_add_im z).symm

end Square

end OAI.NumberTheory.Transcendence.Arcs.T
