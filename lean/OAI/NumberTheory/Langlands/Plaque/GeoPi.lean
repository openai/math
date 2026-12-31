module

public import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Products of geometries

Charts and calibrated Haar volume are stable under finite products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Plaque.ChartLaw

open Set _root_.MeasureTheory _root_.Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [Nonempty X]
  {μ : Measure X} {ν : Measure Y} {f : X → Y} {I : Type} [Fintype I]

lemma restrict (c : ChartLaw μ ν f) {s : Set X} (hs : MeasurableSet s) (hi : InjOn f s) :
    MeasurePreserving f (μ.restrict s) (ν.restrict (f '' s)) := by
  refine ⟨c.continuous.measurable, ?_⟩
  ext t ht
  rw [Measure.map_apply c.continuous.measurable ht, Measure.restrict_apply ht,
    Measure.restrict_apply (ht.preimage c.continuous.measurable),
    ← c.eq ((ht.preimage c.continuous.measurable).inter hs) (hi.mono inter_subset_right)]
  congr 1
  ext y
  constructor
  · rintro ⟨x,⟨h,hx⟩,rfl⟩
    exact ⟨h,x,hx,rfl⟩
  · rintro ⟨h,x,hx,rfl⟩
    exact ⟨x,⟨h,hx⟩,rfl⟩

lemma pi [SecondCountableTopology Y] [SigmaFinite μ] [SigmaFinite ν] {f : I → X → Y}
    (c : ∀ i, ChartLaw μ ν (f i)) :
    ChartLaw (Measure.pi fun _ => μ) (Measure.pi fun _ => ν) (Pi.map f) := by
  have hc := Continuous.piMap (fun i => (c i).continuous)
  have ho := IsOpenMap.piMap (fun i => (c i).openMap) (Set.toFinite _)
  refine ⟨hc, ho, fun x => ?_⟩
  choose u hu hi he using fun i => (c i).law (x i)
  let B := univ.pi fun i => interior (u i)
  let B' := univ.pi fun i => f i '' interior (u i)
  have op : IsOpen B := isOpen_set_pi finite_univ fun _ _ => isOpen_interior
  have inj : InjOn (Pi.map f) B := fun _ h _ h' e => funext fun i =>
    hi i (interior_subset (h i trivial)) (interior_subset (h' i trivial)) (congrFun e i)
  refine ⟨B,op.mem_nhds (fun i _ => mem_interior_iff_mem_nhds.mpr (hu i)),inj,fun s sub hs => ?_⟩
  have mp : MeasurePreserving (Pi.map f) ((Measure.pi fun _ => μ).restrict B)
      ((Measure.pi fun _ => ν).restrict B') := by
    unfold B B'
    rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ fun i => (c i).restrict isOpen_interior.measurableSet
      ((hi i).mono interior_subset)
  have h : Pi.map f '' s ⊆ B' := by
    rintro _ ⟨y,hy,rfl⟩ i hi
    exact ⟨_,sub hy i hi,rfl⟩
  have hm := image_measurable_open hc ho op inj sub hs
  have e := mp.measure_preimage hm.nullMeasurableSet
  rwa [Measure.restrict_apply (hm.preimage mp.measurable), inj.preimage_image_inter sub,
    Measure.restrict_apply hm, inter_eq_left.mpr h, eq_comm] at e

omit [SecondCountableTopology X] [Nonempty X] [BorelSpace Y] in
lemma reindex {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (c : ChartLaw μ ν f) (e : Z ≃ₜ X) {m : Measure Z} (mp : MeasurePreserving e m μ) :
    ChartLaw m ν (f ∘ e) := by
  refine ⟨c.continuous.comp e.continuous, c.openMap.comp e.isOpenMap, fun x => ?_⟩
  obtain ⟨u,hu,hi,h⟩ := c.law (e x)
  refine ⟨_,e.continuous.continuousAt.preimage_mem_nhds hu,
    fun _ hy _ hz h => e.injective (hi hy hz h), fun s sub hs => ?_⟩
  have hm := e.toMeasurableEquiv.measurableEmbedding.measurableSet_image' hs
  change MeasurableSet (e '' s) at hm
  rw [image_comp, h _ (image_subset_iff.mpr sub) hm, ← mp.measure_preimage hm.nullMeasurableSet,
    preimage_image_eq s e.injective]

end OAI.NumberTheory.Langlands.Plaque.ChartLaw

open MeasureTheory Set Filter Topology MulOpposite
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.Plaque.Geo

open MeasureTheory.Langlands

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D]
variable [Group H] [TopologicalSpace H]
  {G : Geo J D H} {K : Subgroup J} (ok : G.OK)


set_option linter.unusedSectionVars false

/-- Interchange frames with families. -/
def frames (G : Geo J D H) (I : Type) [Fintype I] :
    (G.pi I).Frame ≃ₜ (I → G.Frame) where
  toFun z i := (z.1 i,z.2.1 i,(z.2.2 : I → G.V) i)
  invFun f := (fun i => (f i).1,fun i => (f i).2.1,(fun i => (f i).2.2 : I → G.V))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    change Continuous (fun z : (I → H) × (I → J) × (I → G.V) =>
      fun i => (z.1 i,z.2.1 i,z.2.2 i))
    fun_prop
  continuous_invFun := by
    change Continuous (fun f : I → H × J × G.V =>
      (fun i => (f i).1,fun i => (f i).2.1,fun i => (f i).2.2))
    fun_prop

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
include ok

lemma OK.frames_mp (I : Type) [Fintype I] :
    MeasurePreserving (G.frames I) (G.pi I).frameMass
      (Measure.pi fun _ => G.frameMass) := by
  let := ok.noise_prob; let := ok.isHaarMeasure; let := ok.vol_isHaarMeasure
  have m₁ := (measurePreserving_arrowProdEquivProdArrow J G.V I
    (fun _ => G.vol) (fun _ => G.noiseMass)).symm
  have m₂ := (measurePreserving_arrowProdEquivProdArrow H (J × G.V) I
    (fun _ => G.ν) (fun _ => G.vol.prod G.noiseMass)).symm
  have : SFinite (G.pi I).vol := inferInstanceAs (SFinite (Measure.pi fun _ : I ↦ G.vol))
  have : SFinite (G.pi I).noiseMass :=
    inferInstanceAs (SFinite (Measure.pi fun _ : I ↦ G.noiseMass))
  simp_rw [frameMass_eq_prod]
  exact m₂.comp ((MeasurePreserving.id _).prod m₁)

lemma OK.pi (I : Type) [Fintype I] :
    letI := piAction J D I
    (G.pi I).OK := by
  let := piAction J D I
  let := ok.countable; let := ok.borel; let := ok.t2
  let := ok.topGroup; let := ok.compact; let := ok.prob
  let := ok.isHaarMeasure; let := ok.vol_isHaarMeasure
  let := ok.isMulRightInvariant; let := ok.vol_isMulRightInvariant
  let := ok.noise_prob; let := ok.noise_haar
  have : SigmaFinite G.frameMass := by rw [frameMass_eq_prod]; infer_instance
  have : BorelSpace (G.pi I).V := inferInstanceAs (BorelSpace (I → G.V))
  have : SecondCountableTopology (G.pi I).V :=
    inferInstanceAs (SecondCountableTopology (I → G.V))
  have c (d) : ChartLaw (G.pi I).frameMass (G.pi I).μ ((G.pi I).view d) :=
    (ChartLaw.pi (fun i => ok.law (d i))).reindex _ (ok.frames_mp I)
  show (G.pi I).OK
  refine {
    topGroup := inferInstanceAs (IsTopologicalGroup (I → G.V))
    compact := inferInstanceAs (CompactSpace (I → G.V))
    t2 := inferInstanceAs (T2Space (I → G.V))
    countable := inferInstance
    borel := inferInstance
    prob := ?_
    haar := ?_
    ν_right := ?_
    vol_haar := ?_
    vol_right := ?_
    noise_prob := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : I => G.noiseMass))
    noise_haar := inferInstanceAs ((Measure.pi fun _ : I => G.noiseMass).IsHaarMeasure)
    shift_one d := funext fun i => ok.shift_one (d i)
    blur_one d := funext fun i => ok.blur_one (d i)
    act d f f' := funext fun i => ok.act (d i) (G.frames I f i) (G.frames I f' i)
    continuous := continuous_pi fun i => ok.continuous.comp
      (f := fun z : (I → D) × (G.pi I).Frame => (z.1 i, G.frames I z.2 i))
      (((continuous_apply i).comp continuous_fst).prodMk
       ((continuous_apply i).comp ((G.frames I).continuous.comp continuous_snd)))
    invariant f := measurePreserving_pi _ _ fun i => ok.invariant (G.frames I f i)
    openMap d := (c d).openMap
    chart d := ((c d).law 1).imp fun _ h => ⟨h.1,h.2.1⟩
    calibration d := fun {_} => (c d).eq
    free_offset := ?_
    free_compact := ?_
  }
  · dsimp only [Geo.pi]; infer_instance
  · dsimp only [Geo.pi]; infer_instance
  · intro a
    dsimp only [Geo.pi]
    rw [mapOrZero_eq_map (by fun_prop), map_mul_right_eq_self]
  · dsimp only [Geo.pi]; infer_instance
  · intro a
    dsimp only [Geo.pi]
    rw [mapOrZero_eq_map (by fun_prop), map_mul_right_eq_self]
  · intro d g v h
    change I → G.V at v
    have hv i := ok.free_offset (d i) (g i) (v i) (congrFun h i)
    exact ⟨funext fun i => (hv i).1, funext fun i => (hv i).2⟩
  · intro K hK d j hj v h
    change I → G.V at v
    exact funext fun i => ok.free_compact (K.map (Pi.evalMonoidHom _ i))
      (hK.image (continuous_apply i)) (d i) (j i) ⟨_,hj,rfl⟩ (v i) (congrFun h i)

end OAI.NumberTheory.Langlands.Plaque.Geo
