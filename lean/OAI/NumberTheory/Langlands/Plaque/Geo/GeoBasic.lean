module

public import OAI.NumberTheory.Langlands.Plaque.ImageLaw
import OAI.NumberTheory.Langlands.Jordan.Subdivision

/-!
# The plaque algebra of a geometry

This file records elementary frame identities and the algebra of large and small plaques.
Also footprints and unambiguous reading.
-/

@[expose] public section
noncomputable section

open OAI.Topology.Langlands

open MeasureTheory Set Filter Topology MulOpposite
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.Plaque.Geo

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D]

variable {G : Geo J D H} {s t : Set D}

lemma Large.mem_blur (hs : G.Large s) (d : D) (v : G.V) :
    G.blur d v ∈ s ↔ d ∈ s :=
  Set.ext_iff.mp (hs.invariant v) d

lemma Large.empty : G.Large ∅ :=
  ⟨.empty, fun _ => rfl, .of_forall fun _ => rfl⟩

lemma Small.empty : G.Small ∅ :=
  ⟨.empty, by simp⟩

lemma Large.compl (hs : G.Large s) : G.Large sᶜ :=
  ⟨hs.1.compl, fun v => congrArg (·ᶜ) (hs.invariant v),
    hs.smooth.mono fun _ h => congrArg (·ᶜ) h⟩

lemma Large.union (hs : G.Large s) (ht : G.Large t) : G.Large (s ∪ t) := by
  refine ⟨hs.1.union ht.1, fun v => ?_, ?_⟩
  · rw [preimage_union, hs.invariant, ht.invariant]
  · filter_upwards [hs.smooth, ht.smooth] with _ g h
    rw [preimage_union, g, h]

lemma Small.union (hs : G.Small s) (ht : G.Small t) : G.Small (s ∪ t) :=
  ⟨hs.1.union ht.1, by rw [closure_union]; exact hs.2.union ht.2⟩

lemma Large.inter (hs : G.Large s) (ht : G.Large t) : G.Large (s ∩ t) := by
  simpa using (hs.compl.union ht.compl).compl

lemma Large.univ : G.Large univ := by
  simpa using (Large.empty (G := G)).compl

lemma Large.sdiff (hs : G.Large s) (ht : G.Large t) : G.Large (s \ t) :=
  hs.inter ht.compl

lemma Small.mono (hs : G.Small s) (ht : G.Large t) (h : t ⊆ s) : G.Small t :=
  ⟨ht, hs.2.of_isClosed_subset isClosed_closure (closure_mono h)⟩

lemma Small.inter (hs : G.Small s) (ht : G.Large t) : G.Small (s ∩ t) :=
  hs.mono (hs.1.inter ht) inter_subset_left

lemma Small.sdiff (hs : G.Small s) (ht : G.Large t) : G.Small (s \ t) :=
  hs.inter ht.compl

lemma Small.jordan (hs : G.Small s) : IsJordan G.μ s := ⟨hs.1.1, hs.2⟩

namespace OK

variable [Group H] [TopologicalSpace H]
variable (ok : G.OK)
include ok

lemma as_shift (d h) : G.view d (h,1,1) = G.shift d h := by simp [view, ok.blur_one]

lemma as_blur (d v) : G.view d (1,1,v) = G.blur d v := by simp [view, ok.shift_one]

lemma as_smul (d j) : G.view d (1,j,1) = op j • d := by
  simp [view, ok.shift_one, ok.blur_one]

lemma view_one (d) : G.view d 1 = d := (ok.as_shift d 1).trans (ok.shift_one d)

lemma shift_shift (d h h') : G.shift (G.shift d h) h' = G.shift d (h * h') := by
  simp [← ok.as_shift, ok.act]

lemma blur_blur (d v v') : G.blur (G.blur d v) v' = G.blur d (v * v') := by
  simp [← ok.as_blur, ok.act]

lemma blur_smul (d : D) (j : J) (v) : G.blur (op j • d) v = op j • G.blur d v := by
  simp [← ok.as_smul, ← ok.as_blur, ok.act]

lemma shift_smul (d : D) (j : J) (h) : G.shift (op j • d) h = op j • G.shift d h := by
  simp [← ok.as_smul, ← ok.as_shift, ok.act]

lemma blur_shift (d h v) : G.blur (G.shift d h) v = G.shift (G.blur d v) h := by
  simp [← ok.as_shift, ← ok.as_blur, ok.act]

lemma blur_equivalence : Equivalence G.Blur where
  refl d := ⟨1, ok.blur_one d⟩
  symm := by rintro _ _ ⟨v,rfl⟩; exact ⟨v⁻¹, by simp [ok.blur_blur, ok.blur_one]⟩
  trans := by rintro _ _ _ ⟨v,rfl⟩ ⟨w,rfl⟩; exact ⟨v*w, (ok.blur_blur ..).symm⟩

lemma continuous_view (d) : Continuous (G.view d) :=
  ok.continuous.comp (continuous_const.prodMk continuous_id)

lemma continuous_move (f) : Continuous (G.view · f) :=
  ok.continuous.comp (continuous_id.prodMk continuous_const)

def move (ok : G.OK) (f : G.Frame) : D ≃ₜ D where
  toFun d := G.view d f
  invFun d := G.view d f⁻¹
  left_inv d := by simp [ok.act, ok.view_one]
  right_inv d := by simp [ok.act, ok.view_one]
  continuous_toFun := ok.continuous_move _
  continuous_invFun := ok.continuous_move _

lemma continuous_shift : Continuous (Function.uncurry G.shift) := by
  change Continuous fun p : D × H => G.shift p.1 p.2
  simp_rw [← ok.as_shift]
  apply Continuous.comp (f := fun p : D × H => (p.1,p.2,1,1)) ok.continuous
  fun_prop

lemma continuous_smul : ContinuousSMul Jᵐᵒᵖ D := by
  constructor
  change Continuous fun p : Jᵐᵒᵖ × D => op p.1.unop • p.2
  simp_rw [← ok.as_smul]
  exact ok.continuous.comp (continuous_snd.prodMk (continuous_const.prodMk
    ((continuous_unop.comp continuous_fst).prodMk continuous_const)))

lemma smul_measure (j : J) : MeasurePreserving (op j • ·) G.μ G.μ := by
  simpa only [ok.as_smul] using ok.invariant (1,j,1)

variable [IsTopologicalGroup J]

lemma large_move (hs : G.Large s) (f) : G.Large ((G.view · f) ⁻¹' s) := by
  have ed (d) (j : J) : G.view (op j • d) f = op (f.2.1⁻¹ * j * f.2.1) • G.view d f := by
    rw [← ok.as_smul, ← ok.as_smul, ok.act, ok.act]
    congr 1
    ext <;> simp [mul_assoc]
  have eb (d v) : G.view (G.blur d v) f = G.blur (G.view d f) (f.2.2⁻¹ * v * f.2.2) := by
    rw [← ok.as_blur, ← ok.as_blur, ok.act, ok.act]
    congr 1
    ext <;> simp [mul_assoc]
  refine ⟨⟨hs.measurableSet.preimage (ok.invariant f).measurable, ?_⟩, ?_, ?_⟩
  · refine measure_mono_null ((ok.continuous_move f).frontier_preimage_subset _) ?_
    rw [(ok.invariant f).measure_preimage (NullMeasurableSet.of_null hs.null), hs.null]
  · intro v
    ext d
    simp only [mem_preimage, eb]
    exact hs.mem_blur ..
  · have t : Tendsto (fun j => f.2.1⁻¹ * j * f.2.1) (𝓝 1) (𝓝 1) := by
      simpa using (show Continuous (fun j => f.2.1⁻¹ * j * f.2.1) by fun_prop).tendsto (1:J)
    filter_upwards [t.eventually hs.smooth] with j hj
    ext d
    simp only [mem_preimage, ed]
    exact Set.ext_iff.mp hj _

lemma small_move (hs : G.Small s) (f) : G.Small ((G.view · f) ⁻¹' s) := by
  refine ⟨ok.large_move hs.1 f, ?_⟩
  exact ((ok.move f).isCompact_preimage.mpr hs.2).of_isClosed_subset isClosed_closure
    (closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage (ok.continuous_move f)))

lemma large_smul (hs : G.Large s) (j : J) : G.Large ((op j • ·) ⁻¹' s) := by
  simpa only [ok.as_smul] using ok.large_move hs (1,j,1)

lemma small_smul (hs : G.Small s) (j : J) : G.Small ((op j • ·) ⁻¹' s) := by
  simpa only [ok.as_smul] using ok.small_move hs (1,j,1)

lemma «matches» [Nonempty D] : G.Matches G.plaques := by
  let := ok.prob
  apply G.matches_plaques_of_exists
  exact ⟨{
    large := {s | G.Large s}
    small := {s | G.Small s}
    alg := ⟨Large.empty, fun _ => Large.compl, fun _ _ => Large.union⟩
    ring := ⟨Small.empty, fun _ _ => Small.union, fun _ _ h h' => Small.sdiff h h'.1⟩
    sub := fun _ h => h.1
    mono := fun h h' => Small.mono h' h
    trans := fun h => ok.large_smul h
    trans_small := fun h => ok.small_smul h
    smooth := fun h => Large.smooth h
    μ := G.μ.real
    nonneg := fun _ => measureReal_nonneg
    total := by simp
    add := fun _ h hd => measureReal_union hd h.1.1
    invariant := fun h j => (ok.smul_measure j).measureReal_preimage h.1.1.nullMeasurableSet
  }, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl⟩

end OK
end OAI.NumberTheory.Langlands.Plaque.Geo

/-!
# Tubes

A footprint swept along a compact open subgroup gives a small plaque. Its measure is
bounded by its area times the volume of the subgroup, with equality for unambiguous reading.
Pulling back any large plaque (stable under the subgroup) cuts a footprint along a mask.
-/

namespace OAI.NumberTheory.Langlands.Plaque.Geo

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D]
variable [Group H] [TopologicalSpace H]
  {G : Geo J D H} {K : Subgroup J} (ok : G.OK)


omit [Group H] [TopologicalSpace D] [TopologicalSpace J] in
lemma Foot.mem_tube (a : G.Foot) {x} :
    x ∈ a.tube K ↔ ∃ h ∈ a.mask, ∃ j ∈ K, ∃ v, G.view a.base (h,j,v) = x := by
  constructor
  · rintro ⟨⟨h,j,v⟩,⟨hh,hj,_⟩,rfl⟩
    exact ⟨_, hh, _, hj, _, rfl⟩
  · rintro ⟨h,hh,j,hj,v,rfl⟩
    exact ⟨_, ⟨hh,hj,trivial⟩, rfl⟩

namespace OK
include ok

lemma trace_subset (a : G.Foot) (K : Subgroup J) : a.trace ⊆ a.tube K := by
  rintro _ ⟨_,h,rfl⟩
  exact a.mem_tube.mpr ⟨_, h, _, K.one_mem, _, ok.as_shift ..⟩

lemma tube_act (a : G.Foot) (x) {j} (hj : j ∈ K) (v) :
    G.view x (1,j,v) ∈ a.tube K ↔ x ∈ a.tube K := by
  simp only [a.mem_tube]
  constructor
  · rintro ⟨h,hh,k,hk,w,e⟩
    refine ⟨_,hh,_,K.mul_mem hk (K.inv_mem hj),w*v⁻¹,?_⟩
    have e' := congrArg (G.view · (1,j⁻¹,v⁻¹)) e
    simpa [ok.act, ok.as_shift, ok.shift_one] using e'
  · rintro ⟨h,hh,k,hk,w,rfl⟩
    refine ⟨_,hh,_,K.mul_mem hk hj,w*v,?_⟩
    simp [ok.act]

lemma fixed_tube (a : G.Foot) (K : Subgroup J) : Plaques.Fixed K (a.tube K) := by
  intro j hj
  ext x
  simpa only [mem_preimage, ok.as_smul] using ok.tube_act a x hj 1

lemma tube_iff_blur (a : G.Foot) (x : D) :
    x ∈ a.tube K ↔ ∃ j ∈ K, ∃ y ∈ a.trace, G.Blur (op j • x) y := by
  constructor
  · rw [a.mem_tube]
    rintro ⟨h,hh,j,hj,v,rfl⟩
    refine ⟨_,K.inv_mem hj,_,⟨_,hh,rfl⟩,v⁻¹,?_⟩
    rw [← ok.as_smul]
    simp [ ← ok.as_blur, ← ok.as_shift, ok.act]
  · rintro ⟨j,hj,_,hy,v,rfl⟩
    rw [← ok.tube_act a x hj v]
    apply ok.trace_subset
    simpa [view, ok.shift_one]

lemma tube_open {a : G.Foot} (hK : IsOpen (K : Set J)) (ha : IsOpen (a.mask : Set H)) :
    IsOpen (a.tube K) :=
  ok.openMap _ _ (ha.prod (hK.prod isOpen_univ))

variable [IsTopologicalGroup J] [IsTopologicalGroup H]

lemma law (d) : ChartLaw G.frameMass G.μ (G.view d) := by
  let := ok.topGroup
  refine ⟨ok.continuous_view d, ok.openMap d, fun f => ?_⟩
  obtain ⟨u,hu,hi⟩ := ok.chart (G.view d f)
  have hw : (f⁻¹ * ·) ⁻¹' u ∈ 𝓝 f :=
    (continuous_const.mul continuous_id').continuousAt.preimage_mem_nhds (by simpa)
  have inj : InjOn (G.view d) ((f⁻¹ * ·) ⁻¹' u) := by
    intro x hx y hy e
    exact mul_left_cancel (hi hx hy (by simpa only [ok.act, mul_inv_cancel_left]))
  exact ⟨_, hw, inj, fun _ h hm => ok.calibration _ hm (inj.mono h)⟩

end OK

-- Common hypotheses here and in further geometry files; callers typically have all of them.
variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
set_option linter.unusedSectionVars false

namespace OK
include ok

lemma frame_box (K : Subgroup J) (s : Set H) :
    G.frameMass (s ×ˢ ((K : Set J) ×ˢ univ)) = G.ν s * G.vol K := by
  let := ok.noise_prob; let := ok.vol_isHaarMeasure; let := ok.isHaarMeasure
  simp [frameMass_eq_prod]

lemma tube_le (hK : IsCO K) (a : G.Foot) :
    G.μ.real (a.tube K) ≤ a.area * G.vol.real K := by
  let := ok.countable; let := ok.borel; let := ok.isHaarMeasure; let := ok.vol_isHaarMeasure
  have e := (ok.law a.base).le (a.mask.measurableSet.prod
    (hK.isOpen.measurableSet.prod MeasurableSet.univ))
  rw [ok.frame_box] at e
  have ne := ENNReal.mul_ne_top a.mask.finite
    (hK.isCompact.measure_lt_top (μ := G.vol)).ne
  simpa only [ENNReal.toReal_mul, Measure.real, Foot.tube, Foot.area] using ENNReal.toReal_mono ne e

lemma tube_eq (hK : IsCO K) {a : G.Foot} (ha : a.Reads K) :
    G.μ.real (a.tube K) = a.area * G.vol.real K := by
  have e := ok.calibration a.base
    (a.mask.measurableSet.prod (hK.isOpen.measurableSet.prod MeasurableSet.univ))
    (InjOn.mono (prod_mono subset_closure Subset.rfl) ha)
  rw [ok.frame_box] at e
  simpa only [ENNReal.toReal_mul, Measure.real, Foot.tube, Foot.area] using congrArg ENNReal.toReal e

lemma closure_tube (hK : IsCO K) (a : G.Foot) :
    closure (a.tube K) =
      G.view a.base '' (closure (a.mask : Set H) ×ˢ ((K : Set J) ×ˢ univ)) := by
  let := ok.compact
  apply Subset.antisymm
  · exact closure_minimal (image_mono (prod_mono subset_closure Subset.rfl))
      (((a.mask.isJordan.compact.prod (hK.isCompact.prod isCompact_univ)).image
      (ok.continuous_view _)).isClosed)
  · refine subset_trans (image_mono ?_) (image_closure_subset_closure_image
      (ok.continuous_view a.base))
    rw [closure_prod_eq]
    exact prod_mono Subset.rfl subset_closure

lemma small_tube (hK : IsCO K) (a : G.Foot) : G.Small (a.tube K) := by
  let := ok.countable; let := ok.borel; let := ok.compact
  refine ⟨⟨⟨?_,?_⟩, fun v => ?_, ?_⟩, ?_⟩
  · exact (ok.law _).measurable_image (a.mask.measurableSet.prod
      (hK.isOpen.measurableSet.prod MeasurableSet.univ))
  · have s : frontier (a.tube K) ⊆ G.view a.base ''
        (frontier (a.mask : Set H) ×ˢ ((K : Set J) ×ˢ univ)) := by
      rw [frontier, ok.closure_tube hK]
      rintro _ ⟨⟨⟨h,j,v⟩,⟨hh,hj⟩,rfl⟩, hn⟩
      refine ⟨_, ⟨⟨hh,fun hi => hn ?_⟩,hj⟩, rfl⟩
      exact interior_maximal (image_mono (Set.prod_mono interior_subset Subset.rfl))
        (ok.openMap _ _ (isOpen_interior.prod (hK.isOpen.prod isOpen_univ)))
        ⟨_,⟨hi,hj⟩,rfl⟩
    refine measure_mono_null s (nonpos_iff_eq_zero.mp ((ok.law _).le
      (isClosed_frontier.measurableSet.prod
      (hK.isOpen.measurableSet.prod MeasurableSet.univ)) |>.trans ?_))
    rw [ok.frame_box, a.mask.isJordan.null, zero_mul]
  · ext x
    simpa only [mem_preimage, ok.as_blur] using ok.tube_act a x K.one_mem v
  · filter_upwards [hK.mem_nhds] with j hj using ok.fixed_tube a K j hj
  · rw [ok.closure_tube hK]
    exact (a.mask.isJordan.compact.prod (hK.isCompact.prod isCompact_univ)).image
      (ok.continuous_view _)

lemma vol_pos (hK : IsCO K) : 0 < G.vol.real K := by
  let := ok.vol_isHaarMeasure
  exact ENNReal.toReal_pos (hK.isOpen.measure_pos _ ⟨_, K.one_mem⟩).ne'
    hK.isCompact.measure_lt_top.ne

lemma hit {s : Set D} (hs : G.Large s) (fix : Plaques.Fixed K s)
    (d h) {j} (hj : j ∈ K) (v) :
    G.view d (h,j,v) ∈ s ↔ G.shift d h ∈ s :=
  (hs.mem_blur ..).trans (Set.ext_iff.mp (fix j hj) _)

lemma regular_hit (hK : IsCO K) {s : Set D} (hs : G.Large s) (fix : Plaques.Fixed K s) (d) :
    RegularSet G.ν (G.shift d ⁻¹' s) := by
  let := ok.countable; let := ok.borel
  have hc (j v) : Continuous fun h => G.view d (h,j,v) :=
    (ok.continuous_view _).comp (continuous_id.prodMk continuous_const)
  refine ⟨hs.measurableSet.preimage (ok.continuous_shift.comp
    (continuous_const.prodMk continuous_id)).measurable, ?_⟩
  have sub : G.view d '' (frontier (G.shift d ⁻¹' s) ×ˢ ((K : Set J) ×ˢ univ)) ⊆
      frontier s := by
    rintro _ ⟨⟨h,j,v⟩,⟨hh,hj,_⟩,rfl⟩
    apply (hc j v).frontier_preimage_subset s
    rwa [show (fun h => G.view d (h,j,v)) ⁻¹' s = G.shift d ⁻¹' s from
      Set.ext fun _ => ok.hit hs fix _ _ hj _]
  have h0 := (ok.law d).null (isClosed_frontier.measurableSet.prod
    (hK.isOpen.measurableSet.prod MeasurableSet.univ))
    (measure_mono_null sub hs.null)
  rw [ok.frame_box, mul_eq_zero] at h0
  exact h0.resolve_right fun h => (ok.vol_pos hK).ne' (by simp [Measure.real,h])

lemma cut_tube (hK : IsCO K) {s : Set D} (hs : G.Large s) (fix : Plaques.Fixed K s)
    (a : G.Foot) :
    ∃ m : Jordan G.ν, m ≤ a.mask ∧
      (m : Set H) = (a.mask : Set H) ∩ G.shift a.base ⁻¹' s ∧
      (⟨a.base,m⟩ : G.Foot).tube K = a.tube K ∩ s := by
  exact ⟨⟨_, a.mask.isJordan.inter_reg (ok.regular_hit hK hs fix _)⟩, fun _ h => h.1, rfl, by
    ext x
    simp only [Foot.mem_tube, mem_inter_iff]
    constructor
    · rintro ⟨h,⟨hh,hh'⟩,j,hj,v,rfl⟩
      exact ⟨⟨_,hh,_,hj,_,rfl⟩, (ok.hit hs fix _ _ hj _).mpr hh'⟩
    · rintro ⟨⟨h,hh,j,hj,v,rfl⟩,hx⟩
      exact ⟨_,⟨hh,(ok.hit hs fix _ _ hj _).mp hx⟩,_,hj,_,rfl⟩⟩

end OK
end OAI.NumberTheory.Langlands.Plaque.Geo

/-!
# Uniform unambiguity

The nonidentity stabilizer locus in a geometry is closed. This means that an unambiguous
reading can be made robust, and yields charts of uniform size on any compact set.
-/

namespace OAI.NumberTheory.Langlands.Plaque.Geo

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D]
variable [Group H] [TopologicalSpace H]
  {G : Geo J D H} {K : Subgroup J} (ok : G.OK)


variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
set_option linter.unusedSectionVars false

lemma widen {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Set X} (hC : IsCompact C) {y : Y} {P : Set (X × Y × Y)} (ho : IsOpen P)
    (h : ∀ x ∈ C, (x,y,y) ∈ P) :
    ∃ U ∈ 𝓝 y, ∀ x ∈ C, ∀ a ∈ U, ∀ b ∈ U, (x,a,b) ∈ P := by
  obtain ⟨_,w,_,hw,hx,hy,hsub⟩ :=
    generalized_tube_lemma hC (isCompact_singleton (x := (y,y))) ho (by
      rintro ⟨x,v⟩ ⟨hx,hv⟩
      obtain rfl := mem_singleton_iff.mp hv
      exact h x hx)
  obtain ⟨u,hu,v,hv,h⟩ := mem_prod_iff.mp
    ((nhds_prod_eq (x := y) (y := y)) ▸ hw.mem_nhds (hy (mem_singleton _)))
  exact ⟨_, inter_mem hu hv, fun _ ha _ hb _ hc => hsub ⟨hx ha,h ⟨hb.1,hc.2⟩⟩⟩

namespace OK
include ok

/-- The locus of *nonidentity* isotropy is closed. -/
lemma closed_isotropy : IsClosed {z : D × G.Frame | G.view z.1 z.2 = z.1 ∧ z.2 ≠ 1} := by
  let := ok.topGroup
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨d,f⟩ h
  by_cases e : G.view d f = d
  · have : f = 1 := by by_contra hn; exact h ⟨e,hn⟩
    subst f
    obtain ⟨u,hu,inj⟩ := ok.chart d
    have sub : (fun z : G.Frame × G.Frame => z.1*z.2) ⁻¹' u ∈ (𝓝 1) ×ˢ (𝓝 1) := by
      rw [← nhds_prod_eq]
      exact continuous_mul.continuousAt.preimage_mem_nhds (by simpa)
    obtain ⟨a,ha,b,hb,hab⟩ := mem_prod_iff.mp sub
    have im : G.view d '' a ∈ 𝓝 d := by
      simpa [ok.view_one] using (ok.openMap d).image_mem_nhds ha
    refine mem_of_superset (prod_mem_nhds im hb) ?_
    rintro ⟨_,g⟩ ⟨⟨x,hx,rfl⟩,hg⟩ ⟨eg,hg'⟩
    exact hg' (mul_left_cancel (inj (hab (a := (x,g)) ⟨hx,hg⟩)
      (hab (a := (x,1)) ⟨hx,mem_of_mem_nhds hb⟩) (by simp only [← ok.act, ok.view_one]; exact eg)))
  · filter_upwards [(isClosed_eq ok.continuous continuous_fst).isOpen_compl.mem_nhds e]
      with p hp using fun h => hp h.1

/-- Pairs of compatible readings form an open relation. -/
lemma open_reads : IsOpen {z : D × G.Frame × G.Frame |
    G.view z.1 z.2.1 = G.view z.1 z.2.2 → z.2.1 = z.2.2} := by
  let := ok.topGroup
  convert ok.closed_isotropy.isOpen_compl.preimage
    (show Continuous (fun z : D × G.Frame × G.Frame => (z.1,z.2.1 * z.2.2⁻¹)) by fun_prop)
    using 1
  ext ⟨d,f,g⟩
  simp only [mem_ofPred, mem_preimage, mem_compl_iff, mul_inv_eq_one, not_and, not_not]
  refine imp_congr ?_ Iff.rfl
  constructor
  · intro h
    rw [← ok.act, h, ok.act, mul_inv_cancel, ok.view_one]
  · intro h
    simpa [ok.act] using congrArg (G.view · g) h

/-- Small enough windows in the offset group give unique charts. -/
lemma uniform_reads {K : Subgroup J} (hK : IsCompact (K : Set J)) {C : Set D}
    (hC : IsCompact C) :
    ∃ U ∈ 𝓝 (1:H), ∀ d ∈ C, InjOn (G.view d) (U ×ˢ ((K : Set J) ×ˢ univ)) := by
  let := ok.compact
  let T := (K : Set J) ×ˢ (univ : Set G.V)
  have hT : IsCompact T := hK.prod isCompact_univ
  let s : (D × (J × G.V) × J × G.V) × H × H → D × G.Frame × G.Frame :=
    fun z => (z.1.1,(z.2.1,z.1.2.1),z.2.2,z.1.2.2)
  obtain ⟨U,hU,h⟩ := widen (y := 1) (hC.prod (hT.prod hT))
    (ok.open_reads.preimage (show Continuous s by unfold s; fun_prop)) (by
      rintro ⟨d,⟨j,v⟩,k,w⟩ ⟨_,⟨hj,_⟩,hk,_⟩
      intro e
      change G.view d (1,j,v) = G.view d (1,k,w) at e
      have e' : G.view d (1,j*k⁻¹,v*w⁻¹) = d := by
        simpa [ok.act, ok.as_shift, ok.shift_one] using congrArg (G.view · (1,k⁻¹,w⁻¹)) e
      have hjk := ok.free_compact K hK d (j*k⁻¹) (K.mul_mem hj (K.inv_mem hk)) _ e'
      rw [hjk] at e'
      obtain rfl := mul_inv_eq_one.mp hjk
      obtain rfl := mul_inv_eq_one.mp (ok.free_offset _ _ _ e').2
      rfl)
  refine ⟨U,hU,fun d hd => ?_⟩
  rintro ⟨a,x⟩ ⟨ha,hx⟩ ⟨b,y⟩ ⟨hb,hy⟩
  exact h (d,x,y) ⟨hd,hx,hy⟩ a ha b hb

/-- Dually, choosing a small enough donor window allows arbitrary compact offset sets. -/
lemma uniform_reads_donor {B : Set H} (hB : IsCompact B) {C : Set D}
    (hC : IsCompact C) :
    ∃ U ∈ 𝓝 (1:J), ∀ d ∈ C, InjOn (G.view d) (B ×ˢ (U ×ˢ univ)) := by
  let := ok.compact
  let s : (D × (H × G.V) × H × G.V) × J × J → D × G.Frame × G.Frame :=
    fun z => (z.1.1,(z.1.2.1.1,z.2.1,z.1.2.1.2),z.1.2.2.1,z.2.2,z.1.2.2.2)
  have hT := hB.prod (show IsCompact (univ : Set G.V) from isCompact_univ)
  obtain ⟨U,hU,h⟩ := widen (y := 1) (hC.prod (hT.prod hT))
    (ok.open_reads.preimage (show Continuous s by unfold s; fun_prop)) (by
      rintro ⟨d,⟨a,v⟩,b,w⟩ _ e
      change G.view d (a,1,v) = G.view d (b,1,w) at e
      have e' : G.view d (a*b⁻¹,1,v*w⁻¹) = d := by
        simpa [ok.act, ok.as_shift, ok.shift_one] using congrArg (G.view · (b⁻¹,1,w⁻¹)) e
      have eq := ok.free_offset _ _ _ e'
      obtain rfl := mul_inv_eq_one.mp eq.1
      obtain rfl := mul_inv_eq_one.mp eq.2
      rfl)
  refine ⟨U,hU,fun d hd => ?_⟩
  rintro ⟨a,j,v⟩ ⟨ha,hj,_⟩ ⟨b,k,w⟩ ⟨hb,hk,_⟩
  exact h (d,(a,v),b,w) ⟨hd,⟨ha,trivial⟩,hb,trivial⟩ j hj k hk

lemma open_tiny (hK : IsCO K) (d : D) {U : Set H} (hU : U ∈ 𝓝 (1:H)) :
    ∃ m : Jordan G.ν, IsOpen (m : Set H) ∧ (1:H) ∈ m ∧
      closure (m : Set H) ⊆ U ∧ (⟨d,m⟩ : G.Foot).Reads K := by
  let := ok.isHaarMeasure
  obtain ⟨_,h,hi⟩ := ok.uniform_reads hK.isCompact (isCompact_singleton (x := d))
  obtain ⟨m,ho,h1,hcl⟩ := Jordan.exists_open G.ν (inter_mem hU h)
  exact ⟨_,ho,h1, hcl.trans inter_subset_left,
    (hi d rfl).mono (prod_mono (hcl.trans inter_subset_right) Subset.rfl)⟩

lemma nhds_reads (hK : IsCO K) (d : D) {U : Set H} (hU : U ∈ 𝓝 (1:H)) :
    ∃ m : Jordan G.ν, closure (m : Set H) ⊆ U ∧ (⟨d,m⟩ : G.Foot).Reads K ∧
      (⟨d,m⟩ : G.Foot).tube K ∈ 𝓝 d := by
  obtain ⟨m,ho,h1,hcl,hr⟩ := ok.open_tiny hK d hU
  exact ⟨_,hcl, hr, (ok.tube_open hK.isOpen ho).mem_nhds
    (ok.trace_subset _ _ ⟨_,h1,ok.shift_one d⟩)⟩

lemma widen_reads (hK : IsCO K) {a : G.Foot} (ha : a.Reads K) :
    ∃ m : Jordan G.ν, IsOpen (m : Set H) ∧ closure (a.mask : Set H) ⊆ m ∧
      (⟨a.base,m⟩ : G.Foot).Reads K := by
  let := ok.compact; let := ok.topGroup; let := ok.isHaarMeasure
  have hc := a.mask.isJordan.compact.prod
    (hK.isCompact.prod (isCompact_univ (X := G.V)))
  obtain ⟨U,V,hU,hV,hu,hv,h⟩ := generalized_tube_lemma hc hc
    (ok.open_reads.preimage (continuous_const (y := a.base) |>.prodMk continuous_id'))
    (fun _ ⟨hx,hy⟩ => ha hx hy)
  obtain ⟨W,Z,hW,_,hw,hz,h'⟩ := generalized_tube_lemma a.mask.isJordan.compact
    (hK.isCompact.prod isCompact_univ) (hU.inter hV) (subset_inter hu hv)
  obtain ⟨m,ho,hm,hcl⟩ := Jordan.exists_between G.ν a.mask.isJordan.compact hW hw
  have sub := (Set.prod_mono hcl hz).trans h'
  exact ⟨m,ho,hm,fun f hf g hg => h (a := (f,g)) ⟨(sub hf).1,(sub hg).2⟩⟩

end OK
end OAI.NumberTheory.Langlands.Plaque.Geo
