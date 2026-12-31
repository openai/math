module

public import OAI.NumberTheory.Langlands.LieAlg.LieHaar
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Area formula

For left Haar measure and countably piecewise smooth maps of a matrix Lie group to
itself, via exponential coordinates. Application: Weyl integration.
-/

noncomputable section

open Function Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace OAI.NumberTheory.Langlands

section Area

variable {G : Type*} [MeasurableSpace G]

/-- A change of variables formula on all measurable subsets. -/
@[expose] public def AreaOn (μ : Measure G) (f : G → G) (j : G → ℝ≥0∞) (s : Set G) : Prop :=
  ∀ t ⊆ s, MeasurableSet t →
    AEMeasurable (fun y ↦ count (t ∩ f ⁻¹' {y})) μ ∧
    ∫⁻ x in t, j x ∂μ = ∫⁻ y, count (t ∩ f ⁻¹' {y}) ∂μ

namespace AreaOn

variable {μ : Measure G} {f : G → G} {j : G → ℝ≥0∞} {s : Set G}

public lemma ae_all (h : AreaOn μ f j Set.univ) {P : G → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ y ∂μ, ∀ x, f x = y → P x := by
  obtain ⟨t, ht, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  obtain ⟨a, b⟩ := h _ (Set.subset_univ t) hm
  have e := (lintegral_eq_zero_iff' a).mp (by rw [← b, restrict_eq_zero.mpr hz]; simp)
  filter_upwards [e] with y hy x hx
  by_contra hn
  have hne : (t ∩ f ⁻¹' {y}).Nonempty := ⟨x, ht hn, hx⟩
  exact count_ne_zero_iff.mpr hne hy

private lemma cover_nat [MeasurableSingletonClass G] (hf : Measurable f)
    {u : ℕ → Set G} (hs : s ⊆ ⋃ i, u i)
    (hm : ∀ i, MeasurableSet (u i)) (h : ∀ i, AreaOn μ f j (u i)) :
    AreaOn μ f j s := by
  intro t hts ht
  let v := disjointed (fun i ↦ u i ∩ t)
  have hv i : MeasurableSet (v i) := MeasurableSet.disjointed (fun k ↦ (hm k).inter ht) i
  have hd : Pairwise (Disjoint on v) := disjoint_disjointed _
  have he : ⋃ i, v i = t := by
    unfold v
    rw [iUnion_disjointed, ← Set.iUnion_inter, Set.inter_eq_self_of_subset_right (hts.trans hs)]
  have hi i := h i (v i) ((disjointed_subset (fun k ↦ u k ∩ t) i).trans Set.inter_subset_left) (hv i)
  have sum y : count (t ∩ f ⁻¹' {y}) = ∑' i, count (v i ∩ f ⁻¹' {y}) := by
    rw [← he, Set.iUnion_inter]
    exact measure_iUnion
      (fun _ _ ne ↦ (hd ne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun i ↦ (hv i).inter ((measurableSet_singleton y).preimage hf))
  simp_rw [sum]
  refine ⟨.tsum (fun i ↦ (hi i).1), ?_⟩
  rw [← he, lintegral_iUnion hv hd, lintegral_tsum (fun i ↦ (hi i).1)]
  exact tsum_congr fun i ↦ (hi i).2

private lemma of_singular (hj : ∀ x ∈ s, j x = 0) (hz : μ (f '' s) = 0) :
    AreaOn μ f j s := by
  intro t hts ht
  have hn : ∀ᵐ y ∂μ, y ∉ f '' s := by simpa [ae_iff]
  have h : (fun y ↦ count (t ∩ f ⁻¹' {y})) =ᵐ[μ] fun _ ↦ 0 := by
    filter_upwards [hn] with y hy
    exact count_eq_zero_iff.mpr (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hy ⟨_, hts hx.1, hx.2⟩)
  refine ⟨aemeasurable_const.congr h.symm, ?_⟩
  have e : j =ᵐ[μ.restrict t] fun _ ↦ 0 := by
    filter_upwards [ae_restrict_mem ht] with x hx
    exact hj _ (hts hx)
  rw [lintegral_congr_ae h, lintegral_congr_ae e]
  simp

public lemma cover [MeasurableSingletonClass G] (hf : Measurable f)
    {ι : Type*} [Countable ι] {u : ι → Set G} (hs : s ⊆ ⋃ i, u i)
    (hm : ∀ i, MeasurableSet (u i)) (h : ∀ i, AreaOn μ f j (u i)) :
    AreaOn μ f j s := by
  cases isEmpty_or_nonempty ι
  · have e : s = ∅ := by simpa using hs
    rw [e]
    exact of_singular (by simp) (by simp)
  obtain ⟨g, hg⟩ := exists_surjective_nat ι
  rw [← hg.iUnion_comp u] at hs
  exact cover_nat hf hs (fun _ ↦ hm _) (fun _ ↦ h _)

public lemma map_eq (hf : Measurable f) (h : AreaOn μ f j Set.univ)
    {c : ℝ≥0∞} (hc : ∀ᵐ y ∂μ, count (f ⁻¹' {y}) = c) :
    (μ.withDensity j).map f = c • μ := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hs.preimage hf),
    (h _ (Set.subset_univ _) (hs.preimage hf)).2, Measure.smul_apply, smul_eq_mul,
    ← setLIntegral_const, ← lintegral_indicator hs]
  apply lintegral_congr_ae
  filter_upwards [hc] with y hy
  rw [← Set.preimage_inter]
  by_cases h : y ∈ s
  · rwa [Set.indicator_of_mem h, Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h)]
  · rw [Set.indicator_of_notMem h, Set.inter_singleton_eq_empty.mpr h]
    simp

variable [MeasurableSingletonClass G]

private lemma count_eq (y) {t : Set G} (hi : t.InjOn f) :
    count (t ∩ f ⁻¹' {y}) = (f '' t).indicator (fun _ ↦ 1) y := by
  by_cases h : y ∈ f '' t
  · rw [Set.indicator_of_mem h]
    obtain ⟨x, hx, rfl⟩ := h
    rw [show t ∩ f ⁻¹' {f x} = {x} from Set.Subset.antisymm
      (fun _ hp ↦ hi hp.1 hx hp.2) (Set.singleton_subset_iff.mpr ⟨hx, rfl⟩), count_singleton]
  rw [Set.indicator_of_notMem h]
  exact count_eq_zero_iff.mpr (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h ⟨_, hx.1, hx.2⟩)

private lemma of_inj (hi : s.InjOn f)
    (h : ∀ t ⊆ s, MeasurableSet t → MeasurableSet (f '' t) ∧ μ (f '' t) = ∫⁻ x in t, j x ∂μ) :
    AreaOn μ f j s := by
  intro t hts ht
  obtain ⟨hm, he⟩ := h _ hts ht
  simp_rw [count_eq _ (hi.mono hts)]
  exact ⟨(measurable_const.indicator hm).aemeasurable, by simp [lintegral_indicator hm, he]⟩

open TopologicalSpace

variable [TopologicalSpace G] [SecondCountableTopology G] [OpensMeasurableSpace G]

private lemma of_local (hf : Measurable f) (hs : MeasurableSet s)
    (h : ∀ x ∈ s, ∃ u, IsOpen u ∧ x ∈ u ∧ AreaOn μ f j (s ∩ u)) :
    AreaOn μ f j s := by
  choose u ho hx hu using show ∀ x : s, ∃ u, IsOpen u ∧ x.val ∈ u ∧ AreaOn μ f j (s ∩ u)
    from fun x ↦ h x x.2
  obtain ⟨r, hc, he⟩ := isOpen_iUnion_countable u ho
  have := hc.to_subtype
  refine cover hf (u := fun i : r ↦ s ∩ u i) ?_
    (fun i ↦ hs.inter (ho i).measurableSet) (fun i ↦ hu i)
  rw [← Set.inter_iUnion, Set.iUnion_subtype, he]
  exact fun x hx' ↦ ⟨hx', Set.mem_iUnion.mpr ⟨⟨x, hx'⟩, hx _⟩⟩

end AreaOn

end Area

namespace LieAlg

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Strict differentiability in left-translated exponential coordinates.
We allow any local expression for the output, to save manipulating logarithms. -/
@[expose] public def HasLeftDeriv (F : G → G) (g : G) (L : LieAlg G →L[ℝ] LieAlg G) : Prop :=
  ∃ u : LieAlg G → LieAlg G, u 0 = 0 ∧ HasStrictFDerivAt u L 0 ∧
    ∀ᶠ z in 𝓝 0, F (g * exp z) = F g * exp (u z)

/-- Having given absolute Jacobian. -/
@[expose] public def HasJac (F : G → G) (g : G) (d : ℝ≥0∞) : Prop :=
  ∃ L, HasLeftDeriv F g L ∧ ENNReal.ofReal |L.det| = d

private def frame (a : G) (z : LieAlg G) := a * exp z

variable [IsMatrixLie G]

private lemma cont_frame (a : G) : Continuous (frame a) :=
  continuous_const.mul continuous_exp

private lemma nhds_frame (a : G) : 𝓝 a = Filter.map (frame a) (𝓝 0) := by
  change _ = Filter.map ((a * ·) ∘ exp) _
  rw [← Filter.map_map, map_nhds_exp]
  simp

public lemma HasLeftDeriv.continuousAt {F : G → G} {g L} (h : HasLeftDeriv F g L) :
    ContinuousAt F g := by
  obtain ⟨u, hu0, hd, e⟩ := h
  rw [ContinuousAt, nhds_frame, tendsto_map'_iff]
  have ht : Tendsto (frame (F g) ∘ u) (𝓝 0) (𝓝 (F g)) := by
    simpa [hu0, frame] using ((cont_frame (F g)).tendsto _).comp hd.continuousAt
  exact ht.congr' (e.mono fun _ h ↦ h.symm)

public lemma HasJac.continuousAt {F : G → G} {g d} (h : HasJac F g d) :
    ContinuousAt F g :=
  h.choose_spec.1.continuousAt

private lemma HasJac.local_inj {F : G → G} {g d} (h : HasJac F g d) (hne : d ≠ 0) :
    ∃ v ∈ 𝓝 g, v.InjOn F := by
  obtain ⟨L, ⟨u, hu, hd, e⟩, rfl⟩ := h
  have : L.det ≠ 0 := fun eq ↦ hne (by simp [eq])
  let E := (L.toLinearMap.equivOfDetNeZero this).toContinuousLinearEquiv
  have hd' : HasStrictFDerivAt u (E : _ →L[ℝ] _) 0 := hd
  let k := hd'.toOpenPartialHomeomorph u
  let s := {z | F (g * exp z) = F g * exp (u z) ∧ log (exp (u z)) = u z ∧ z ∈ k.source}
  have hs : s ∈ 𝓝 0 := e.and
    ((hd.continuousAt.eventually (by rw [hu]; exact eventually_log_exp)).and
      (k.open_source.mem_nhds hd'.mem_toOpenPartialHomeomorph_source))
  refine ⟨frame g '' s, by rw [nhds_frame]; exact image_mem_map hs, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
  congr 1
  apply k.injOn hx.2.2 hy.2.2
  have hxy : exp (u x) = exp (u y) :=
    mul_left_cancel (hx.1.symm.trans (he.trans hy.1))
  exact hx.2.1.symm.trans ((congrArg log hxy).trans hy.2.1)

namespace ExpDomain

variable {U : Set (LieAlg G)} (H : ExpDomain U)
include H

private lemma frame_mem (a : G) : frame a '' U ∈ 𝓝 a := by
  rw [nhds_frame]
  exact image_mem_map (H.isOpen.mem_nhds H.zero_mem)

omit [IsMatrixLie G] in
private lemma frame_inj (a : G) : U.InjOn (frame a) :=
  fun _ hx _ hy he ↦ H.left.injOn hx hy (mul_left_cancel he)

omit H in
private def chartMap (F : G → G) (a b : G) (x : LieAlg G) :=
  log (b⁻¹ * F (frame a x))

omit [IsMatrixLie G] in
private lemma chartMap_spec {F : G → G} {a b x}
    (hy : F (frame a x) ∈ frame b '' U) :
    chartMap F a b x ∈ U ∧ frame b (chartMap F a b x) = F (frame a x) := by
  obtain ⟨y, hy, e⟩ := hy
  rw [show chartMap F a b x = y by
    unfold chartMap; rw [← e, frame, inv_mul_cancel_left, H.left hy]]
  exact ⟨hy, e⟩

omit H in
private abbrev jac (x : LieAlg G) := ENNReal.ofReal (expJac x)

/-- Coordinate derivative and the relation of its Jacobian to the intrinsic one. -/
private lemma chart_deriv {F : G → G} {a b x d}
    (hx : x ∈ U) (hy : F (frame a x) ∈ frame b '' U)
    (h : HasJac F (frame a x) d) :
    let r := chartMap F a b
    HasFDerivAt r (fderiv ℝ r x) x ∧
      ENNReal.ofReal |(fderiv ℝ r x).det| * jac (r x) = jac x * d := by
  obtain ⟨L, ⟨u, hu, hd, he⟩, rfl⟩ := h
  intro r
  let z := fun x' ↦ log ((exp x)⁻¹ * exp x')
  let g := b⁻¹ * F (frame a x)
  let k := fun w ↦ log (g * exp w)
  have hg : g * exp 0 ∈ exp '' U := by
    obtain ⟨y, hy, e⟩ := hy
    exact ⟨y, hy, by unfold g; rw [← e]; simp [frame]⟩
  let M := fderiv ℝ k 0
  have hk : HasFDerivAt k M 0 := (H.transition hg).1.hasFDerivAt
  have hz : HasFDerivAt z (dexp x) x := hasFDerivAt_exp_left x
  have zx : z x = 0 := by simp [z]
  have hk' : HasFDerivAt (k ∘ u) (M.comp L) (z x) := by
    rw [zx]
    exact HasFDerivAt.comp _ (by rw [hu]; exact hk) hd.hasFDerivAt
  have dr : HasFDerivAt r ((M.comp L).comp (dexp x)) x := by
    apply (hk'.comp x hz).congr_of_eventuallyEq
    have ht := ((continuous_const (y := (exp x)⁻¹)).mul continuous_exp).tendsto x
    simp only [Pi.mul_def, inv_mul_cancel] at ht
    filter_upwards [ht.eventually eventually_exp_log,
      (show Tendsto z (𝓝 x) (𝓝 0) by rw [← zx]; exact hz.continuousAt).eventually he] with x' e1 e2
    have e : frame a x' = frame a x * exp (z x') := by
      simp [frame, z, e1, mul_assoc]
    change log (b⁻¹ * F (frame a x')) = _
    rw [e, e2, ← mul_assoc]
    rfl
  rw [dr.fderiv]
  refine ⟨dr, ?_⟩
  have dz : (dexp (r x)).comp M = 1 := by
    have : dexp 0 = (dexp (k 0)).comp M := (H.transition hg).2
    have k0 : k 0 = r x := by unfold k; rw [exp_zero, mul_one]; rfl
    rwa [eq_comm, ← dexp_zero, ← k0]
  have e : (dexp (r x)).comp ((M.comp L).comp (dexp x)) = L.comp (dexp x) := by
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, dz]
    rfl
  have det_comp (p q : LieAlg G →L[ℝ] LieAlg G) :
      (p.comp q).det = p.det * q.det := LinearMap.det_comp _ _
  unfold jac
  rw [← abs_of_pos (H.pos (H.chartMap_spec hy).1), ← abs_of_pos (H.pos hx),
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
    ← abs_mul, ← abs_mul]
  unfold expJac
  rw [mul_comm, ← det_comp, e, det_comp, mul_comm]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

private lemma frame_haar : ∃ c : ℝ≥0∞, ∀ (a : G) (t : Set (LieAlg G)), t ⊆ U →
    MeasurableSet t → μ (frame a '' t) = c * ∫⁻ x in t, jac x := by
  obtain ⟨c, -, h⟩ := H.haar μ
  refine ⟨ENNReal.ofReal c, fun a t ht hm ↦ ?_⟩
  have hi := H.left.injOn
  have hs := hm.image_of_measurable_injOn continuous_exp.measurable (hi.mono ht)
  have e : (a * ·) ⁻¹' (frame a '' t) = exp '' t := by
    ext y
    simp [frame]
  have r : exp ⁻¹' (exp '' t) ∩ U = t := by
    refine Set.Subset.antisymm ?_ (Set.subset_inter (Set.subset_preimage_image ..) ht)
    rintro x ⟨⟨y, hy, e⟩, hx⟩
    exact hi (ht hy) hx e ▸ hy
  rw [← measure_preimage_mul μ a, e, h _ hs (Set.image_mono ht), r]

private lemma frame_integral : ∃ c : ℝ≥0∞, ∀ (a : G) (t : Set (LieAlg G)), t ⊆ U →
    MeasurableSet t → ∀ j : G → ℝ≥0∞, Measurable j →
    ∫⁻ g in frame a '' t, j g ∂μ = c * ∫⁻ x in t, jac x * j (frame a x) := by
  obtain ⟨c, h⟩ := H.frame_haar μ
  refine ⟨c, fun a t ht hm j hj ↦ ?_⟩
  have ha := (cont_frame a).measurable
  have e : μ.restrict (frame a '' t) =
      c • Measure.map (frame a) ((volume.restrict t).withDensity jac) := by
    ext s hs
    rw [restrict_apply hs, Measure.smul_apply, smul_eq_mul, Measure.map_apply ha hs,
      withDensity_apply _ (ha hs), restrict_restrict (ha hs), Set.inter_comm,
      ← Set.image_inter_preimage, Set.inter_comm, h _ _ (Set.inter_subset_right.trans ht)
      ((ha hs).inter hm)]
  have hd : AEMeasurable jac (volume.restrict t) :=
    ((H.smooth.continuousOn.mono ht).aemeasurable hm).ennreal_ofReal
  rw [e, lintegral_smul_measure, smul_eq_mul, lintegral_map hj ha]
  exact congrArg (c * ·) (lintegral_withDensity_eq_lintegral_mul₀ hd (hj.comp ha).aemeasurable)

private lemma frame_null {t : Set (LieAlg G)} (a : G) (ht : t ⊆ U)
    (hz : volume t = 0) : μ (frame a '' t) = 0 := by
  obtain ⟨v, hs, hm, hz⟩ := exists_measurable_superset_of_null hz
  refine measure_mono_null (Set.image_mono (Set.subset_inter hs ht)) ?_
  obtain ⟨c, h⟩ := H.frame_haar μ
  rw [h _ _ Set.inter_subset_right (hm.inter H.isOpen.measurableSet),
    restrict_eq_zero.mpr (measure_mono_null Set.inter_subset_left hz)]
  simp

private lemma patch {f F : G → G} {j : G → ℝ≥0∞} (hj : Measurable j)
    {a b : G} {s : Set G} (hs : MeasurableSet s) (hx : s ⊆ frame a '' U)
    (hy : Set.MapsTo F s (frame b '' U)) (e : Set.EqOn F f s)
    (h : ∀ g ∈ s, HasJac F g (j g)) :
    ((∀ g ∈ s, j g = 0) → μ (f '' s) = 0) ∧
    (s.InjOn f → MeasurableSet (f '' s) ∧ μ (f '' s) = ∫⁻ g in s, j g ∂μ) := by
  let r := chartMap F a b
  let t := U ∩ frame a ⁻¹' s
  have ht : MeasurableSet t := H.isOpen.measurableSet.inter (hs.preimage (cont_frame a).measurable)
  have er {x} (hx : x ∈ t) : r x ∈ U ∧ frame b (r x) = f (frame a x) := by
    rw [← e hx.2]
    exact H.chartMap_spec (hy hx.2)
  have ru : r '' t ⊆ U := by rintro _ ⟨x, hx, rfl⟩; exact (er hx).1
  have hd {x} (hx : x ∈ t) := H.chart_deriv hx.1 (hy hx.2) (h _ hx.2)
  have d (x) (hx : x ∈ t) : HasFDerivWithinAt r (fderiv ℝ r x) t x :=
    (hd hx).1.hasFDerivWithinAt
  have im : frame a '' t = s :=
    (Set.image_inter_preimage ..).trans (Set.inter_eq_self_of_subset_right hx)
  have im' : frame b '' (r '' t) = f '' s := by
    rw [← im, ← Set.image_comp, ← Set.image_comp]
    exact Set.image_congr (fun _ hx ↦ (er hx).2)
  rw [← im']
  constructor
  · intro hz
    apply H.frame_null μ b ru
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume d
    intro x hx
    have ne : jac (r x) ≠ 0 := (ENNReal.ofReal_pos.mpr (H.pos (er hx).1)).ne'
    have dj := (hd hx).2
    rw [hz _ hx.2, mul_zero] at dj
    exact abs_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp ((mul_eq_zero.mp dj).resolve_right ne))
  intro hi
  have inj : t.InjOn r := by
    intro x hx y hy he
    apply H.frame_inj a hx.1 hy.1
    apply hi hx.2 hy.2
    rw [← (er hx).2, ← (er hy).2, he]
  have ms := measurable_image_of_fderivWithin ht d inj
  refine ⟨ms.image_of_measurable_injOn (cont_frame _).measurable ((H.frame_inj b).mono ru), ?_⟩
  obtain ⟨c, hc⟩ := H.frame_integral μ
  have m : μ (frame b '' (r '' t)) = c * ∫⁻ x in r '' t, jac x := by
    simpa using hc b _ ru ms (fun _ ↦ 1) measurable_const
  rw [m, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht d inj, ← im,
    hc a _ Set.inter_subset_left ht _ hj]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem ht] with x hx
  exact (hd hx).2

private lemma uniform_area {f F : G → G} (hf : Measurable f) {j : G → ℝ≥0∞} (hj : Measurable j)
    {s : Set G} (hs : MeasurableSet s) (e : Set.EqOn F f s)
    (h : ∀ g ∈ s, HasJac F g (j g))
    (hz : (∀ g ∈ s, j g = 0) ∨ (∀ g ∈ s, j g ≠ 0)) :
    AreaOn μ f j s := by
  apply AreaOn.of_local hf hs
  intro a ha
  let b := F a
  have n := inter_mem (H.frame_mem a) ((h a ha).continuousAt.preimage_mem_nhds (H.frame_mem b))
  rcases hz with hz|hz
  · obtain ⟨v, hv, ho, ha⟩ := mem_nhds_iff.mp n
    refine ⟨v, ho, ha, ?_⟩
    have p := H.patch μ hj (a := a) (b := b) (hs.inter ho.measurableSet)
      (fun _ hx ↦ (hv hx.2).1) (fun _ hx ↦ (hv hx.2).2)
      (e.mono Set.inter_subset_left) (fun x hx ↦ h x hx.1)
    exact AreaOn.of_singular (fun x hx ↦ hz x hx.1) (p.1 fun x hx ↦ hz x hx.1)
  obtain ⟨u, hu, hi⟩ := (h a ha).local_inj (hz a ha)
  obtain ⟨v, hv, ho, ha⟩ := mem_nhds_iff.mp (inter_mem n hu)
  have iv : (s ∩ v).InjOn f := by
    intro x hx y hy he
    apply hi (hv hx.2).2 (hv hy.2).2
    rw [e hx.1, e hy.1, he]
  refine ⟨v, ho, ha, AreaOn.of_inj iv fun t ht hm ↦ ?_⟩
  have p := H.patch μ hj (a := a) (b := b) hm
    (fun _ hx ↦ (hv (ht hx).2).1.1) (fun _ hx ↦ (hv (ht hx).2).1.2)
    (e.mono (ht.trans Set.inter_subset_left)) (fun x hx ↦ h x (ht hx).1)
  exact p.2 (iv.mono ht)

end ExpDomain

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

public lemma areaOn {f F : G → G} (hf : Measurable f) {j : G → ℝ≥0∞} (hj : Measurable j)
    {s : Set G} (hs : MeasurableSet s) (e : Set.EqOn F f s)
    (h : ∀ g ∈ s, HasJac F g (j g)) :
    AreaOn μ f j s := by
  obtain ⟨U, H⟩ := exists_expDomain G
  let v := j ⁻¹' {0}
  let p (b : Bool) := s ∩ (if b then v else vᶜ)
  have mv : MeasurableSet v := hj (measurableSet_singleton _)
  have mp (b) : MeasurableSet (p b) := hs.inter (by split; exact mv; exact mv.compl)
  apply AreaOn.cover hf _ mp
  · intro b
    refine H.uniform_area μ hf hj (mp b) (e.mono Set.inter_subset_left)
      (fun x hx ↦ h x hx.1) ?_
    cases b
    · exact .inr fun x hx ↦ hx.2
    · exact .inl fun x hx ↦ hx.2
  · intro x hx
    by_cases h : x ∈ v
    · exact Set.mem_iUnion.mpr ⟨true, hx, h⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx, h⟩

end LieAlg

end OAI.NumberTheory.Langlands
