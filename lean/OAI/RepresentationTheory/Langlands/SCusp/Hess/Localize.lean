module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Basic

/-!
# Localize an integral at a double coset
-/

namespace OAI.RepresentationTheory.Langlands.SCusp.Hess

open MeasureTheory MeasureTheory.Measure

variable {R G : Type} [MeasurableSpace R] [TopologicalSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure R} {f : R → ℂ}

private lemma localize₀ (S : G → Set G) (ho : ∀ g, IsOpen (S g))
    (hr : ∀ g, g ∈ S g) (he : ∀ x y, x ∈ S y → S x = S y)
    {φ : R → G} (hm : Measurable φ) (hf : Integrable f μ)
    (hne : ∫ r, f r ∂μ ≠ 0) :
    ∃ r, f r ≠ 0 ∧ ∫ t in φ ⁻¹' S (φ r), f t ∂μ ≠ 0 := by
  have hd : Pairwise fun x y : Set.range S => Disjoint x.val y.val := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
    exact Set.disjoint_left.mpr fun z hx hy =>
      h (Subtype.ext ((he _ _ hx).symm.trans (he _ _ hy)))
  have : Countable (Set.range S) := hd.countable_of_isOpen_disjoint
    (by rintro ⟨_,x,rfl⟩; exact ho _)
    (by rintro ⟨_,x,rfl⟩; exact ⟨x,hr x⟩)
  let s (i : Set.range S) := φ ⁻¹' i.val
  have hs (i) : MeasurableSet (s i) := by
    obtain ⟨_,x,rfl⟩ := i
    exact hm (ho x).measurableSet
  have hu : ⋃ i, s i = Set.univ := Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.mpr ⟨⟨_,φ x,rfl⟩,hr (φ x)⟩
  have ht := integral_iUnion hs (fun _ _ h => (hd h).preimage _) hf.integrableOn
  rw [hu, setIntegral_univ] at ht
  by_contra! hn
  apply hne
  rw [ht]
  convert tsum_zero using 2
  ext i
  by_contra h
  rw [← integral_indicator (hs i)] at h
  obtain ⟨r,hw⟩ := exists_ne_zero_of_integral_ne_zero h
  obtain ⟨hr',hf'⟩ := Set.indicator_apply_ne_zero.mp hw
  obtain ⟨_,x,rfl⟩ := i
  specialize hn r hf'
  rw [he (φ r) x hr'] at hn
  exact h ((integral_indicator (hs _)).trans hn)

variable [SFinite μ] [Group G] [IsTopologicalGroup G]

open Classical in
/-- For compact open H, if the integral is nonzero, then it's nonzero
on one of the H-U double cosets. In integral form: one can cut down to a
compact part along U by restricting to one H-orbit. -/
public theorem localize (H U : Subgroup G)
    (ho : IsOpen (H : Set G)) (hc : IsCompact (H : Set G)) (hu : IsClosed (U : Set G))
    (ν : Measure U) [IsHaarMeasure ν] [SFinite ν]
    {φ : R → G} (hm : Measurable φ)
    (hf : Integrable f μ) (hne : ∫ r, f r ∂μ ≠ 0) :
    ∃ r, f r ≠ 0 ∧
      ∫ u, ∫ t, (if φ t * (u : U).val * (φ r)⁻¹ ∈ H then f t else 0) ∂μ ∂ν ≠ 0 := by
  let S (g : G) := {x | ∃ u : U, x * u.val * g⁻¹ ∈ H}
  have hs g : IsOpen (S g) := by
    unfold S
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun _ => ho.preimage (by fun_prop)
  have hr g : g ∈ S g := ⟨1, by simp⟩
  have symm {x y} : x ∈ S y → y ∈ S x := by
    rintro ⟨u,h⟩
    exact ⟨u⁻¹, by simpa [mul_assoc] using H.inv_mem h⟩
  have sub {x y} : x ∈ S y → S x ⊆ S y := by
    rintro ⟨u,h⟩ z ⟨v,h'⟩
    exact ⟨v*u, by simpa [mul_assoc] using H.mul_mem h' h⟩
  obtain ⟨r,hfr,hn⟩ := localize₀ S hs hr
    (fun _ _ h => (sub h).antisymm (sub (symm h))) hm hf hne
  refine ⟨r,hfr,?_⟩
  let g := φ r
  let B (x : G) := {u : U | x * u.val * g⁻¹ ∈ H}
  have hb x : IsOpen (B x) := ho.preimage (by fun_prop)
  have hb' x : ν (B x) < ⊤ :=
    (((Homeomorph.mulRight g⁻¹).isClosedEmbedding.comp
      ((Homeomorph.mulLeft x).isClosedEmbedding.comp
        hu.isClosedEmbedding_subtypeVal)).isCompact_preimage hc).measure_lt_top
  let c := ν.real (B g)
  have hp : 0 < c :=
    ENNReal.toReal_pos ((hb g).measure_pos ν (hr g)).ne' (hb' g).ne
  have vol x : ν.real (B x) = if x ∈ S g then c else 0 := by
    split
    · next h =>
        obtain ⟨u,h⟩ := h
        have he : (u * ·) ⁻¹' B x = B g := by
          ext v
          change x * (u*v).val * g⁻¹ ∈ H ↔ g * v.val * g⁻¹ ∈ H
          simpa [mul_assoc] using (H.mul_mem_cancel_left (y := g * v.val * g⁻¹) h)
        unfold c Measure.real
        rw [← he, measure_preimage_mul]
    · next h =>
        have he : B x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu => h ⟨u,hu⟩
        rw [he, measureReal_empty]
  let s := φ ⁻¹' S g
  have hs' : MeasurableSet s := hm (hs g).measurableSet
  let F t := (B (φ t)).indicator (fun _ => f t)
  have fiber {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (v : R → V) (t) :
      ∫ u, (B (φ t)).indicator (fun _ => v t) u ∂ν = c • s.indicator v t := by
    rw [integral_indicator (hb _).measurableSet, setIntegral_const, vol]
    by_cases h : t ∈ s
    · rw [ite_eq_left (show φ t ∈ S g from h), Set.indicator_of_mem h]
    · rw [ite_eq_right (show φ t ∉ S g from h), Set.indicator_of_notMem h, smul_zero, zero_smul]
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply (integrable_prod_iff _).mpr
    · constructor
      · refine Filter.Eventually.of_forall fun t => ?_
        change Integrable (F t) ν
        unfold F
        rw [integrable_indicator_iff (hb _).measurableSet]
        exact integrableOn_const (hb' _).ne
      · have he (t) : ∫ u, ‖F t u‖ ∂ν = c • s.indicator (fun t => ‖f t‖) t := by
          simp only [F, norm_indicator_eq_indicator_norm]
          exact fiber (fun t => ‖f t‖) _
        simp only [Function.uncurry, he]
        exact (hf.norm.indicator hs').smul c
    · have hv : MeasurableSet {p : R × U | φ p.1 * p.2.val * g⁻¹ ∈ H} :=
        MeasurableSet.preimage ho.measurableSet (by fun_prop)
      exact (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_fst ..)).indicator hv
  change ∫ u, ∫ t, F t u ∂μ ∂ν ≠ 0
  rw [← integral_integral_swap hi]
  simp_rw [F, fiber f]
  rw [integral_smul, integral_indicator hs']
  exact smul_ne_zero hp.ne' hn

end OAI.RepresentationTheory.Langlands.SCusp.Hess
