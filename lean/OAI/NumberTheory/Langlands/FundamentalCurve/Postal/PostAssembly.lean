module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Postal
public import OAI.NumberTheory.Langlands.PrimeHorizon.Horizon
public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.ContactMarginal
import OAI.NumberTheory.Langlands.FundamentalCurve.Postal.Post
import OAI.NumberTheory.Langlands.FundamentalCurve.Postal.PostRep
import OAI.NumberTheory.Langlands.FundamentalCurve.Postal.PostParts
import OAI.NumberTheory.Langlands.FundamentalCurve.Postal.PostService
import OAI.NumberTheory.Langlands.FundamentalCurve.Postal.PostHorizon
import OAI.NumberTheory.Langlands.FundamentalCurve.Postal.ClassUnique
import OAI.NumberTheory.Langlands.SliceCoeff
import OAI.NumberTheory.Langlands.Intrinsic
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.ProlongExists

/-! Assembling the precise slice claims. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Postal

open MeasureTheory.Langlands

open _root_.MeasureTheory TimeGroup _root_.Filter _root_.Topology Set
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    (f : K →ₜ* G)
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)


omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
theorem disjoint [StabProjection K] {v w : FinPlace F} {t : ℝ} (ht : 0 < t) (h : v ≠ w) :
    Disjoint ((ZF.gal K ι) '' placeSlice K ι v t) ((ZF.gal K ι) '' placeSlice K ι w t) := by
  rw [disjoint_left]
  rintro _ ⟨z,⟨zt,x,hx,hz⟩,rfl⟩ ⟨u,⟨-,y,hy,hu⟩,he⟩
  let b := ZF.subtype K ι
  have he' : gal K (b u) = gal K (b z) := by
    unfold b
    rw [← ZF.galMap_gal, ← ZF.galMap_gal, he]
  have hg : gal K (b z) ≠ 1 :=
    PlacePt.gal_ne_one hz
      (fun he => ht.ne (by rw [← zt, show z.1 = 1 from he]; rfl)) (rat hx)
  have ea : x.abv = y.abv :=
    PlacePt.abv_unique_pt (z:=b z) hz hg (fun r => (y.rational_abv r).symm)
      (fun r => by rw [← he']; exact PlacePt.abv_gal hu r)
  have e := PlacePt.place_eq_of_abv_eq ea ι
  rw [hx,hy] at e
  exact h (Place.finite.inj e)

variable [HasContact K] [SliceNorm K]

theorem projects : Projects f ι where
  post_eq p hg r hr P := by
    rw [mem_powersOver] at hr
    subst p
    obtain ⟨z,hz⟩ := slice_exists (K:=K) ι r
    let j := (primeBelow r).2
    have hr (u) (hu : u ∈ (part P r.2).support) :
        post f ι r.1 j = classLaw f ι (f u.2) := by
      rw [support_part, ← primeTime_primeBelow] at hu
      exact representative f hg hu
    rw [← support_part P r.2] at hz
    rw [show (primeBelow r).2 = j from rfl, hr z hz]
    let s (u : ZF K ι) := f u.2
    have hs : Measurable s := (by fun_prop : Continuous s).measurable
    have := (Measure.isProbabilityMeasure_map_iff (μ := part P r.2) hs.aemeasurable).mpr inferInstance
    rw [mapOrZero_eq_map hs.aemeasurable]
    symm
    apply class_unique
    · intro k
      let c := ((1,k) : ZF K ι)
      let a u := c*u*c⁻¹
      have e : (part P r.2).map a = part P r.2 := map_conj_conjAvg _ c
      calc
        _ = (part P r.2).map (s ∘ a) := by
          rw [Measure.map_map (by fun_prop) hs]
          congr 1
          ext
          simp [s,a,c]
        _ = _ := by rw [← Measure.map_map hs (by fun_prop), e]
    · rw [← class_support, ← hr z hz]
      apply (ae_map_iff hs.aemeasurable Measure.isClosed_support.measurableSet).mpr
      filter_upwards [Measure.support_mem_ae] with u hu
      change s u ∈ (post f ι r.1 j).support
      rw [hr u hu, class_support]
      exact ⟨1, by simp [s]⟩

variable (K)

public theorem assemble [StabProjection K] [SliceHaar K] [PrimeHorizon K]
    [PrimeDistribution K] [ArtinContact K] [Wave K]
    [FieldWaveContact K] [ContactMarginal K] : Laws K where
  parts ι :=
    { choices := fun _ => inferInstance
      probability := fun P j => prob_part P j
      support := fun P j => support_part P j
      disjoint := disjoint ι
      decomposition := fun P p => slice_eq P p (FieldWaveContact.lambda_eq_sum P)
      galois := fun P j => gal_part P j }
  level ι _ _ _ _ _ _ f := by
    have h := service ι (f:=f)
    exact ⟨h, horizon f ι h.cofinite, projects f ι⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Postal
