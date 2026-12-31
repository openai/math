module

public import OAI.NumberTheory.Langlands.FundamentalCurve.NuBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Nu.Null
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
public import OAI.NumberTheory.Langlands.FullArchContact.ArchContact
import OAI.NumberTheory.Langlands.IdeleClass.Single
import OAI.NumberTheory.Langlands.Intrinsic
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.ArchTail
import OAI.NumberTheory.Langlands.UnlambdaLemmas

/-!
# Separating the place measures
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve
open TimeGroup _root_.NumberField _root_.MeasureTheory Set

namespace Nu

open GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalLaws K]
  [HasPicard K] [FullLocalPicard K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v w : Place F}
  {z : ZF K ι}

theorem picard_mem (hv : z ∈ tags K ι v) :
    picard K ι z ∈ range (IdeleClass.single v) := by
  obtain ⟨x,hx,hz⟩ := hv
  obtain ⟨P,rfl⟩ := Prolong.exists_pt _ _ x hx
  change z ∈ (P.D : Set _) at hz
  cases v with
  | finite =>
    rw [← P.range_locFin] at hz
    obtain ⟨t,rfl⟩ := hz
    rw [FullLocalPicard.picard_fin P]
    exact mem_range_self _
  | infinite =>
    rw [← P.range_locInf] at hz
    obtain ⟨t,rfl⟩ := hz
    rw [FullLocalPicard.picard_inf P]
    exact mem_range_self _

variable [Picard K]


/-- Positive and negative times are separated internally by Picard as in the ms.
At zero use uniqueness of the valuation via any nontrivial Gal element. -/
theorem intersection (hv : z ∈ tags K ι v) (hw : z ∈ tags K ι w) (hne : v ≠ w) :
    ZF.gal K ι z = 1 ∧ z.1 = 1 := by
  constructor
  · by_contra hn
    have hg : gal K (ZF.subtype K ι z) ≠ 1 := by
      rw [← ZF.galMap_gal, Ne, ← map_one ι.galMap, (ι.injective_galMap ι.finite).eq_iff]
      exact hn
    obtain ⟨x,rfl,hx⟩ := hv
    obtain ⟨y,rfl,hy⟩ := hw
    exact hne (PlacePt.place_eq_of_abv_eq (PlacePt.abv_eq_of_mem_D hx hy hg) ι)
  · obtain ⟨a,ha⟩ := picard_mem hv
    have hh := (IdeleClass.single_mem_range hne a).mp (ha.symm ▸ picard_mem hw)
    rw [← Picard.time, ← ha, hh, map_one, map_one]

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [FullFiniteContact K] [FullArchContact K]

theorem ae_field (x : PlacePt K) (h : x.place ι = v) :
    ∀ᵐ z ∂(x.fieldContact ι), z ∈ label K ι v := by
  obtain ⟨P,rfl⟩ := Prolong.exists_pt _ _ x h
  have hn : ∀ᵐ z ∂P.fieldContact, ¬ (ZF.gal K ι z = 1 ∧ z.1 = 1) := by
    simp only [ae_iff, not_not]
    cases v with
    | finite => exact null_finite P
    | infinite => exact measure_mono_null (fun _ hz => hz.2) P.arch_zero
  filter_upwards [P.good_fieldContact.ae_mem,hn] with z hz hn
  have hv : z ∈ tags K ι v := ⟨_,h,hz⟩
  refine ⟨hv,fun he => ?_⟩
  simp only [mem_iUnion] at he
  obtain ⟨w,hw,he⟩ := he
  exact hn (intersection hv he (Ne.symm hw))

variable (K) (ι) (v)

theorem ae_label : ∀ᵐ z ∂(nu K ι v), z ∈ label K ι v := by
  let P := Prolong.std K ι v
  rw [nu, ae_unlambda, ae_iff]
  have hm := (measurableSet_label K ι v).compl
  change conjAvg (P.pt.fieldContact ι) (label K ι v)ᶜ = 0
  rw [conjAvg_apply _ hm]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun g => ?_)
  dsimp only
  rw [← Measure.map_apply (by fun_prop) hm, ← PlacePt.fieldContact_smul]
  exact ae_iff.mp (ae_field _ ((P.pt.place_smul ..).trans P.place))

theorem separate : (Measure.sum (nu K ι)).restrict (label K ι v) = nu K ι v := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.sum_apply _ (hs.inter (measurableSet_label ..)),
    tsum_eq_single v]
  · exact measure_congr (by
      filter_upwards [ae_label K ι v] with z hz
      exact propext (and_iff_left hz))
  · intro w hw
    apply measure_mono_null _ (ae_iff.mp (ae_label K ι w))
    intro z hz he
    exact hz.2.2 (mem_iUnion₂.mpr ⟨w,hw,he.1⟩)

end Nu

end OAI.NumberTheory.Langlands.FundamentalCurve
