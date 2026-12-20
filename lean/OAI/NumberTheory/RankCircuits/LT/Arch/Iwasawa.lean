module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Triangle
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iwasawa integration
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

variable {𝕜 : Type} [RCLike 𝕜] [Components 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜]
    [Measure.IsAddHaarMeasure (volume (α := 𝕜))]

instance : SecondCountableTopology (hall 𝕜) :=
  inferInstanceAs (SecondCountableTopology ↥(hall 𝕜 : Set (GL2 𝕜)))

instance : SecondCountableTopology (rots 𝕜) :=
  inferInstanceAs (SecondCountableTopology ↥(rots 𝕜 : Set (GL2 𝕜)))

private def hallVol : Measure (hall 𝕜) := volume.map hallHomeo

private def showStage (p : hall 𝕜 × rots 𝕜) : GL2 𝕜 := stage p

private def stageVol : Measure (hall 𝕜 × rots 𝕜) :=
  Measure.haar.comap showStage

attribute [local fun_prop] ray_continuous

omit [Components 𝕜] [Measure.IsAddHaarMeasure (volume (α := 𝕜))] in
private lemma hall_push : MeasurePreserving hallHomeo volume (hallVol (𝕜 := 𝕜)) :=
  ⟨hallHomeo.measurable, rfl⟩

private local instance hall_haar : Measure.IsHaarMeasure (hallVol (𝕜 := 𝕜)) where
  lt_top_of_isCompact K h := by
    rw [hallVol, Measure.map_apply hallHomeo.measurable h.measurableSet]
    exact (hallHomeo.isClosedEmbedding.isCompact_preimage h).measure_lt_top
  open_pos U h hn := by
    rw [hallVol, Measure.map_apply hallHomeo.measurable h.measurableSet]
    exact ((h.preimage hallHomeo.continuous).measure_pos _ (hn.preimage hallHomeo.surjective)).ne'
  map_mul_left_eq_self := by
    intro g
    obtain ⟨⟨⟨z,t⟩,u⟩,rfl⟩ := hallHomeo.surjective g
    refine (hall_push.of_semiconj
      ((measurePreserving_add_left (volume.prod volume) (z,t)).skew_product
        (g := fun (x : ℝ × ℝ) v ↦ (ray 𝕜 (-x.2) : 𝕜) * u + v)
        ?_ (.of_forall fun x ↦ (measurePreserving_add_left volume _).map_eq))
      ?_ (by fun_prop)).map_eq
    · exact (show Continuous _ from by unfold Function.uncurry; fun_prop).measurable
    · rintro ⟨⟨s,r⟩,v⟩
      exact Subtype.ext (tri_mul ..).symm

omit [MeasureSpace 𝕜] [BorelSpace 𝕜] [Measure.IsAddHaarMeasure (volume (α := 𝕜))] in
private lemma showStage_open : IsOpenEmbedding (showStage (𝕜 := 𝕜)) :=
  Components.clopen_pos.2.isOpenEmbedding_subtypeVal.comp stage.isOpenEmbedding


/-- Haar probability on the rotation subgroup. -/
def kVol : Measure (rots 𝕜) := Measure.haarMeasure ⊤

instance : Measure.IsHaarMeasure (kVol (𝕜 := 𝕜)) := by unfold kVol; infer_instance

instance : IsProbabilityMeasure (kVol (𝕜 := 𝕜)) := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

variable [Measure.IsMulRightInvariant (Measure.haar (G := GL2 𝕜))]

private local instance stage_haar : Measure.IsHaarMeasure (stageVol (𝕜 := 𝕜)) where
  lt_top_of_isCompact K h := by
    rw [stageVol, showStage_open.measurableEmbedding.comap_apply]
    exact (h.image showStage_open.continuous).measure_lt_top
  open_pos U h hn := by
    rw [stageVol, showStage_open.measurableEmbedding.comap_apply]
    exact ((showStage_open.isOpenMap U h).measure_pos _ (hn.image _)).ne'
  map_mul_left_eq_self p := by
    let T := (fun x : GL2 𝕜 ↦ (p.1 : GL2 𝕜) * x * (p.2 : GL2 𝕜)⁻¹)
    have mT : MeasurePreserving T Measure.haar Measure.haar :=
      (measurePreserving_mul_right _ _).comp (measurePreserving_mul_left _ _)
    have inj : Function.Injective T := by intro x y; simp [T]
    have mul (q) : showStage (p*q) = T (showStage q) := by
      change ((p.1 : GL2 𝕜) * _) * ((p.2 : GL2 𝕜) * _)⁻¹ =
        _ * ((_ : GL2 𝕜) * _) * _
      simp only [mul_inv_rev, mul_assoc]
    ext s hs
    have key : showStage '' ((p * ·) ⁻¹' s) = T ⁻¹' (showStage '' s) := by
      ext x
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨_,hq,mul q⟩
      · rintro ⟨q,hq,e⟩
        obtain ⟨r,rfl⟩ : ∃ r, p*r=q := ⟨p⁻¹*q, mul_inv_cancel_left ..⟩
        exact ⟨r,hq,inj ((mul r).symm.trans e)⟩
    rw [Measure.map_apply (by fun_prop) hs, stageVol,
      showStage_open.measurableEmbedding.comap_apply, key,
      mT.measure_preimage (showStage_open.measurableEmbedding.measurableSet_image' hs).nullMeasurableSet,
      showStage_open.measurableEmbedding.comap_apply]

/-- A common choice of Haar scalar. -/
def HasIwaFactor (c : ℝ) : Prop :=
  0 < c ∧ ∀ f : GL2 𝕜 → ℂ, Continuous f → HasCompactSupport f →
    (∀ g ∉ pos 𝕜, f g = 0) →
    (∫ g, f g ∂Measure.haar) =
      (c : ℂ) * ∫ k : rots 𝕜, ∫ z, ∫ t, ∫ u,
        f (tri z t u * (k : GL2 𝕜)⁻¹) ∂volume ∂volume ∂volume ∂kVol

theorem exists_iwaFactor : ∃ c, HasIwaFactor (𝕜 := 𝕜) c := by
  let μ : Measure (hall 𝕜 × rots 𝕜) := hallVol.prod kVol
  refine ⟨Measure.haarScalarFactor stageVol μ,
    Measure.haarScalarFactor_pos_of_isHaarMeasure stageVol μ, fun f fc fk fz ↦ ?_⟩
  have cl : IsClosedEmbedding (showStage (𝕜 := 𝕜)) :=
    Components.clopen_pos.1.isClosedEmbedding_subtypeVal.comp stage.isClosedEmbedding
  have hi : Integrable (fun p ↦ f (showStage p)) μ :=
    (fc.comp cl.continuous).integrable_of_hasCompactSupport (fk.comp_isClosedEmbedding cl)
  have eq : (∫ g, f g ∂Measure.haar) = ∫ p, f (showStage p) ∂stageVol := by
    have me := showStage_open (𝕜 := 𝕜) |>.measurableEmbedding
    rw [← me.integral_map, stageVol, me.map_comap]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro g hg
    refine fz g (fun h ↦ hg ?_)
    obtain ⟨p,hp⟩ := stage.surjective ⟨g,h⟩
    exact ⟨p,congrArg Subtype.val hp⟩
  rw [eq, show (∫ p, f (showStage p) ∂stageVol) = _ from
    congrArg (fun ν ↦ ∫ p, f (showStage p) ∂ν) (Measure.isMulLeftInvariant_eq_smul stageVol μ)]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, integral_prod_symm _ hi]
  refine congrArg (_ * ·) (integral_congr_ae ?_)
  filter_upwards [hi.prod_left_ae] with k hk
  let F := fun p : (ℝ × ℝ) × 𝕜 ↦ f (tri p.1.1 p.1.2 p.2 * (k : GL2 𝕜)⁻¹)
  have hF : Integrable F ((volume.prod volume).prod volume) :=
    hall_push.integrable_comp_of_integrable hk
  rw [← hall_push.integral_comp hallHomeo.measurableEmbedding]
  change (∫ p, F p ∂((volume.prod volume).prod volume)) = _
  rw [integral_prod F hF, integral_prod _ hF.integral_prod_left]

/-- Iwasawa measure scalar: project Haar is this factor times the
coordinate measure on the positive component. -/
def iwaFactor : ℝ := Classical.epsilon (HasIwaFactor (𝕜 := 𝕜))

theorem iwa : HasIwaFactor (𝕜 := 𝕜) (iwaFactor (𝕜 := 𝕜)) :=
  Classical.epsilon_spec exists_iwaFactor

end Arch
end OAI.NumberTheory.RankCircuits.LT
