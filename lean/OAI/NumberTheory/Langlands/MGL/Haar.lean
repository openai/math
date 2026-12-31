module

public import OAI.NumberTheory.Langlands.MGL.HaarDefs
public import OAI.NumberTheory.Langlands.MGL.Topology
public import OAI.NumberTheory.Langlands.RPMeasure
import OAI.NumberTheory.Langlands.RestrictedProduct.Haar

/-!
# Product normalization of adelic Haar measure
-/

open Filter MeasureTheory RestrictedProduct OAI.NumberTheory.Langlands.RestrictedProduct

namespace OAI.NumberTheory.Langlands.MGL

variable (n : ℕ) (F : Type) [Field F] [NumberField F]

public lemma eventually_localHaar_maxK :
    ∀ᶠ v : Place F in cofinite, localHaar n v.Comp (maxK n v.Comp) = 1 :=
  Place.eventually_iff_finite.mpr (.of_forall fun _ ↦ localHaar_maxK ..)

public lemma eventually_localHaar_stageK :
    ∀ᶠ v : Place F in cofinite, localHaar n v.Comp (stageK n v) = 1 := by
  filter_upwards [eventually_localHaar_maxK n F, eventually_stageK n] with v h₁ h₂
  rwa [h₂]

lemma tprod_eq_finprod_box (s : (v : Place F) → Set (MGL n v.Comp))
    (hs : ∀ᶠ v in cofinite, s v = (maxK n v.Comp : Set _)) :
    ∏' v, localHaar n v.Comp (s v) = ∏ᶠ v, localHaar n v.Comp (s v) := by
  apply tprod_eq_finprod
  change ∀ᶠ v in cofinite, localHaar n v.Comp (s v) = 1
  filter_upwards [hs, eventually_localHaar_maxK n F] with v h₁ h₂
  rwa [h₁]

public lemma isProductHaar_adelHaar : IsProductHaar (adelHaar n F) := by
  let μ : Measure (GLRP n F) :=
    RestrictedProduct.measure _ (fun v ↦ localHaar n v.Comp)
  have hμ : IsProductMeasure _ (fun v ↦ localHaar n v.Comp) μ :=
    isProductMeasure (isOpen_stageK n) (eventually_localHaar_stageK n F)
  have := hμ.isHaarMeasure (isOpen_stageK n) (eventually_localHaar_stageK n F)
  apply adelHaar_of_exists
  refine ⟨_, (rpEquiv n F).symm.isHaarMeasure_map μ, fun s ms hs ↦ ?_⟩
  have hme : MeasurableEmbedding (rpEquiv n F).symm :=
    (rpEquiv n F).symm.toHomeomorph.measurableEmbedding
  rw [hme.map_apply, Set.preimage_ofPred_eq, ← tprod_eq_finprod_box n F s hs]
  simp only [eval_rpEquiv_symm]
  apply hμ s ms
  filter_upwards [hs, eventually_stageK n] with v h₁ h₂
  rwa [h₂]

public lemma adelHaar_box (s : (v : Place F) → Set (MGL n v.Comp))
    (ms : ∀ v, MeasurableSet (s v)) (hs : ∀ᶠ v in cofinite, s v = (maxK n v.Comp : Set _)) :
    adelHaar n F {g | ∀ v, eval v g ∈ s v} = ∏' v, localHaar n v.Comp (s v) := by
  rw [(isProductHaar_adelHaar n F).2 s ms hs, tprod_eq_finprod_box n F s hs]

public lemma isProductMeasure_adelHaar :
    IsProductMeasure _ (fun v ↦ localHaar n v.Comp) ((adelHaar n F).map (rpEquiv n F)) := by
  intro s ms hs
  have hme : MeasurableEmbedding (rpEquiv n F) :=
    (rpEquiv n F).toHomeomorph.measurableEmbedding
  rw [hme.map_apply]
  refine adelHaar_box n F s ms ?_
  filter_upwards [hs, eventually_stageK n] with v h₁ h₂
  rw [h₁, h₂]

end OAI.NumberTheory.Langlands.MGL
