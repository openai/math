module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceIntegral

/-!
# The spectrum
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

namespace Window
open Triangulation Filter
open scoped ENNReal

universe u
variable {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [MeasurableSpace S] [BorelSpace S]
    {q : T → S} {ι : Type} [Finite ι] (w : Window q ι)
    {X : Type u} [MetricSpace X] {B : Form X} {f : T → X}
    [Sway.{u}]

lemma spectrum (h : B.Local) (hf : Lip f) {μ : Measure S} (hμ : HasPaste B.cost q f μ)
    {s} (hs : MeasurableSet s) :
    μ s = ∑' i, ∫⁻ z in patch ∩ w.p i ⁻¹' s, ENNReal.ofReal (w.ray B f i z) := by
  have hp : w.M.Presents w.p := w.blue.realizes.toPresents
  have eq (i) {t} (ht : MeasurableSet t) (ht' : t ⊆ patch) (e : t =ᵐ[volume] patch) :
      μ (w.p i '' t ∩ s) = ∫⁻ z in patch ∩ w.p i ⁻¹' s, ENNReal.ofReal (w.ray B f i z) := by
    have hh : MeasurableSet (Subtype.val ⁻¹' (w.p i ⁻¹' s) : Set t) :=
      ((hp.continuous i).mono ht').domRestrict.measurable hs
    have m : MeasurableSet (t ∩ w.p i ⁻¹' s) := by
      simpa only [image_preimage_eq_inter_range, Subtype.range_val, inter_comm] using ht.subtype_image hh
    rw [← image_inter_preimage, w.image_mass h hf hμ i m (inter_subset_left.trans ht'),
      Measure.restrict_congr_set (e.inter (Filter.EventuallyEq.refl ..))]

  apply le_antisymm
  · have cover : s ⊆ ⋃ i, w.p i '' patch ∩ s := by
      intro x hx
      obtain ⟨i,z,hz,e⟩ := hp.surj x
      exact mem_iUnion.mpr ⟨i,⟨z,hz,e⟩,hx⟩
    exact (measure_mono cover).trans ((measure_iUnion_le ..).trans_eq
      (tsum_congr fun i => eq i measurableSet_patch (Subset.refl _) (EventuallyEq.refl ..)))
  · let d i := w.p i '' interior patch ∩ s
    have dis : Pairwise (Function.onFun Disjoint d) := by
      refine fun i j ne => Set.disjoint_left.mpr ?_
      rintro _ ⟨⟨z,hz,rfl⟩,_⟩ ⟨⟨w,hw,e⟩,_⟩
      exact ne (hp.eq_of_mem_interior hz (interior_subset hw) e.symm).1
    have ms (i) : MeasurableSet (d i) :=
      (hp.isOpen_image i isOpen_interior interior_subset).measurableSet.inter hs
    have lo : μ (⋃ i,d i) ≤ μ s :=
      measure_mono (iUnion_subset fun _ => inter_subset_right)
    rw [measure_iUnion dis ms, tsum_congr fun i =>
      eq i isOpen_interior.measurableSet interior_subset interior_ae_patch] at lo
    exact lo

end Window

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
