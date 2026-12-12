module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Spectrum

/-!
# FlagTests: assembly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Triangulation
universe u

lemma Window.glints [Sway.{u}] [CuspComparison.{u}]
    {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {q : T → S} {ι : Type} [Finite ι] (w : Window q ι)
    {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {B : Form X} {f : T → X}
    (h : B.Local) (hf : Lip f) (hμ : HasPaste B.cost q f (B.bill q f)) :
    SurfaceComparison w B f := by
  let := Fintype.ofFinite ι
  obtain ⟨_,lip⟩ := w.lip hf
  have thick (i) : Thick (f ∘ w.leg i) := ⟨_,lip i⟩
  have good (i) : Good (w.g i) := smooth_iff.mp w.blue.realizes.smooth i
  let r s i := ∫ z in patch ∩ w.p i ⁻¹' s, w.ray B f i z
  have nn (s i) : 0 ≤ r s i := shine_mass_nn h _ (good i) (thick i) inter_subset_left
  have eq {s} (hs : MeasurableSet s) : B.bill q f s = ENNReal.ofReal (∑ i, r s i) := by
    rw [w.spectrum h hf hμ hs, tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun i _ => nn s i)]
    exact Finset.sum_congr rfl fun i _ =>
      (shine_ofReal h _ (good i) (thick i) inter_subset_left).symm

  have real {s} (hs : MeasurableSet s) : (B.bill q f s).toReal = ∑ i, r s i := by
    rw [eq hs, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => nn s i)]
  have t : ∑ i, r univ i = shoot B w.M w.g w.leg f := by
    rw [shoot,Form.meshJ,tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [r,preimage_univ,inter_univ]
    exact shine_face h _ (good i) (thick i)
  exact {
    total := (eq MeasurableSet.univ).trans (congrArg _ t)
    j := (real MeasurableSet.univ).trans t
    mass := by
      intro s hs
      rw [real hs,weight,tsum_fintype,tsum_fintype,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => shine_mass h _ (good i) (thick i) inter_subset_left
  }

theorem FlagTests.of_prerequisites [Blue] [Sway.{u}] [CuspComparison.{u}] : FlagTests.{u} where
  window := Window.get
  props w := ⟨w.blue.realizes,w.lifts⟩
  lip w := w.lip
  through w := fun _ _ _ _ => w.glints
  throughId w := w.glints

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
