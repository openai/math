module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshDensities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.WeakConvergence
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.GlobalDensity
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Extracting local densities

Use a weak limit of dyadic scatterings for each field;
ultrafilter shared so recovering closed totals survives.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology

namespace Faint
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter I}
    {u v : I → Ω → ℝ} {f g : Ω → ℝ}

lemma const (hg : Integrable g μ) : Faint μ l (fun _ => g) g :=
  ⟨fun _ => hg, hg, fun _ => tendsto_const_nhds⟩

lemma restrict (hf : Faint μ l u f) {s : Set Ω} (hs : MeasurableSet s) :
    Faint (μ.restrict s) l u f where
  approx i := (hf.approx i).integrableOn
  integrable := hf.integrable.integrableOn
  limit ht := by
    simp only [Measure.restrict_restrict ht]
    exact hf.limit (ht.inter hs)

lemma total (hf : Faint μ l u f) :
    Tendsto (fun i => ∫ x, u i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  simpa using hf.limit MeasurableSet.univ

variable [l.NeBot]

lemma le (hf : Faint μ l u f) (hg : Faint μ l v g)
    (h : ∀ᶠ i in l, u i ≤ᵐ[μ] v i) : f ≤ᵐ[μ] g :=
  ae_le_of_forall_setIntegral_le hf.integrable hg.integrable fun _ hs _ =>
    le_of_tendsto_of_tendsto (hf.limit hs) (hg.limit hs) <|
      h.mono fun i hi =>
        integral_mono_ae (hf.approx i).integrableOn (hg.approx i).integrableOn (ae_restrict_of_ae hi)

lemma abs_le_of (hf : Faint μ l u f) (hg : Integrable g μ)
    (h : ∀ i, ∀ᵐ x ∂μ, |u i x| ≤ g x) : ∀ᵐ x ∂μ, |f x| ≤ g x := by
  have h₁ := hf.le (const hg) (Eventually.of_forall fun i => (h i).mono fun _ hx => (abs_le.mp hx).2)
  have h₂ := (const hg.neg).le hf (Eventually.of_forall fun i => (h i).mono fun _ hx => (abs_le.mp hx).1)
  filter_upwards [h₁,h₂] with _ h₁ h₂ using abs_le.mpr ⟨h₂,h₁⟩

lemma eq (hf : Faint μ l u f) (hg : Faint μ l v g)
    (h : ∀ᶠ i in l, u i =ᵐ[μ] v i) : f =ᵐ[μ] g :=
  Filter.EventuallyLE.antisymm (hf.le hg (h.mono fun _ hi => hi.le))
    (hg.le hf (h.mono fun _ hi => hi.symm.le))

end Faint

universe u

variable {X : Type u} [MetricSpace X]
  [Space X] [CompleteSpace X] [Nonempty X] [WSpace X]
  {b : (ℂ → X) → ℝ}

private def coarse : Ultrafilter ℕ := Ultrafilter.of atTop

private lemma coarse_le : (coarse : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

private def Welled (b : (ℂ → X) → ℝ) (B : Form X) : Prop :=
  ∀ ⦃f⦄, Thick f → Faint (volume.restrict patch) coarse (scatter b f) (B.beta f)

variable {B : Form X} {f : ℂ → X}

section
variable [CuspComparison.{u}] [Pan.{u}]

private lemma Letter.well [Peak] (h : Letter b) : ∃ B, Welled b B := by
  classical
  suffices h : ∀ f, ∃ β, Thick f →
      Faint (volume.restrict patch) coarse (scatter b f) β by
    choose β h using h
    exact ⟨⟨β⟩, h⟩
  intro f
  by_cases hf : Thick f
  · have : IsFiniteMeasure (volume.restrict patch) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_patch.measure_lt_top⟩
    obtain ⟨C,hC⟩ := CuspComparison.bound good_one hf.choose
    obtain ⟨β,hβ⟩ := Peak.weak coarse hf.scatter_integrable (C := C) fun n =>
      ((jac_le good_one f).and (hC hf.choose_spec)).mono fun _ hz =>
        (h.scatter_le hf n _).trans (hz.1.trans hz.2)
    exact ⟨_,fun _ => hβ⟩
  · exact ⟨0, fun hh => (hf hh).elim⟩

namespace Welled

variable (h : Letter b) (w : Welled b B)
include h w

private lemma tends (hf : Thick f) :
    Tendsto (fun n => shower b n f) coarse (𝓝 (old B f)) := by
  simpa only [h.integral_scatter hf, old, Form.total] using (w hf).total

private lemma stays (hs : Stays b) (hf : Thick f) : old B f = b f :=
  tendsto_nhds_unique_of_eventuallyEq (w.tends h hf) tendsto_const_nhds
    (Eventually.of_forall fun n => hs n f hf)

private lemma drop [ConformalMeshes] : Drop B where
  integrable hf := (w hf).integrable
  le hf := (w hf).abs_le_of (CuspComparison.area hf)
    (fun n => Eventually.of_forall (h.scatter_le hf n))
  germ hf hk _ hs hi e := by
    refine ae_here fun z hz => ?_
    obtain ⟨t,ht,zt,ts,he⟩ := h.scatter_germ hf hs hi e hz
    have ts' := ts.trans (hi.trans interior_subset)
    refine ⟨t, ht, zt, ?_⟩
    have res : (volume.restrict patch).restrict t = volume.restrict t := by
      rw [Measure.restrict_restrict ht.measurableSet, inter_eq_self_of_subset_left ts']
    have wu := (w hf).restrict ht.measurableSet
    have wv := (w hk).restrict ht.measurableSet
    rw [res] at wu wv
    exact wu.eq wv ((he.filter_mono coarse_le).mono fun _ eq =>
      (ae_restrict_mem ht.measurableSet).mono fun _ hx => eq hx)

private lemma ink [ConformalMeshes] : Ink B where
  toDrop := w.drop h
  bound hf := (w.drop h).bound ⟨_,hf⟩
  closed {ι _ _ _ _ _ M _ _} hp F {f _} hf hF := by
    have t : Tendsto (fun n => ∑' i, M.sign i * shower b n (f i)) coarse
        (𝓝 (∑' i, M.sign i * old B (f i))) := by
      let := Fintype.ofFinite ι
      simp only [tsum_fintype]
      exact tendsto_finsetSum _ fun i _ => (w.tends h ⟨_,hf i⟩).const_mul _
    exact tendsto_nhds_unique_of_eventuallyEq t tendsto_const_nhds
      (Eventually.of_forall fun n => (h.shower n).closed hp F hf hF)

end Welled

end

public theorem DyadicDensities.of_prerequisites [CuspComparison.{u}] [Pan.{u}] [Peak] [ConformalMeshes] : DyadicDensities.{u} where
  extract h := by
    obtain ⟨_,w⟩ := h.well
    exact ⟨_,w.ink h,fun hs _ => w.stays h hs⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
