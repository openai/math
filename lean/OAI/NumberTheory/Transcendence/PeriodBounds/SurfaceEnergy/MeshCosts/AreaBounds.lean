module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SmoothMetrics

/-!
# Margins and triangles

Simple tools in triangle coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter

universe u v

lemma vol_patch : volume.restrict patch = volume.restrict (interior patch) :=
  Measure.restrict_congr_set interior_ae_patch.symm

variable {X : Type u} [MetricSpace X] {B : Form X} {f k : ℂ → X}

lemma patch_eq {L} (hf : LipschitzOnWith L f patch) (h : EqOn f k patch) :
    LipschitzOnWith L k patch :=
  fun _ hx _ hy => by rw [← h hx, ← h hy]; exact hf hx hy

lemma energy_congr [CuspComparison.{u}] (h : EqOn f k patch) (g) :
    energy g f patch = energy g k patch := by
  unfold energy
  rw [vol_patch]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
  unfold dirichlet
  rw [CuspComparison.germ (h.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hz))]

lemma jac_nn (f : ℂ → X) (z) : 0 ≤ mapJac f z := Real.sqrt_nonneg _

lemma area_nn (f : ℂ → X) (s) : 0 ≤ mapArea f s := integral_nonneg (jac_nn f)

lemma jac_congr [CuspComparison.{u}] {s} (hs : IsOpen s) (h : EqOn f k s) {z} (hz : z ∈ s) :
    mapJac f z = mapJac k z := by
  unfold mapJac
  rw [CuspComparison.germ (h.eventuallyEq_of_mem (hs.mem_nhds hz))]

lemma jac_le [CuspComparison.{u}] {g} (hg : Good g) (f : ℂ → X) :
    ∀ᵐ z ∂volume.restrict patch, mapJac f z ≤ dirichlet g f z := by
  filter_upwards [ae_restrict_mem isClosed_patch.measurableSet] with z hz
  exact CuspComparison.le (hg.2 _ hz).ne' _

lemma beta_germ (h : B.Local)
    {s : Set ℂ} (hs : IsOpen s) (hf : LocallyLipschitzOn s f) (e : EqOn k f s) :
    B.beta k =ᵐ[volume.restrict s] B.beta f := by
  have d (z : ℂ) : (fderiv ℝ id z).det = 1 := by
    rw [fderiv_id]
    exact LinearMap.det_id
  simpa only [d, mul_one, EventuallyEq, id_eq] using h.natural hs hs (mapsTo_id s) contDiffOn_id
    (by simp only [d]; simp) hf e

lemma beta_le (h : B.Local) (hf : Thick f) :
    ∀ᵐ z ∂volume.restrict patch, |B.beta f z| ≤ mapJac f z := by
  rw [vol_patch]
  exact h.le isOpen_interior hf.loc

lemma Drop.patch_congr (h : Drop B) (hf : Thick f) (e : EqOn f k patch) :
    B.beta f =ᵐ[volume.restrict patch] B.beta k := by
  rw [vol_patch]
  exact h.germ hf (hf.congr e) isOpen_interior (Subset.refl _) (e.mono interior_subset)

lemma Drop.total_congr (h : Drop B) (hf : Thick f) (e : EqOn f k patch) :
    B.total f patch = B.total k patch :=
  integral_congr_ae (h.patch_congr hf e)

lemma Drop.faceJ_congr [CuspComparison.{u}] (h : Drop B) (hf : Thick f) (e : EqOn f k patch) (b g) :
    B.faceJ b g f = B.faceJ b g k := by
  rw [Form.faceJ, Form.faceJ, energy_congr e, h.total_congr hf e]

variable [CuspComparison.{u}] [Space X] [CompleteSpace X] [Nonempty X]

lemma as_drop (h : B.Local) : Drop B where
  integrable hf := by
    refine (show Integrable _ _ from CuspComparison.area hf).mono' ?_ ?_
    · rw [vol_patch]
      exact (h.aemeasurable isOpen_interior hf.loc).aestronglyMeasurable
    · simpa only [Real.norm_eq_abs] using beta_le h hf
  le := beta_le h
  germ _ hk _ hs hi e := beta_germ h hs (hk.loc.mono hi) e

lemma Thick.area_le (hf : Thick f) {g} (hg : Good g) :
    mapArea f patch ≤ energy g f patch :=
  integral_mono_ae (CuspComparison.area hf) (CuspComparison.dir hg hf) (jac_le hg _)

lemma Drop.bound (h : Drop B) (hf : Thick f) :
    |B.total f patch| ≤ mapArea f patch :=
  (abs_integral_le_integral_abs).trans
    (integral_mono_ae (h.integrable hf).integrable.abs (CuspComparison.area hf) (h.le hf))

lemma Drop.range (h : Drop B) (hf : Thick f) (b) {g} (hg : Good g) :
    B.faceJ b g f ∈ Icc 0 (2 * energy g f patch) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((h.bound hf).trans (hf.area_le hg))
  unfold Form.faceJ
  split <;> constructor <;> linarith

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
