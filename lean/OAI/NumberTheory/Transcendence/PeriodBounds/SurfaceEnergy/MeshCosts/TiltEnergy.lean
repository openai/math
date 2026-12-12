module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.TriangleSymmetry
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DensityTransformation
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Energy under tilting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped ContDiff

namespace Tilt
universe u
variable (p : Tilt)

lemma one (z) : ContDiffAt ℝ 1 p.φ z := p.smooth.contDiffAt.of_le (by simp)

lemma deriv (z) : DifferentiableAt ℝ p.φ z := (p.one z).differentiableAt one_ne_zero

lemma has : ∀ z ∈ patch, HasFDerivWithinAt p.φ (fderiv ℝ p.φ z) patch z :=
  fun z _ => (p.deriv z).hasFDerivAt.hasFDerivWithinAt

lemma nonzero (z) : (fderiv ℝ p.φ z).det ≠ 0 :=
  right_ne_zero_of_mul (p.pos z).ne'

lemma maps : MapsTo p.φ patch patch := mapsTo_iff_image_subset.mpr p.image.subset

lemma inside : MapsTo p.φ (interior patch) (interior patch) := by
  rw [mapsTo_iff_image_subset, Homeomorph.image_interior, p.image]

lemma back : MapsTo p.φ.symm patch patch := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := p.image.symm.subset hz
  simpa

lemma thick : Thick p.φ :=
  p.smooth.contDiffOn.exists_lipschitzOnWith (by simp) convex_patch isCompact_patch

lemma thick_inv : Thick p.φ.symm :=
  p.smooth_inv.contDiffOn.exists_lipschitzOnWith (by simp) convex_patch isCompact_patch

lemma mass (f : ℂ → ℝ) :
    ∫ z in patch, |(fderiv ℝ p.φ z).det| * f (p.φ z) = ∫ z in patch, f z := by
  simpa only [p.image, smul_eq_mul] using (integral_image_eq_integral_abs_det_fderiv_smul
    volume measurableSet_patch p.has p.φ.injective.injOn f).symm

lemma mass_integrable {f : ℂ → ℝ} (hf : IntegrableOn f patch) :
    IntegrableOn (fun z => |(fderiv ℝ p.φ z).det| * f (p.φ z)) patch :=
  (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume measurableSet_patch p.has p.φ.injective.injOn f).mp (p.image.symm ▸ hf)

def sign : ℝ := if p.neg then -1 else 1

lemma jac (z) : p.sign * |(fderiv ℝ p.φ z).det| = (fderiv ℝ p.φ z).det := by
  have h := p.pos z
  unfold sign
  split at h
  · rename_i b
    rw [ite_eq_left b, abs_of_neg (by linarith)]
    ring
  · rename_i b
    rw [ite_eq_right b, abs_of_pos (by linarith), one_mul]

def flip : Op := if p.neg then Complex.conjCLE else (1 : Op)

def cloth (z : ℂ) : Op := p.flip.comp (fderiv ℝ p.φ z)

lemma good_pos (z) : 0 < (p.cloth z).det := by
  have e : p.flip.det = p.sign := by
    unfold flip sign
    split
    · exact Complex.det_conjAe
    · exact LinearMap.det_id
  rw [show (p.cloth z).det = p.flip.det * (fderiv ℝ p.φ z).det from
    LinearMap.det_comp _ _, e]
  exact p.pos z

lemma good : Good p.cloth :=
  ⟨(contDiff_const.clm_comp (p.smooth.fderiv_right (by simp))).contDiffOn, fun z _ => p.good_pos z⟩

lemma cloth_at (z v) :
    (if p.neg then star (p.cloth z v) else p.cloth z v) = fderiv ℝ p.φ z v := by
  simp only [cloth, ContinuousLinearMap.comp_apply, flip]
  split
  · exact star_star _
  · rfl

lemma energy_eq [Sway.{u}] {X : Type u} [MetricSpace X] (f : ℂ → X) :
    energy p.cloth (f ∘ p.φ) patch = energy (fun _ => 1) f patch := by
  unfold energy
  rw [← p.mass (dirichlet (fun _ => 1) f)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [mul_comm]
  exact Sway.dir f (p.one z) (p.nonzero z) (p.good_pos z).ne'
    (by rw [show (1 : Op).det = 1 from LinearMap.det_id]; exact one_ne_zero) zero_lt_one
    (fun v => by
      rw [← p.cloth_at]
      split <;> simp)

end Tilt

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
