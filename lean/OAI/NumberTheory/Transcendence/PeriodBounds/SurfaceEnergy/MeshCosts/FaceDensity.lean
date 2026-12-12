module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AreaBounds

/-!
# Per-face cost density
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open scoped ENNReal

universe u

variable {X : Type u} [MetricSpace X]

def shine (B : Form X) (b : Bool) (g : ℂ → Op) (f : ℂ → X) (z : ℂ) : ℝ :=
  dirichlet g f z + (if b then -1 else 1) * B.beta f z

variable [CuspComparison.{u}] {B : Form X} {f : ℂ → X} {g : ℂ → Op}

lemma shine_range (h : B.Local) (b) (hg : Good g) (hf : Thick f) :
    ∀ᵐ z ∂volume.restrict patch, shine B b g f z ∈ Icc 0 (2 * dirichlet g f z) := by
  filter_upwards [jac_le hg f,beta_le h hf] with z hz h2
  rw [abs_le] at h2
  unfold shine
  split <;> constructor <;> linarith

lemma shine_nn (h : B.Local) (b) (hg : Good g) (hf : Thick f) {s} (hs : s ⊆ patch) :
    ∀ᵐ z ∂volume.restrict s, 0 ≤ shine B b g f z :=
  ae_restrict_of_ae_restrict_of_subset hs ((shine_range h b hg hf).mono fun _ hz => hz.1)

lemma shine_mass_nn (h : B.Local) (b) (hg : Good g) (hf : Thick f) {s} (hs : s ⊆ patch) :
    0 ≤ ∫ z in s, shine B b g f z :=
  integral_nonneg_of_ae (shine_nn h b hg hf hs)

variable [Space X] [CompleteSpace X] [Nonempty X]

lemma shine_integrable (h : B.Local) (b) (hg : Good g) (hf : Thick f) :
    IntegrableOn (shine B b g f) patch :=
  (CuspComparison.dir hg hf).add (((as_drop h).integrable hf).integrable.const_mul _)

lemma shine_ofReal (h : B.Local) (b) (hg : Good g) (hf : Thick f) {s} (hs : s ⊆ patch) :
    ENNReal.ofReal (∫ z in s, shine B b g f z) =
      ∫⁻ z in s, ENNReal.ofReal (shine B b g f z) :=
  ofReal_integral_eq_lintegral_ofReal ((shine_integrable h b hg hf).mono_set hs) (shine_nn h b hg hf hs)

lemma shine_mass (h : B.Local) (b) (hg : Good g) (hf : Thick f) {s} (hs : s ⊆ patch) :
    ∫ z in s, shine B b g f z =
      energy g f s + (if b then -1 else 1) * B.total f s := by
  rw [Form.total, ← integral_const_mul]
  exact integral_add ((CuspComparison.dir hg hf).mono_set hs)
    ((((as_drop h).integrable hf).mono_set hs).integrable.const_mul _)

lemma shine_face (h : B.Local) (b) (hg : Good g) (hf : Thick f) :
    ∫ z in patch, shine B b g f z = B.faceJ b g f := by
  rw [shine_mass h b hg hf (Subset.refl _), Form.faceJ]
  cases b <;> simp

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
