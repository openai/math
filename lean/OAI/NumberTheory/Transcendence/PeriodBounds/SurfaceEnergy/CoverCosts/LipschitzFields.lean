module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface

/-!
# Lipschitz fields: basic operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

open scoped unitInterval

/-- For working with boundary fields. -/
theorem loopLip_iff
    {X : Type*} [MetricSpace X] {ι U : Type} {p : ι → ℂ → U}
    {F : U → C(Circle, X)} {L : ℝ≥0} :
    FaceLip L (fun i => F ∘ p i) ↔
      ∀ z : Circle, FaceLip L (fun i => (fun x => F x z) ∘ p i) := by
  constructor
  · intro h z i
    exact LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (ContinuousMap.dist_apply_le_dist _).trans ((h i).dist_le_mul _ hx _ hy)
  · intro h i
    exact LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (ContinuousMap.dist_le (by positivity)).mpr fun z => (h z i).dist_le_mul _ hx _ hy

section

variable {U ι : Type} {X : Type*} [MetricSpace X] {p : ι → ℂ → U}
  {L R : ℝ≥0} {f g : U → X} {F : U → C(Circle, X)}

theorem chordLip [Space X] (hf : FaceLip L (fun i => f ∘ p i)) (hg : FaceLip R (fun i => g ∘ p i))
    (t : I) :
    FaceLip (max L R) (fun i => (fun x => chord (f x) (g x) t) ∘ p i) := by
  intro i
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  apply (dist_chord_le ..).trans
  conv_rhs => rw [← one_mul ((max L R : ℝ≥0) : ℝ), ← sub_add_cancel 1 (t : ℝ), mul_assoc, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (((hf i).weaken (le_max_left _ _)).dist_le_mul _ hx _ hy)
      (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left (((hg i).weaken (le_max_right _ _)).dist_le_mul _ hx _ hy) t.2.1)

theorem centerLip [WSpace X] (hf : FaceLip L (fun i => F ∘ p i)) :
    FaceLip L (fun i => (fun x => wCenter (F x)) ∘ p i) := by
  intro i
  simpa only [one_mul, Function.comp_def] using lipschitz_wCenter.comp_lipschitzOnWith (hf i)

variable [TopologicalSpace U] {S : Type} {q : U → S} {ρ : deck q →* (X ≃ᵢ X)}

theorem chordEquivariant [Space X] (hf : Equivariant ρ f) (hg : Equivariant ρ g) (t : I) :
    Equivariant ρ (fun x => chord (f x) (g x) t) := by
  intro γ x
  dsimp only
  rw [hf, hg, (ρ γ).isometry.map_chord]

theorem centerEquivariant [WSpace X] (hρ : ∀ γ, WMap (ρ γ))
    (hf : ∀ z, Equivariant ρ (fun x => F x z)) :
    Equivariant ρ (fun x => wCenter (F x)) :=
  fun γ x => ((hρ γ).map _ _ (fun z => (hf z γ x).symm)).symm

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
