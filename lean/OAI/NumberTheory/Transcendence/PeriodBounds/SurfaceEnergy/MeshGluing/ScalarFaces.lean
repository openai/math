module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotals

/-!
# Scalar face estimates needed for reflection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
abbrev Nib := ℂ →L[ℝ] ℝ

def level (g : Op) (l : Nib) : ℝ :=
  ‖l.comp g.inverse‖ ^ 2 / 2 * |g.det|

class ScalarFaces : Prop where
  estimate (L : ℝ≥0) {ε : ℝ} (he : 0 < ε)
      {D : Set Op} (hd : IsCompact D) (hp : ∀ a ∈ D, 0 < a.det) :
    ∃ δ ∈ Ioo (0:ℝ) 1, ∀ a ∈ D, ∀ {g : ℂ → Op}, MeshCosts.Good g →
      (∀ z ∈ patch, dist (g z) a ≤ δ) →
      ∀ l : Nib, ‖l‖ ≤ L →
        (∀ u : ℂ → ℝ, ContinuousOn u patch →
          LocallyLipschitzOn (interior patch) u →
          IntegrableOn (dirichlet g u) patch →
          (∀ z ∈ patch, dist (u z) (l z) ≤ δ) →
          volume.real patch * level a l ≤ energy g u patch + ε) ∧
        (∀ {ι : Type} [Finite ι] {r : ℝ}, 0 < r → ∀ x : ι → ℂ,
          (∀ i, closedBall (x i) r ⊆ interior patch) →
          (Pairwise fun i j => r ≤ dist (x i) (x j)) →
          ∃ u : ℂ → ℝ, (∃ C, LipschitzOnWith C u patch) ∧
            EqOn u l (patch \ interior patch) ∧
            (∀ i, ∀ z ∈ closedBall (x i) (δ*r), u z = l (x i)) ∧
            energy g u patch ≤ volume.real patch * level a l + ε)

abbrev nib {d : ℕ} (l : ℂ →L[ℝ] EuclideanSpace ℝ (Fin d)) (j : Fin d) : Nib :=
  (EuclideanSpace.proj j).comp l

class Digest.{u} : Prop where
  linear {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
      {L : ℝ≥0} {f : ℂ → X} (hf : LipschitzOnWith L f patch) :
    ∀ᵐ z ∂volume.restrict patch,
      ∃ d ≤ 2, ∃ l : ℂ →L[ℝ] EuclideanSpace ℝ (Fin d),
        HasMDAt f (fun v => ‖l v‖) z ∧ Function.Surjective l ∧
        (∀ j, ‖nib l j‖ ≤ L) ∧
        ∀ g, dirichlet g f z = ∑ j, level (g z) (nib l j)
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
