module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CostInequalities

/-!
# The mean inequality alone is enough

For persistence of the mean inequality in isolation as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

def Turn
    {X : Type*} [MetricSpace X] [WSpace X] (B : Form X)
    {S T : Type} [TopologicalSpace T] {q : T → S} (ρ : deck q →* (X ≃ᵢ X))
    {ι : Type} (M : Mesh ι) (g : Cloth ι) (ℓ : ι → ℂ → T) : Prop :=
  ∀ (F : T → C(Circle, X)) ⦃L : ℝ≥0⦄, (∀ z, Equivariant ρ (fun x => F x z)) →
    FaceLip L (fun j => F ∘ ℓ j) →
    shoot B M g ℓ (fun x => wCenter (F x)) ≤
      ∫ z, shoot B M g ℓ (fun x => F x z) ∂OAI.Analysis.Harmonic.circleMeasure

universe u

class Wheel : Prop where
  turn {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {B : Form X} (hB : B.Valid)
    {S T : Type} [TopologicalSpace T] {q : T → S} (ρ : deck q →* (X ≃ᵢ X))
    {ι : Type} [Finite ι] (M : Mesh ι) {g : Cloth ι} (hg : Cloth.Smooth g) (ℓ : ι → ℂ → T) :
    Turn B ρ M g ℓ ↔ Shines B ρ M g ℓ
  integral
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {B : Form X} (hB : B.Valid)
    {T : Type} {ι : Type} [Finite ι] (M : Mesh ι) {g : Cloth ι}
    (hg : Cloth.Smooth g) {ℓ : ι → ℂ → T}
    {F : T → C(Circle, X)} {L : ℝ≥0} (hl : FaceLip L (fun j => F ∘ ℓ j)) :
    Integrable (fun z => shoot B M g ℓ (fun x => F x z)) OAI.Analysis.Harmonic.circleMeasure

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
