module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CostInequalities

/-!
# Inequality switch

Variants of `Shines` and `Gleams` (identical except `want`
argument). Taking `want := False` lets us express preservation of
the convexity property in isolation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open scoped unitInterval

variable {X : Type*} [MetricSpace X] [WSpace X] [Space X]
  {S T : Type} [TopologicalSpace T]

structure Lit (want : Prop) (B : Form X) {q : T → S} (ρ : deck q →* (X ≃ᵢ X))
    {ι : Type} (M : Mesh ι) (g : Cloth ι) (ℓ : ι → ℂ → T) : Prop where
  convex {f k : T → X} {L R : ℝ≥0}
    (hf : Equivariant ρ f) (hLf : FaceLip L (fun j => f ∘ ℓ j))
    (hk : Equivariant ρ k) (hLk : FaceLip R (fun j => k ∘ ℓ j))
    (t : I) :
    shoot B M g ℓ (fun x => chord (f x) (k x) t) ≤
      (1 - (t : ℝ)) * shoot B M g ℓ f + (t : ℝ) * shoot B M g ℓ k
  mean (ok : want) (F : T → C(Circle, X)) {L : ℝ≥0} (hF : ∀ z, Equivariant ρ (fun x => F x z))
    (hL : FaceLip L (fun j => F ∘ ℓ j)) :
    Integrable (fun z => shoot B M g ℓ (fun x => F x z)) OAI.Analysis.Harmonic.circleMeasure ∧
    shoot B M g ℓ (fun x => wCenter (F x)) ≤
      ∫ z, shoot B M g ℓ (fun x => F x z) ∂OAI.Analysis.Harmonic.circleMeasure

structure ConditionalSurfaceBounds (want : Prop) [ChartedSpace ℂ T] [MeasurableSpace S] (B : Form X)
    {q : T → S} (ρ : deck q →* (X ≃ᵢ X)) : Prop where
  convex {f k : T → X}
    (hf : Equivariant ρ f) (hLf : Lip f) (hk : Equivariant ρ k) (hLk : Lip k)
    (t : I) :
    B.J q (fun x => chord (f x) (k x) t) ≤ (1 - (t : ℝ)) * B.J q f + (t : ℝ) * B.J q k
  mean (ok : want) (F : T → C(Circle, X)) (hF : ∀ z, Equivariant ρ (fun x => F x z)) (hL : Lip F) :
    Integrable (fun z => B.J q (fun x => F x z)) OAI.Analysis.Harmonic.circleMeasure ∧
    B.J q (fun x => wCenter (F x)) ≤ ∫ z, B.J q (fun x => F x z) ∂OAI.Analysis.Harmonic.circleMeasure

variable {q : T → S} {ρ : deck q →* (X ≃ᵢ X)} {B : Form X}
    {ι : Type} {M : Mesh ι} {g : Cloth ι} {ℓ : ι → ℂ → T}

lemma Shines.lit (h : Shines B ρ M g ℓ) : Lit True B ρ M g ℓ :=
  ⟨h.convex, fun _ => h.mean⟩

lemma Lit.shines (h : Lit True B ρ M g ℓ) : Shines B ρ M g ℓ :=
  ⟨h.convex, h.mean trivial⟩

variable [ChartedSpace ℂ T] [MeasurableSpace S]

lemma Gleams.lit (h : Gleams B ρ) : ConditionalSurfaceBounds True B ρ :=
  ⟨h.convex, fun _ => h.mean⟩

lemma ConditionalSurfaceBounds.gleams (h : ConditionalSurfaceBounds True B ρ) : Gleams B ρ :=
  ⟨h.convex, h.mean trivial⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
