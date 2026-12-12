module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ChartLifts

/-!
# Cost inequalities

Predicates on a flat bundle with given compatible primitive, for
*Arithmetic estimates* §C.9 (operations building inherited bundles).

`MaxwellEstimates`: for the given bundle (over its fixed base) and *any* triangulation
of that base as closed oriented triangle surface, convexity along
segments between Lipschitz fields, and W-submean property for uniformly
Lipschitz families.

`Gleams`: the same inequalities in the smooth case (orientation and conformal
structure given on base).

We use the `deck` model of flat bundles, with a fixed cover throughout, e.g.
take a universal cover.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped ENNReal NNReal unitInterval

variable {X : Type*} [MetricSpace X] [WSpace X] [Space X]
  {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

/-- Compatibility of monodromy. -/
structure Braid (B : Form X) {q : T → S} (ρ : deck q →* (X ≃ᵢ X)) : Prop where
  space (γ) : WMap (ρ γ)
  form (γ) : B.MapsTo B (ρ γ)

/-- Triangulated total for a field upstairs. -/
def shoot (B : Form X) {ι : Type} (M : Mesh ι) (g : Cloth ι) (ℓ : ι → ℂ → T) (f : T → X) : ℝ :=
  B.meshJ M g (fun j => f ∘ ℓ j)

structure Shines (B : Form X) {q : T → S} (ρ : deck q →* (X ≃ᵢ X))
    {ι : Type} (M : Mesh ι) (g : Cloth ι) (ℓ : ι → ℂ → T) : Prop where
  convex {f k : T → X} {L R : ℝ≥0}
    (hf : Equivariant ρ f) (hLf : FaceLip L (fun j => f ∘ ℓ j))
    (hk : Equivariant ρ k) (hLk : FaceLip R (fun j => k ∘ ℓ j))
    (t : I) :
    shoot B M g ℓ (fun x => chord (f x) (k x) t) ≤
      (1 - (t : ℝ)) * shoot B M g ℓ f + (t : ℝ) * shoot B M g ℓ k
  mean (F : T → C(Circle, X)) {L : ℝ≥0} (hF : ∀ z, Equivariant ρ (fun x => F x z))
    (hL : FaceLip L (fun j => F ∘ ℓ j)) :
    Integrable (fun z => shoot B M g ℓ (fun x => F x z)) OAI.Analysis.Harmonic.circleMeasure ∧
    shoot B M g ℓ (fun x => wCenter (F x)) ≤
      ∫ z, shoot B M g ℓ (fun x => F x z) ∂OAI.Analysis.Harmonic.circleMeasure

def MaxwellEstimates (B : Form X) {q : T → S} (ρ : deck q →* (X ≃ᵢ X)) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃M : Mesh ι⦄ ⦃g : Cloth ι⦄ ⦃p : ι → ℂ → S⦄ ⦃ℓ : ι → ℂ → T⦄,
    M.Closed → Cloth.Smooth g → M.Presents p → Lifts p q ℓ →
    Shines B ρ M g ℓ

structure Gleams [ChartedSpace ℂ T] [MeasurableSpace S] (B : Form X)
    {q : T → S} (ρ : deck q →* (X ≃ᵢ X)) : Prop where
  convex {f k : T → X}
    (hf : Equivariant ρ f) (hLf : Lip f) (hk : Equivariant ρ k) (hLk : Lip k)
    (t : I) :
    B.J q (fun x => chord (f x) (k x) t) ≤ (1 - (t : ℝ)) * B.J q f + (t : ℝ) * B.J q k
  mean (F : T → C(Circle, X)) (hF : ∀ z, Equivariant ρ (fun x => F x z)) (hL : Lip F) :
    Integrable (fun z => B.J q (fun x => F x z)) OAI.Analysis.Harmonic.circleMeasure ∧
    B.J q (fun x => wCenter (F x)) ≤ ∫ z, B.J q (fun x => F x z) ∂OAI.Analysis.Harmonic.circleMeasure

universe u

class Gleam : Prop where
  smooth
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {q : T → S} {B : Form X} {ρ : deck q →* (X ≃ᵢ X)} :
    Reg q → Hol q → B.Valid → Braid B ρ → MaxwellEstimates B ρ → Gleams B ρ

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
