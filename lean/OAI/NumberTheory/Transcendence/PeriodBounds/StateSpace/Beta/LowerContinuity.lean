module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Tariff

/-!
# Lower semicontinuity for field costs

*Arithmetic estimates* §E.9, common regularity budget. Specializing to families parametrized
by the circle includes the measurability and integrability for use with the
W-submean inequality. Bounds by twice Dirichlet energy: see MeshCosts faces
and SurfaceMetric solvent.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Expo

open SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence.Schanuel ENNReal NNReal

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
open MeasureTheory

structure UniformLowerEstimate (Ω : Expo p) (b : Ω.Budget)
    {X : Type*} [MetricSpace X]
    (ρ : deck p →* (X ≃ᵢ X)) (B : Form X) : Prop where
  bound : ∃ K : ℝ, ∀ ⦃f⦄, Equivariant ρ f → Ω.Span b f → Ω.J B f ∈ Set.Icc 0 K
  lower {f : ℕ → T → X} {h : T → X}
      (ef : ∀ n, Equivariant ρ (f n)) (sf : ∀ n, Ω.Span b (f n))
      (eh : Equivariant ρ h) (sh : Ω.Span b h)
      (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (h x))) :
    ∀ r < Ω.J B h, ∀ᶠ n in atTop, r < Ω.J B (f n)

class CostSemicontinuity.{u} : Prop where
  casts {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
      (Ω : Expo p) (b : Ω.Budget)
      {X : Type u} [MetricSpace X] [CompleteSpace X] [Nonempty X]
      [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
      {ρ : deck p →* (X ≃ᵢ X)} {B : Form X}
      (hB : B.Valid) (hm : ∀ γ, B.MapsTo B (ρ γ)) :
    UniformLowerEstimate Ω b ρ B
  loops {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
      {Ω : Expo p} {b : Ω.Budget}
      {X : Type u} [MetricSpace X]
      {ρ : deck p →* (X ≃ᵢ X)} {B : Form X} (d : UniformLowerEstimate Ω b ρ B)
      {f : Circle → T → X} (ef : ∀ z, Equivariant ρ (f z))
      (sf : ∀ z, Ω.Span b (f z)) (cf : ∀ x, Continuous (fun z => f z x)) :
    Measurable (fun z => Ω.J B (f z)) ∧ Integrable (fun z => Ω.J B (f z)) OAI.Analysis.Harmonic.circleMeasure

end OAI.NumberTheory.Transcendence.PeriodBounds.Expo
