module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.ClosedEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CostInequalities

/-!
# Disk formulation for glowing fields

Reading the **mean** conclusions of MeshCosts glow in
the hypotheses of *Arithmetic estimates* §C.9 (whole W disk). Both
triangle Lipschitz and smooth Lipschitz versions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

open MeshCosts
universe u

/-- The real-valued submean conclusion, including integrability. -/
structure RealMean (o : ℂ) (r : ℝ) (j : ℂ → ℝ) : Prop where
  integrable : Integrable (fun z : Circle => j (o + r * (z : ℂ))) OAI.Analysis.Harmonic.circleMeasure
  le : j o ≤ ∫ z : Circle, j (o + r * (z : ℂ)) ∂OAI.Analysis.Harmonic.circleMeasure

/-- Forward disk readings of MeshCosts glow. -/
structure DiskSubmean : Prop where
  mesh
      {S : Type} [TopologicalSpace S]
      {U : Type} [TopologicalSpace U] {q : U → S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      {ι : Type} {M : Mesh ι} {g : Cloth ι} {ℓ : ι → ℂ → U}
      {ρ : deck q →* (X ≃ᵢ X)} {B : Form X}
      (h : Shines B ρ M g ℓ)
      {o : ℂ} {r : ℝ} (hr : 0 < r) {F : ℂ → U → X}
      (hw : ∀ x, WHolo (F · x) (closedBall o r))
      {L : ℝ≥0}
      (hf : ∀ z ∈ closedBall o r, Equivariant ρ (F z) ∧ FaceLip L (branchFace (F z) ℓ)) :
    RealMean o r (fun z => shoot B M g ℓ (F z))
  smooth
      {S : Type} [TopologicalSpace S] [MeasurableSpace S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] {q : U → S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      {ρ : deck q →* (X ≃ᵢ X)} {B : Form X}
      (h : Gleams B ρ)
      {o : ℂ} {r : ℝ} (hr : 0 < r) {F : ℂ → U → X}
      (hw : ∀ x, WHolo (F · x) (closedBall o r))
      (hl : DiskVariation (closedBall o r) F)
      (hf : ∀ z ∈ closedBall o r, Equivariant ρ (F z)) :
    RealMean o r (fun z => B.J q (F z))
  holder
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U]
      {X : Type u} [PseudoMetricSpace X]
      {f : U → X} (hf : Lip f) :
    Hold f
  family
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U]
      {X : Type u} [MetricSpace X]
      {D : Set ℂ} [CompactSpace D] (F : ℂ → U → X) :
    (DiskVariation D F → ∀ z ∈ D, Lip (F z)) ∧
    ((∀ x, ContinuousOn (F · x) D) → ∃ A : U → C(D, X),
      (∀ x (z : D), A x z = F z x) ∧
      (DiskVariation D F ↔ Lip A))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
