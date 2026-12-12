module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.OrientedCost
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# DiskErrorBound: interior error of disk interpolation

Statement for *Arithmetic estimates* §9 (L20981 ff.). We use an explicit divisor `b`
converting distance and cost units in both forms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

structure DiskData {X : Type*} [MetricSpace X] [WSpace X] [Space X]
    (B : Form X) (b : ℝ) (f : ℂ → X) (u : C(Circle, X)) (M : ℝ) : Prop where
  valid : B.Valid
  pos : 0 < b
  lip {z w : ℂ} : z ∈ closedBall 0 1 → w ∈ closedBall 0 1 →
    dist (f z) (f w) / b ≤ M * dist z w
  rim (z : Circle) : f z = u z

/-- Cost in the rescaled units. -/
def rescaledCost {X : Type*} [MetricSpace X] (B : Form X) (b : ℝ) (f : ℂ → X) : ℝ :=
  (∫ z in ball 0 1, B.cost f z) / b ^ 2

class DiskErrorBound.{u,v} : Prop where
  bound :
    ∃ C > (0 : ℝ), ∀ a ∈ Ioo (0 : ℝ) 1, ∃ Ca > (0 : ℝ),
      ∀ {X : Type v} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
        [DiskSpace X] [PureSpace X] {B : Form X} {b : ℝ} {f : ℂ → X} {u : C(Circle, X)} {M : ℝ},
      DiskData B b f u M →
      ∀ ρ ∈ Ioo 0 ((1-a)/2), ∀ z ∈ closedBall 0 a,
        dist (f z) (CAT.fill u z) / b ≤
          Ca * M * ρ + C * Real.sqrt (Real.log (2 / ρ) * rescaledCost B b f)
  approx
    {K : Type u} {l : Filter K} {k : K → ℝ} (hk : Tendsto k l atTop)
    {X : K → Type v} [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
    [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
    {B : ∀ i, Form (X i)} {b : K → ℝ} {f : ∀ i, ℂ → X i} {u : ∀ i, C(Circle, X i)} {c : ℝ}
    (hp : ∀ᶠ i in l, DiskData (B i) (b i) (f i) (u i) (Real.exp (c * k i)))
    (hJ : Tendsto (fun i => k i * rescaledCost (B i) (b i) (f i)) l (𝓝 0))
    {s : Set ℂ} (hs : IsCompact s) (hin : s ⊆ ball 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z ∈ s, dist (f i z) (CAT.fill (u i) z) / b i ≤ ε

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
