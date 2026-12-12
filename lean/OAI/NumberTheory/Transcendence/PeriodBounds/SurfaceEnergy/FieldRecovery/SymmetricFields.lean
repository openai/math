module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.OrientedCost

/-!
# Symmetric comparison and local minimality

Statements for *Arithmetic estimates* §C.9. This file: closed smooth surfaces and the chart version.
Triangle cases separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

section
variable {S : Type} {X : Type u} [MetricSpace X]

def gap (f g : S → X) : S → ℝ := fun x => dist (f x) (g x)

def signed (f g : S → X) (t : S → I) : S → ℝ :=
  fun x => (1 - 2 * (t x : ℝ)) * gap f g x

def meet [Space X] (f g : S → X) (t : S → I) : S → X :=
  fun x => chord (f x) (g x) (t x)
end

section
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The support condition of local minimality. -/
def Revision {X : Type u} [MetricSpace X] [WSpace X] (f g : S → X) : Prop :=
  ∃ U K, IsOpen U ∧ IsCompact K ∧ K ⊆ U ∧ WeakHarmonic f U ∧ EqOn g f Kᶜ

/-- Real cost, for Lipschitz fields when finiteness is guaranteed. -/
def due {X : Type u} [MetricSpace X] [WSpace X] [Space X] (f : S → X) : ℝ :=
  (cost f).toReal

/-- Dirichlet measure of a scalar field. -/
def power [MeasurableSpace S] (h : S → ℝ) : Measure S :=
  paste (dirichlet 1) id h
end

/-- Closed smooth surface inequalities. -/
structure Duo (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
    (X : Type u) [MetricSpace X] [WSpace X] [Space X] : Prop where
  finite {f : S → X} (hf : Lip f) : cost f ≠ ⊤
  pair {f g : S → X} (hf : Lip f) (hg : Lip g) {t : S → I} (ht : Lip t) :
    due (meet f g t) + due (meet g f t) - due f - due g ≤
      (((power (signed f g t)).real univ) - (power (gap f g)).real univ) / 2
  cut {f g : S → X} (hf : Lip f) (hg : Lip g) {θ : S → ℝ} (hl : Lip θ)
      {t : S → I} (ht : ∀ x, (t x : ℝ) = Real.sin (θ x) ^ 2) :
    due (meet f g t) + due (meet g f t) - due f - due g ≤
      ∫ x, gap f g x ^ 2 * 2 ∂power θ
  minimal {f g : S → X} (hf : Lip f) (hg : Lip g) (h : Revision f g) :
    (power (gap f g)).real univ ≤ due g - due f
  contract {f g : S → X} (hf : Lip f) (hg : Lip g) {t : S → I} (ht : Lip t)
      (hc : ∀ x y, dist (signed f g t x) (signed f g t y) ≤ dist (gap f g x) (gap f g y)) :
    due (meet f g t) + due (meet g f t) ≤ due f + due g

/-- Change in a local cost on a compact subset of the plane. -/
def diff {X : Type u} [MetricSpace X] (B : Form X) (K : Set ℂ) (f g : ℂ → X) : ℝ :=
  (∫ z in K, B.cost g z) - ∫ z in K, B.cost f z

/-- Symmetric comparison for changes supported on K in a chart U. -/
structure ChartPairBounds (X : Type u) [MetricSpace X] [WSpace X] [Space X]
    (U K : Set ℂ) : Prop where
  pair {B C : Form X} (hB : B.Valid) (hC : C.Valid) {f g : ℂ → X}
      (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g)
      {t : ℂ → I} (ht : LocallyLipschitzOn U t) (hz : ∀ z ∈ U \ K, t z = 0) :
    diff B K f (meet f g t) + diff C K g (meet g f t) ≤
      (energy 1 (signed f g t) K - energy 1 (gap f g) K) / 2
  cut {B C : Form X} (hB : B.Valid) (hC : C.Valid) {f g : ℂ → X}
      (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g)
      {θ : ℂ → ℝ} (hl : LocallyLipschitzOn U θ)
      {t : ℂ → I} (ht : ∀ z ∈ U, (t z : ℝ) = Real.sin (θ z) ^ 2)
      (hz : ∀ z ∈ U \ K, t z = 0) :
    diff B K f (meet f g t) + diff C K g (meet g f t) ≤
      ∫ z in K, gap f g z ^ 2 * 2 * dirichlet 1 θ z
  minimal {B : Form X} (hB : B.Valid) {f g : ℂ → X}
      (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g)
      (hw : WHolo f U) (h : EqOn g f (U \ K)) :
    energy 1 (gap f g) K ≤ diff B K f g

class PairedData : Prop where
  closed
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      [MeasurableSpace S] [BorelSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] :
    Duo S X
  chart
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {U K : Set ℂ} (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) :
    ChartPairBounds X U K

/-- Local minimality with just Hölder. -/
class Rest : Prop where
  nondecrease
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {f g : S → X} (hf : Hold f) (hg : Hold g) (h : Revision f g) :
    cost f ≤ cost g

/-- Auxiliary sewing of replacements in a chart. -/
class Echo : Prop where
  tile (K : Set ℂ) (hk : IsCompact K) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
      (_ : IsSurface S) (_ : CompactSpace S) (t : Tile S), K ⊆ t.source

  extend
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [Space X] [Nonempty X]
      {U K : Set ℂ} (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
      (t : Tile S) (ht : K ⊆ t.source)
      {f : ℂ → X} (hf : LocallyLipschitzOn U f) :
    ∃ F : S → X, Lip F ∧ ∀ z ∈ K, F ∘ t =ᶠ[𝓝 z] f

  replace
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {U K : Set ℂ} (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
      (t : Tile S) (ht : K ⊆ t.source)
      {f g : ℂ → X} (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g)
      (h : EqOn g f (U \ K))
      {F : S → X} (hl : Lip F) (hm : ∀ z ∈ K, F ∘ t =ᶠ[𝓝 z] f) :
    ∃ G : S → X, Lip G ∧ EqOn G F (t '' K)ᶜ ∧
      (∀ z ∈ K, G ∘ t =ᶠ[𝓝 z] g) ∧
      ∀ B : Form X, B.Valid → due G - due F = diff B K f g

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
