module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling

/-!
# Reading W maps

Statement interface for *Arithmetic estimates* §C.4, local and conformal properties
of W disks (text after disk interpolation). Universal in any PeriodRelations
W disk space. Also BACKING for meaning of `WeakHarmonic` etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

local notation "B" => ball (0 : ℂ) 1
local notation "D" => closedBall (0 : ℂ) 1

/-- The function agrees locally with a W disk (in some tile,
on some neighborhood, at an interior point). -/
def LocallyFilled {X : Type*} [MetricSpace X] [WSpace X] (f : S → X) (x : S) : Prop :=
  ∃ (c : Tile S) (u : C(Circle, X)), x ∈ c.target ∧ c.symm x ∈ B ∧
    f =ᶠ[𝓝 x] CAT.fill u ∘ c.symm

structure WeakMaps (X : Type*) [MetricSpace X] [WSpace X] : Prop where
  disk (u : C(Circle, X)) :
    (∀ z : Circle, CAT.fill u z = u z) ∧ CAT.fill u 0 = wCenter u ∧
    WeakHarmonic (CAT.fill u) D
  locally {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    (f : S → X) (s : Set S) :
    WeakHarmonic f s ↔ ContinuousOn f s ∧ ∀ x ∈ interior s, LocallyFilled f x
  plane (f : ℂ → X) (s : Set ℂ) :
    WHolo f s ↔ WeakHarmonic f s
  restrict {f : ℂ → X} (hc : ContinuousOn f D) (hi : WeakHarmonic f B) :
    (∃ u : C(Circle, X), ∀ z : Circle, f z = u z) ∧
    ∀ u : C(Circle, X), (∀ z : Circle, f z = u z) → EqOn f (CAT.fill u) D
  pre
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {s : Set S} {t : Set T} {p : T → S}
    (hc : ContinuousOn p t) (hp : ∀ x ∈ interior t, HolAt p x) (hm : MapsTo p t s)
    {f : S → X} (hf : WeakHarmonic f s) : WeakHarmonic (f ∘ p) t
  compare {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {f g : S → X} {s : Set S} (hf : WeakHarmonic f s) (hg : WeakHarmonic g s) :
    SH (fun x => dist (f x) (g x)) s
  closed (A : Set X) :
    WClosed A ↔ ∀ u : C(Circle, X), (∀ z, u z ∈ A) → MapsTo (CAT.fill u) D A

def WeakMapLaws.{u,v} : Prop :=
  (∀ (X : Type u) [MetricSpace X] [WSpace X] [DiskSpace X], WeakMaps X) ∧
  (∀ {X : Type u} [MetricSpace X] [WSpace X] [DiskSpace X]
    {Y : Type v} [MetricSpace Y] [WSpace Y] [DiskSpace Y]
    (f : X → Y) (hf : Continuous f),
    WMap f ↔ ∀ u : C(Circle, X),
      EqOn (f ∘ CAT.fill u) (CAT.fill ⟨f ∘ u, hf.comp u.continuous⟩) D) ∧
  DiskSpace ℝ ∧
  (∀ (f : ℂ → ℝ) (s : Set ℂ), WHolo f s ↔
    ContinuousOn f s ∧ InnerProductSpace.HarmonicOnNhd f (interior s))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
