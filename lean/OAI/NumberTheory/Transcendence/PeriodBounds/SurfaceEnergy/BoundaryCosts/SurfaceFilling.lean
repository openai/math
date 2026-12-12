module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling

/-!
# Filling a surface with holes: results and estimates

For *Arithmetic estimates* §C, varying CAT(0) interpolation targets. This statement module
records results toward (and including) the uniform collar estimates of Lemma C.8.
They need only disk interpolation, not energy. We include a general variant
for controlling interleaving distance via call bounds.

Main API: given `Water` and a legal port configuration, use
`Water.supply hP X`. No loadedness assumption; some estimates/identities
restricted to the components with data (`bay`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

/-- A test for closeness (at a threshold): nonpositivity of a submean function
of two values and that threshold. Need not be symmetric. -/
structure Tester {X : Type*} [MetricSpace X] [WSpace X] (c : X → X → ℝ → ℝ) : Prop where
  continuous : Continuous (fun p : X × X × ℝ => c p.1 p.2.1 p.2.2)
  average (u v : C(Circle, X)) (r : C(Circle, ℝ)) :
    c (wCenter u) (wCenter v) (wCenter r) ≤ ∫ z, c (u z) (v z) (r z) ∂OAI.Analysis.Harmonic.circleMeasure
  anti (x y : X) : Antitone (c x y)
  self (x : X) : c x x 0 ≤ 0

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

/-- Ordinary and tested collar estimates for all targets at a given level,
with uniform constants. -/
structure Calm.{u} (P : ι → Port S) (h C : ℝ) : Prop where
  tested {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
    {c : X → X → ℝ → ℝ} (hc : Tester c)
    {a : ι → X} {f : S → X} (hf : Filled P a f)
    {D : ℝ} (hD : 0 ≤ D) (ha : ∀ i j, c (a i) (a j) D ≤ 0)
    (i : ι) {s : ℝ} (hs : s ∈ Icc 0 h) (z : Circle) :
    c (a i) (f ((P i).read s z)) (C * D * s) ≤ 0 ∧
    c (f ((P i).read s z)) (a i) (C * D * s) ≤ 0 ∧
    ∀ w, c (f ((P i).read s z)) (f ((P i).read s w)) (C * D * s * dist z w) ≤ 0
  ordinary {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
    {a : ι → X} {f : S → X} (hf : Filled P a f)
    {D : ℝ} (ha : ∀ i j, dist (a i) (a j) ≤ D)
    (i : ι) {s : ℝ} (hs : s ∈ Icc 0 h) (z : Circle) :
    dist (f ((P i).read s z)) (a i) ≤ C * D * s ∧
    (∀ w, dist (f ((P i).read s z)) (f ((P i).read s w)) ≤ C * D * s * dist z w) ∧
    ∀ t ∈ Ioc s h, dist (f ((P i).read s z))
      (chord (a i) (f ((P i).read t z)) (step (s / t))) ≤ C * D * s * t

/-- Results about fillings for one port configuration in one target. -/
structure PriceExtension (P : ι → Port S)
    (X : Type*) [MetricSpace X] [WSpace X] [Space X] [Nonempty X] : Prop where
  solve (a : ι → X) : Filled P a (SurfaceEnergy.fill P a)
  ball {a : ι → X} {p : X} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, dist (a i) p ≤ M) :
    ∃ f, Filled P a f ∧ ∀ x, dist (f x) p ≤ M
  twist {a : ι → X} {f : S → X} (hf : Filled P a f)
    {g : S → X → X} (hl : IsLocallyConstant g) (hw : ∀ x, WMap (g x)) :
    Filled P (fun i => g (P i).center (a i)) (fun x => g x (f x))
  unique {a : ι → X} {f g : S → X} (hf : Filled P a f) (hg : Filled P a g) :
    EqOn f g (bay P)
  compare {a b : ι → X} {f g : S → X} (hf : Filled P a f) (hg : Filled P b g)
    {d : ι → ℝ} {r : S → ℝ} (hr : Filled P d r) (h : ∀ i, dist (a i) (b i) ≤ d i) :
    ∀ x ∈ bay P, dist (f x) (g x) ≤ r x
  max {a : ι → X} {f : S → X} (hf : Filled P a f)
    {p : X} {M : ℝ} (h : ∀ i, dist (a i) p ≤ M) :
    ∀ x ∈ bay P, dist (f x) p ≤ M
  lip {a : ι → X} {f : S → X} (hf : Filled P a f) : Lip f
  natural {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {κ : Type} [Finite κ] {Q : κ → Port T} (hQ : Legal Q)
    {a : ι → X} {b : κ → X} {f : S → X} {g : T → X} (hf : Filled P a f) (hg : Filled Q b g)
    {p : S → T} (hp : Hol p) (h : MapsTo p (ocean P) (ocean Q))
    {α : X → X} (hα : WMap α)
    (hm : ∀ i, ∃ j, MapsTo p (P i).disk (Q j).disk ∧ α (a i) = b j) :
    EqOn (α ∘ f) (g ∘ p) (bay P)
  mem {a : ι → X} {f : S → X} (hf : Filled P a f)
    {s : Set X} (hc : IsClosed s) (hv : Geoconvex s) (hw : WClosed s) (ha : ∀ i, a i ∈ s) :
    MapsTo f (bay P) s
  force_continuous {a : ι → X} {f : S → X} (hf : Filled P a f)
    (i : ι) (y : X) : Continuous (force f (P i) (a i) y)
  speed_continuous {a : ι → X} {f : S → X} (hf : Filled P a f)
    (i : ι) : Continuous (speed f (P i) (a i))
  force_limit {a : ι → X} {f : S → X} (hf : Filled P a f)
    (i : ι) (y : X) (z : Circle) :
    Tendsto (fun s =>
      let b := chord (a i) y (step s)
      let q := f ((P i).read s z)
      (dist (a i) q ^ 2 + dist (a i) b ^ 2 - dist b q ^ 2) / (2 * s ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (force f (P i) (a i) y z))
  speed_limit {a : ι → X} {f : S → X} (hf : Filled P a f)
    (i : ι) (z : Circle) :
    Tendsto (fun s => dist (a i) (f ((P i).read s z)) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (speed f (P i) (a i) z))
  flux_bound {a : ι → X} {f : S → X} (hf : Filled P a f)
    {i : ι} {w : ℝ} (hw : Width P i w)
    {M : ℝ} (hm : ∀ z, dist (a i) (f ((P i).read w z)) ≤ M)
    (y : X) :
    |flux f (P i) (a i) y| ≤ 2 * Real.pi * dist (a i) y * M / w
  flux_compare {a : ι → X} {f : S → X} (hf : Filled P a f)
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
    {κ : Type} [Finite κ] {Q : κ → Port T} (hQ : Legal Q)
    {b : κ → X} {g : T → X} (hg : Filled Q b g)
    {i : ι} {j : κ} {w : ℝ} (hw : Width P i w) (hw' : Width Q j w)
    {α : X → X} (hα : WMap α) (hiso : Isometry α) (he : α (a i) = b j)
    {M : ℝ} (hm : ∀ z, dist (α (f ((P i).read w z))) (g ((Q j).read w z)) ≤ M)
    (y : X) :
    |flux f (P i) (a i) y - flux g (Q j) (b j) (α y)| ≤
      2 * Real.pi * dist (a i) y * M / w

/-- Water: existence and estimates. -/
class Water.{u} : Prop where
  supply
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    (X : Type u) [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
    [Nonempty X] :
    PriceExtension P X
  calm
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P) :
    ∃ h C : ℝ, 0 < h ∧ 0 < C ∧
      ∀ r : ι → ℝ, (∀ i, |r i| ≤ h) →
        Legal (puff (widen P r) h) ∧ Calm.{u} (widen P r) h C
  equi
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    (t : Tile S) (z : ℂ) (hz : z ∈ t.source) :
    ∃ C : ℝ, 0 < C ∧ ∃ k ∈ 𝓝 z,
      ∀ {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
        {c : X → X → ℝ → ℝ}, Tester c →
        ∀ {a : ι → X} {f : S → X}, Filled P a f →
        ∀ D : ℝ, 0 ≤ D → (∀ i j, c (a i) (a j) D ≤ 0) →
          ∀ x ∈ k, ∀ y ∈ k, c (f (t x)) (f (t y)) (C * D * dist x y) ≤ 0

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
