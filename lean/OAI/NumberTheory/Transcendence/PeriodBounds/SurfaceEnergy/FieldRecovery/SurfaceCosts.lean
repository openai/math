module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceMetrics

/-!
# Sampling and closed-surface costs (*Arithmetic estimates*)

Statements for

* §C.7 sampling by holes, including fixed disks, semicontinuity, and degree scaling;
* §C.9 closed-cost submean, convexity, recovery sequence and filled-hole identity;
* §C.9 gauge difference rule.

`fee` and `cost`
are respectively the finite-hole and closed-surface versions of J.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

/-- The exponentially small relative radius at spacing h. -/
def tiny (h : ℝ) : ℝ := Real.exp (-(√h)⁻¹)

section
variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S] {ι : Type}

/-- Common conditions at spacing h and small relative size c; A packages uniform
bounds. -/
structure Net (A h c : ℝ) (P : ι → Port S) : Prop where
  one_le : 1 ≤ A
  pos : 0 < h
  rel : c ∈ Ioc (0 : ℝ) 1
  sep : Pairwise fun i j => h / A ≤ dist (P i).center (P j).center
  cover : ∀ x : S, ∃ i, dist x (P i).center ≤ A * h
  legal : Legal (puff P (Real.log 16))

/-- Holes in conformal coordinates normalized at scale h (Lens), of radius comparable
to c there. I.e. a sampling as in the Sampling lemma. -/
structure Etch (A h c : ℝ) (P : ι → Port S) : Prop extends Net A h c P where
  norm (i : ι) : ∃ r, Lens A h (P i).tile r ∧ (P i).radius ∈ Icc (c / A * r) (A * c * r)

/-- Alternative: two size bounds just for the disk and its enlargement. -/
structure BufferedNet (A h c : ℝ) (P : ι → Port S) : Prop extends Net A h c P where
  inner (i : ι) : closedBall (P i).center (c ^ A * h / A) ⊆ (P i).disk
  outer (i : ι) : ((P i).add (Real.log 16)).disk ⊆
    closedBall (P i).center (A * h * c ^ (1 / A))
end

/-- Claims of Sampling, in uniform form. -/
structure Sampling (S : Type) [MetricSpace S] [ChartedSpace ℂ S]
    (X : Type u) [MetricSpace X] [WSpace X] [Space X] : Prop where
  /-- Arbitrary choice of sampling at (h, tiny h). -/
  limit {C α : ℝ≥0} (pos : 0 < α) {f : S → X} (hf : HolderWith C α f)
    (A : ℝ) (W : Set ℝ≥0∞) (hW : W ∈ 𝓝 (cost f)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (ι : Type) (_ : Finite ι) (P : ι → Port S),
      Etch A h (tiny h) P ∨ BufferedNet A h (tiny h) P →
        ENNReal.ofReal (fee P (sample P f)) ∈ W

  /-- Uniform iterated convergence (thus also for sequences). -/
  iter {C : ℝ≥0} {f : S → X} (hf : LipschitzWith C f)
    (A : ℝ) (W : Set ℝ≥0∞) (hW : W ∈ 𝓝 (cost f)) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ (ι : Type) (_ : Finite ι) (P : ι → Port S),
        Etch A h c P ∨ BufferedNet A h c P →
          ENNReal.ofReal (fee P (sample P f)) ∈ W

  /-- The liminf and limsup formulas explicitly (J h c the sampled cost). -/
  formula {C : ℝ≥0} {f : S → X} (hf : LipschitzWith C f)
    (A : ℝ) (J : ℝ → ℝ → ℝ≥0∞)
    (hJ : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), Etch A h c P ∧
        J h c = ENNReal.ofReal (fee P (sample P f))) :
    Tendsto (fun c => liminf (J · c) (𝓝[>] 0)) (𝓝[>] 0) (𝓝 (cost f)) ∧
    Tendsto (fun c => limsup (J · c) (𝓝[>] 0)) (𝓝[>] 0) (𝓝 (cost f))

  /-- Liminf bound: every strict lower test wins uniformly. -/
  lower {f : S → X} (hf : Continuous f)
    {r : ℝ≥0∞} (hr : r < cost f) (A B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (h c : ℝ), h < δ → |Real.log c| ≤ B / √h →
      ∀ (ι : Type) (_ : Finite ι) (P : ι → Port S), Etch A h c P ∨ BufferedNet A h c P →
      ∀ a : ι → X, (∀ i, dist (a i) (sample P f i) ≤ δ) →
      r < ENNReal.ofReal (fee P a)

/-- §C.7: sampling theorem, including existence of samplings at all sufficiently
small spacings. -/
class ExistenceOfSamples : Prop where
  exists_etch {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (ht : Tape S) :
    ∃ A c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ c ∈ Ioc 0 c₀,
      ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), Etch A h c P
  sampling
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      (ht : Tape S) : Sampling S X
  lsc
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] :
      LowerSemicontinuous fun f : C(S, X) => cost (f : S → X)

/-- More laws on the closed surface. Unlike `Sampling`, these need no reference metric
even for the statements: Hölder can be tested in conformal charts. -/
structure CostBounds (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [CompactSpace S]
    (X : Type u) [MetricSpace X] [WSpace X] [Space X] : Prop where
  fee_le {ι : Type} [Finite ι] {P : ι → Port S} (hp : Legal P)
    {f : S → X} (hf : Hold f) (a : ι → X) (ha : ∀ i, EqOn f (fun _ => a i) (P i).disk) :
    ENNReal.ofReal (fee P a) ≤ cost f
  bound {ι : Type} [Finite ι] {P : ι → Port S} {w : ℝ} (hw : 0 < w) (hp : Legal (puff P w))
    {f : S → X} (hf : Hold f) (a : ι → X) (M : ι → ℝ)
    (ha : ∀ i, ∀ x ∈ ((P i).add w).disk, dist (f x) (a i) ≤ M i) :
    ENNReal.ofReal (fee P a) ≤ cost f + ENNReal.ofReal ((Real.pi / w) * ∑' i, (M i) ^ 2)
  filled {ι : Type} [Finite ι] {P : ι → Port S} (hp : Legal P)
    {a : ι → X} {u : S → X} (hu : Filled P a u) :
    cost u = ENNReal.ofReal (fee P a)
  const (a : X) :
    cost (fun _ : S => a) = 0

  convex {f g : S → X} (hf : Hold f) (hg : Hold g) (t : I) :
    cost (fun x => chord (f x) (g x) t) ≤
      ENNReal.ofReal (1 - t) * cost f + ENNReal.ofReal t * cost g
  mean (F : S → C(Circle, X)) (hf : Hold F) :
    cost (fun x => wCenter (F x)) ≤ ∫⁻ z, cost (fun x => F x z) ∂OAI.Analysis.Harmonic.circleMeasure

/-- Fixed disks, filled solution, convexity, disk submean comparison. -/
class SurfaceCosts : Prop where
  temper
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] :
      CostBounds S X

/-- Degree rule, including disjoint union. Even allowing constant components.
The degree convention asks exactly for total fiber cardinal d away from finitely
many points (each individual preimage finite there). -/
class Course : Prop where
  many
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {ι : Type} [Finite ι] {T : ι → Type}
      [∀ i, TopologicalSpace (T i)] [∀ i, ChartedSpace ℂ (T i)]
      [∀ i, IsSurface (T i)] [∀ i, CompactSpace (T i)]
      {p : ∀ i, T i → S} (hp : ∀ i, Hol (p i))
      {d : ℕ} (hd : ∀ᶠ x in cofinite,
        (∀ i, (p i ⁻¹' {x}).Finite) ∧ (∑' i, (p i ⁻¹' {x}).ncard) = d)
      {f : S → X} (hf : Hold f) :
      ∑' i, cost (f ∘ p i) = (d : ℝ≥0∞) * cost f

  pull
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {p : T → S} (hp : Hol p)
      {d : ℕ} (hd : ∀ᶠ x in cofinite, (p ⁻¹' {x}).Finite ∧ (p ⁻¹' {x}).ncard = d)
      {f : S → X} (hf : Hold f) :
      cost (f ∘ p) = (d : ℝ≥0∞) * cost f

/-- A tracking estimate for use in Reflection. -/
class Tracking : Prop where
  tracks (A h δ : ℝ) (hA : 1 ≤ A) (hh : 0 < h) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {ι : Type} [Finite ι] {P : ι → Port S} (_hp : Legal P)
      (_round : Round S A h)
      (_net : ∀ x, ∃ (i : ι) (γ : ℝ → S), γ 0 = x ∧ LipschitzOnWith 2 γ (Icc 0 1) ∧
        closedBall (γ 1) δ ⊆ (P i).disk)
      {L : ℝ} (_L : 0 ≤ L) (f : S → X) (_hf : Continuous f)
      (_osc : ∀ x y, dist x y ≤ A * h → dist (f x) (f y) ≤ L)
      {a : ι → X} (_ha : ∀ i, ∀ x ∈ (P i).disk, dist (f x) (a i) ≤ L)
      {u : S → X} (_hu : Filled P a u) (x : S),
      dist (u x) (f x) ≤ C * L

section
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Equivariant configuration under a symmetry of S. -/
def Invariant {ι : Type} (P : ι → Port S) (g : S ≃ₜ S) : Prop :=
  ∀ i, ∃ j, g (P i).center = (P j).center ∧ g '' (P i).disk = (P j).disk

/-- Global finite set of symmetries. -/
structure Crew (H : Subgroup (S ≃ₜ S)) : Prop where
  fin : (H : Set (S ≃ₜ S)).Finite
  hol (g : S ≃ₜ S) : g ∈ H → Hol g
end

/-- Equivariant recovery on closed Riemann surfaces. -/
class Spray : Prop where
  array
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (ht : Tame S)
      {H : Subgroup (S ≃ₜ S)} (hH : Crew H)
      (E : Set S) (hE : E.Finite) :
    ∃ A : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), Etch A h (tiny h) P ∧
        Loaded P ∧ (∀ g ∈ H, Invariant P g) ∧
        ∀ i, Disjoint E ((P i).add (Real.log 16)).disk

  recover
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {H : Subgroup (S ≃ₜ S)} (hH : Crew H)
      {f : S → X} (hf : Hold f) :
    ∃ u : ℕ → S → X, (∀ n, Lip (u n)) ∧
      TendstoUniformly u f atTop ∧ Tendsto (fun n => cost (u n)) atTop (𝓝 (cost f)) ∧
      ∀ g ∈ H, ∀ a : X → X, Isometry a → WMap a → (∀ z, f (g z) = a (f z)) →
        ∀ n z, u n (g z) = a (u n z)

universe v

section
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {X : Type u} {Y : Type v}
  [MetricSpace X] [WSpace X] [Space X] [MetricSpace Y] [WSpace Y]

/-- Test family for gauge comparisons: filled solutions on certain configurations,
with values sampled from the interpolation. -/
def Trial (f f' : S → X) {ι : Type} (P : ι → Port S) (u : S → X) : Prop :=
  ∃ t : I, Filled P (fun i => chord (sample P f i) (sample P f' i) t) u

/-- A gauge on a region V. Ω is any chosen class of configurations to test. -/
structure LocalGauge
    (Ω : (ι : Type) → [Finite ι] → (ι → Port S) → Prop)
    (f f' : S → X) (g g' : S → Y)
    (V : Set S) (G : S → X → Y) : Prop where
  op : IsOpen V
  rigid (z : S) (hz : z ∈ V) :
    Isometry (G z) ∧ WMap (G z) ∧ G z (f z) = g z ∧ G z (f' z) = g' z
  tests : ∀ (ι : Type) [Finite ι] (P : ι → Port S), Legal P → Loaded P → Ω ι P →
    ∀ u, Trial f f' P u → WeakHarmonic (fun z => G z (u z)) (V ∩ ocean P)

  control : ∃ (t : Tile S) (_ : V ⊆ t.target) (C α : ℝ≥0), 0 < α ∧
    ∀ a ∈ f '' V ∪ f' '' V, HolderOnWith C α
      (fun z => G (t z) a) (t.source ∩ t ⁻¹' V)

structure Notes
    (Ω : (ι : Type) → [Finite ι] → (ι → Port S) → Prop)
    (f f' : S → X) (g g' : S → Y) : Prop where
  hold : Hold f ∧ Hold f' ∧ Hold g ∧ Hold g'
  support : ∃ K : Set S, IsCompact K ∧ EqOn f f' Kᶜ ∧ EqOn g g' Kᶜ ∧
    ∀ x ∈ K, ∃ V G, x ∈ V ∧ LocalGauge Ω f f' g g' V G

end

/-- Gauge difference rule (§C.9). The first version needs tests only on some family
of exponentially sampling configurations; the second doesn't use an explicit metric,
and needs tests only on configurations invariant under a finite group of symmetries
(e.g. on the fixed trivializing cover). -/
class Score : Prop where
  gauge
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [Nonempty Y] [DiskSpace Y] [PureSpace Y]
      {f f' : S → X} {g g' : S → Y}
      (Ω : (ι : Type) → [Finite ι] → (ι → Port S) → Prop)
      (hn : Notes Ω f f' g g')
      (ht : Tame S)
      (A : ℝ) (ha : ∃ᶠ h in 𝓝[>] (0 : ℝ),
        ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), Etch A h (tiny h) P ∧ Ω ι P) :
      cost g' + cost f = cost g + cost f'

  rule
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [Nonempty Y] [DiskSpace Y] [PureSpace Y]
      {f f' : S → X} {g g' : S → Y}
      {H : Subgroup (S ≃ₜ S)} (hH : Crew H)
      (hn : Notes (fun _ _ P => ∀ k ∈ H, Invariant P k) f f' g g') :
      cost g' + cost f = cost g + cost f'

/-- Similarity and change of trivialization. -/
class Arch : Prop where
  post
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [Nonempty Y] [DiskSpace Y] [PureSpace Y]
      {f : S → X} (hf : Hold f)
      (a : S → X → Y) (ha : IsLocallyConstant a)
      (iso : ∀ z, Isometry (a z)) (w : ∀ z, WMap (a z)) :
      cost (fun z => a z (f z)) = cost f
  similarity
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [Nonempty Y] [DiskSpace Y] [PureSpace Y]
      {f : S → X} (hf : Hold f)
      (a : X → Y) (s : ℝ) (hs : 0 < s)
      (hd : ∀ x y, dist (a x) (a y) = s * dist x y) (hw : WMap a) :
      cost (a ∘ f) = ENNReal.ofReal (s ^ 2) * cost f

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
