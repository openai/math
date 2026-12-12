module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.SeamChange
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LipschitzFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ClosedReflection

/-!
# Symmetric comparison and minimality

Statements at the settings used in *Arithmetic estimates*, §C.9:
smooth and triangle surfaces; also comparison on a chart (`ChartPairBounds`)
and piece (`Mesh`). Use ordinarily or on a common finite
trivializing cover, dividing costs and integrals by its degree.
This is formulated with an arbitrary divisor `d`, use 1 in
the ordinary case.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

open MetricMesh

universe u

section

variable {S : Type} {X : Type u} [MetricSpace X] [Space X]

/-- Both comparison inequalities.

Here L, Lr, Lt specify "Lipschitz" (for fields, reals, fractions),
J and J' the costs used to compute the changes, E the Dirichlet energy,
`spin r θ` the energy-weighted integral of twice r², and K the
set where t has to vanish (may be empty).
-/
structure ChordComparison (L : (S → X) → Prop) (Lr : (S → ℝ) → Prop)
    (Lt : (S → I) → Prop) (J J' : (S → X) → ℝ) (E : (S → ℝ) → ℝ)
    (spin : (S → ℝ) → (S → ℝ) → ℝ) (K : Set S) : Prop where
  tilt {θ : S → ℝ} (hl : Lr θ) {t : S → I}
      (hs : ∀ x, (t x : ℝ) = Real.sin (θ x) ^ 2) : Lt t
  regular {f g} (hf : L f) (hg : L g) {t} (ht : Lt t) :
    Lr (gap f g) ∧ Lr (signed f g t) ∧ L (meet f g t)
  pair {f g} (hf : L f) (hg : L g) {t} (ht : Lt t)
      (hz : ∀ x ∈ K, t x = 0) :
    J (meet f g t) - J f + (J' (meet g f t) - J' g) ≤
      (E (signed f g t) - E (gap f g)) / 2
  cut {f g} (hf : L f) (hg : L g) {θ} (hl : Lr θ)
      {t : S → I} (hs : ∀ x, (t x : ℝ) = Real.sin (θ x) ^ 2)
      (hz : ∀ x ∈ K, t x = 0) :
    J (meet f g t) - J f + (J' (meet g f t) - J' g) ≤ spin (gap f g) θ

variable [TopologicalSpace S] [ChartedSpace ℂ S] [WSpace X]

/-- Comparison and minimality for closed surfaces. Uses ordinary
sampling cost or divides all totals by the specified divisor. -/
structure Harmony (L : (S → X) → Prop) (Lr : (S → ℝ) → Prop)
    (Lt : (S → I) → Prop) (E : (S → ℝ) → ℝ)
    (spin : (S → ℝ) → (S → ℝ) → ℝ) (d : ℕ) : Prop where
  melody : ChordComparison L Lr Lt (fun f => due f / d) (fun g => due g / d)
    (fun r => E r / d) (fun r θ => spin r θ / d) ∅
  finite {f} (hf : L f) : cost f ≠ ⊤ ∧ ENNReal.ofReal (due f / d) = cost f / d
  gap_regular {f g} (hf : L f) (hg : L g) : Lr (gap f g)
  minimal {f g} (hf : L f) (hg : L g) (h : Revision f g) :
    E (gap f g) / d ≤ due g / d - due f / d

end

section

variable {S : Type} {ι : Type}

def smoothSpin [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
    (r θ : S → ℝ) : ℝ :=
  ∫ x, r x ^ 2 * 2 ∂power θ

variable {X : Type*}

def rows (p : ι → ℂ → S) (f : S → X) : ι → ℂ → X :=
  fun i => f ∘ p i

def PiecewiseLip [PseudoMetricSpace X] (p : ι → ℂ → S) (f : S → X) : Prop :=
  ∃ L, FaceLip L (rows p f)

/-- We want to read on a compact piece M, or upstairs on
a finite trivializing cover: `g` metric coframes, `p` face maps. -/
def piecewiseTwist (g : Cloth ι) (p : ι → ℂ → S) (r θ : S → ℝ) : ℝ :=
  ∑' i, ∫ z in patch, (r (p i z)) ^ 2 * 2 * dirichlet (g i) (θ ∘ p i) z

end

class PiecewiseMinimality : Prop where
  smooth
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      [MeasurableSpace S] [BorelSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      (d : ℕ) (hd : 0 < d) :
    Harmony (S := S) (X := X) Lip Lip Lip (fun r => (power r).real univ) smoothSpin d

  triangle
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι}
      {p : ι → ℂ → S} (hp : M.Realizes g p)
      (d : ℕ) (hd : 0 < d) :
    Harmony (X := X) (PiecewiseLip p) (PiecewiseLip p) (PiecewiseLip p)
      (fun r => MeshGluing.charge g (rows p r)) (piecewiseTwist g p) d

  piece
      {S : Type} [TopologicalSpace S] [T2Space S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι}
      {p : ι → ℂ → S} (hp : M.Presents p) (hg : Cloth.Smooth g)
      {B C : Form X} (hB : B.Valid) (hC : C.Valid)
      (d : ℕ) (hd : 0 < d) :
    ChordComparison (PiecewiseLip p) (PiecewiseLip p) (PiecewiseLip p)
      (fun f => B.meshJ M g (rows p f) / d) (fun f => C.meshJ M g (rows p f) / d)
      (fun r => MeshGluing.charge g (rows p r) / d) (fun r θ => piecewiseTwist g p r θ / d)
      (seam p M.rim)

  holder
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      (d : ℕ) (hd : 0 < d)
      {f g : S → X} (hf : Hold f) (hg : Hold g) (h : Revision f g) :
    cost f / d ≤ cost g / d

open scoped ContDiff

/-- Additional to MeshCosts/MetricVelocity: integrability of the *weighted* energies;
compatibility of interpolation with isometries/frames. -/
class PairLocalization : Prop where
  smooth
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      [MeasurableSpace S] [BorelSpace S]
      {r θ : S → ℝ} (hr : Lip r) (ht : Lip θ) :
    Integrable (fun x => r x ^ 2 * 2) (power θ)

  triangle
      {g : ℂ → Op} (hg : ContDiffOn ℝ ∞ g patch) (hpos : ∀ z ∈ patch, 0 < (g z).det)
      {r θ : ℂ → ℝ} {K L : ℝ≥0} (hr : LipschitzOnWith K r patch)
      (ht : LipschitzOnWith L θ patch) :
    IntegrableOn (fun z => r z ^ 2 * 2 * dirichlet g θ z) patch

  chart
      {U K : Set ℂ} (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
      {r θ : ℂ → ℝ} (hr : LocallyLipschitzOn U r)
      (ht : LocallyLipschitzOn U θ) :
    IntegrableOn (fun z => r z ^ 2 * 2 * dirichlet 1 θ z) K

  frames
      {S : Type} {X : Type u} [MetricSpace X] [Space X]
      {f g : S → X} {t : S → I}
      {m : X → X} (hm : Isometry m)
      {x y : S} (hf : f y = m (f x)) (hg : g y = m (g x)) (ht : t y = t x) :
    gap f g y = gap f g x ∧
    signed f g t y = signed f g t x ∧
    meet f g t y = m (meet f g t x)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
