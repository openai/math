module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.RadialValues
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# W disks with measurable boundary data

Specifications for solving with finite-range data and passing estimates
to disks with radial boundary values (*Arithmetic estimates* §F6).

Main statement: `BoundaryData`.
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory OAI.Analysis.Harmonic

local notation "𝔻" => ball (0:ℂ) 1
local notation "m" => OAI.Analysis.Harmonic.circleMeasure

structure Simple {X : Type*} [MetricSpace X] (b : Circle → X) : Prop where
  finite : (range b).Finite
  meas : AEStronglyMeasurable b OAI.Analysis.Harmonic.circleMeasure

section
variable {X : Type*} [MetricSpace X] [WSpace X]

/-- A bounded W disk with specified measurable boundary. -/
structure Solves (u : ℂ → X) (b : Circle → X) : Prop extends Trace u b where
  holo : WHolo u 𝔻

open scoped Classical in
def disk (b : Circle → X) : ℂ → X :=
  if h : ∃ u, Solves u b then h.choose else fun _ => b 1

def center (b : Circle → X) : X := disk b 0

end

def chords {X : Type*} [MetricSpace X] [Space X] (s : Set X) : Set X :=
  {z | ∃ x ∈ s, ∃ y ∈ s, ∃ t, z = chord x y t}

structure Solvers (X : Type*) [MetricSpace X] [WSpace X] [Space X] : Prop where
  aeLeb {b : Circle → X} (hb : Simple b) : ∀ᵐ ζ ∂m, LebPoint b ζ
  approx {b : Circle → X} (hb : Simple b) :
    ∃ c : ℕ → C(Circle, X),
      Bornology.IsBounded (chords (range b)) ∧
      (∀ n ζ, c n ζ ∈ chords (range b)) ∧
      Tendsto (fun n => ∫ ζ, dist (c n ζ) (b ζ) ∂m) atTop (𝓝 0)

  solves {b : Circle → X} (hb : Simple b) : Solves (disk b) b
  converges {b : Circle → X} (hb : Simple b) {c : ℕ → C(Circle, X)}
      (hc : Tendsto (fun n => ∫ ζ, dist (c n ζ) (b ζ) ∂m) atTop (𝓝 0))
      {K} (hK : IsCompact K) (h : K ⊆ 𝔻) :
    TendstoUniformlyOn (fun n => fill (c n)) (disk b) atTop K
  radial {b : Circle → X} (hb : Simple b) {ζ} (hζ : LebPoint b ζ) :
    Radial (disk b) ζ (b ζ)
  mem {b : Circle → X} (hb : Simple b) {s} (hs : IsClosed s) (hw : WClosed s)
      (hs' : chords (range b) ⊆ s) :
    MapsTo (disk b) 𝔻 s
  unique {u v : ℂ → X} {b} (hu : Solves u b) (hv : Solves v b) : EqOn u v 𝔻
  poisson {u v : ℂ → X} {b c} (hu : Solves u b) (hv : Solves v c) {z} (hz : z ∈ 𝔻) :
    dist (u z) (v z) ≤ ∫ ζ, kernel z ζ * dist (b ζ) (c ζ) ∂m
  distance {u v : ℂ → X} {b c} (hu : Solves u b) (hv : Solves v c) :
    dist (u 0) (v 0) ≤ ∫ ζ, dist (b ζ) (c ζ) ∂m

  gauge {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
      {b : Circle → X} (hb : Simple b) {f : ℂ → P} {a}
      (hf : Trace f a) (hd : DifferentiableOn ℂ f 𝔻)
      (g : X → P → ℝ) (npos : ∀ x y, 0 ≤ g x y)
      {L : ℝ} (lip : ∀ x x' y, |g x y - g x' y| ≤ L * dist x x')
      (cont : ∀ x ∈ range b, Continuous (g x))
      (price : ∀ (c : C(Circle,X)), (∀ ζ, c ζ ∈ chords (range b)) →
        ∀ (q : ℂ → P), AnalyticOnNhd ℂ q (closedBall 0 1) →
          g (fill c 0) (q 0) ≤ ∫ ζ, g (c ζ) (q ζ) ∂m) :
    Integrable (fun ζ => g (b ζ) (a ζ)) m ∧ g (center b) (f 0) ≤ ∫ ζ, g (b ζ) (a ζ) ∂m

  vary {P : Type} [MetricSpace P] {f : ℂ → P} {a K}
      (hf : Trace f a) (hK : IsCompact K) (hmem : MapsTo f 𝔻 K)
      {u : ℂ → X} {b} (hu : Solves u b)
      (g : P → X ≃ᵢ X)
      (somewhere : ∀ x ∈ K, ∃ y, ContinuousWithinAt (fun p => g p y) K x)
      (hc : ∀ᵐ ζ ∂m, ContinuousWithinAt (fun x => g x (b ζ)) K (a ζ))
      (hv : WHolo (fun z => g (f z) (u z)) 𝔻) :
    Solves (fun z => g (f z) (u z)) (fun ζ => g (a ζ) (b ζ))

universe u

class MeasurableDiskLaws : Prop where
  fatou {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ}
      (hf : DifferentiableOn ℂ f 𝔻) (hb : Bornology.IsBounded (f '' 𝔻)) :
    ∃ a, Trace f a
  mean {u : ℂ → ℝ} {b} (h : Trace u b) (hu : OAI.Analysis.Harmonic.Subharmonic u 𝔻) :
    u 0 ≤ ∫ ζ, b ζ ∂m
  poisson {u : ℂ → ℝ} {b} (h : Trace u b) (hu : OAI.Analysis.Harmonic.Subharmonic u 𝔻) :
    Integrable b m ∧ ∀ z ∈ 𝔻, u z ≤ ∫ ζ, kernel z ζ * b ζ ∂m

/-- Boundary data API incl. *Arithmetic estimates* §F6. -/
class Edge : Prop where
  solvers {X : Type u} [MetricSpace X] [Space X] [WSpace X]
    [DiskSpace X] [CompleteSpace X] : Solvers X

/-- W disks with finite-range measurable boundary. -/
def BoundaryData.{u'} : Prop := MeasurableDiskLaws ∧ Edge.{u'}

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
