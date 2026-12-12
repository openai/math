module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.PairedAnnuli
public import OAI.Analysis.Harmonic.Subharmonic
public import OAI.Analysis.Harmonic.CircleMeasure

/-!
# Annular exit laws — claims

*Arithmetic estimates* H8, including statements used in K3.6.
Harmonic measure in its Dirichlet sense; ‘exit’ and ‘exit probability’
refer to that measure, no separate stochastic process is needed.
DiskExit characterization below like the planned general Bay `HasLaw`,
see also earlier Schanuel Subharmonic and the manuscript.

* `exitLaw z` harmonic measure on the boundary as seen from z,
  any interior point. `inner` the inner exit component parametrized
  by phase on a unit circle; `conditioned` the corresponding
  conditional probability on phases.
* Quantitative Harnack comparability on the base annulus at all points
  of modulus c, plus exact mean; the conditioned phase law there is
  thus comparable both ways to angular fraction.
* `twirl` on cover phases, a probability distribution agreeing with the
  conditioned-law **on deck-invariant observables**, itself comparable both
  ways to Places, with factor uniform in cover degree also.

`RingLaw` for each annulus; `ExitTheory` overall.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open MeasureTheory Set Real
open OAI.Analysis.Harmonic (Subharmonic circleMeasure)
open scoped ENNReal NNReal OAI.Analysis.Harmonic

/-- Both comparisons with Places probability, measure inequalities with
the specified factor C. -/
structure WithHaar (ν : Measure Circle) (C : ℝ≥0) : Prop where
  upper : ν ≤ (C : ℝ≥0∞) • OAI.Analysis.Harmonic.circleMeasure
  lower : OAI.Analysis.Harmonic.circleMeasure ≤ (C : ℝ≥0∞) • ν

namespace PairedAnnuli

variable (b : PairedAnnuli)

/-- Annulus harmonic measure. -/
structure IsExit (z : ℂ) (μ : Measure ℂ) : Prop where
  prob : IsProbabilityMeasure μ
  ae : ∀ᵐ w ∂μ, w ∈ frontier b.domain
  mean (f : ℂ → ℝ) (hc : ContinuousOn f (closure b.domain))
    (hp : Subharmonic f b.domain) (hn : Subharmonic (-f) b.domain) :
    ∫ w, f w ∂μ = f z

def exitLaw (z : ℂ) : Measure ℂ :=
  Classical.epsilon (b.IsExit z)

/-- Inner exit probabilities, parametrized by phase. -/
def inner (z : ℂ) : Measure Circle :=
  ((b.exitLaw z).restrict {w | ‖w‖ = b.low}).map (fun w => Circle.exp w.arg)

/-- Normalized to probability. -/
def conditioned (z : ℂ) : Measure Circle :=
  (ENNReal.ofReal (b.depth z))⁻¹ • b.inner z

/-- Conditioned root phase. -/
abbrev inside := b.conditioned b.root

/-- Agreement with the conditional law *after* projection.
This is equivalent to agreement on all deck-insensitive tests. -/
def SameBase (ν : Measure Circle) : Prop :=
  ν.map (fun θ => θ ^ (b.e : ℕ)) =
    b.inside.map (fun θ => θ ^ (b.e : ℕ))

/-- Factor applicable when `S₀` is a valid lower bound. -/
abbrev Φ (S₀ : ℝ) := factor b.c b.c' S₀

structure IsTwirl (ν : Measure Circle) : Prop where
  prob : IsProbabilityMeasure ν
  same : b.SameBase ν
  withHaar {S₀ : ℝ} (hl : exp (-S₀) < b.c) (hs : S₀ ≤ b.S) :
    WithHaar ν (b.Φ S₀)

/-- A probability measure on cover phases agreeing on deck-insensitive
tests and comparable to Places. -/
def twirl : Measure Circle :=
  Classical.epsilon b.IsTwirl

structure RingLaw : Prop where
  exit {z : ℂ} (hz : z ∈ b.domain) :
    b.IsExit z (b.exitLaw z)
  unique {z : ℂ} (hz : z ∈ b.domain) (μ : Measure ℂ) (h : b.IsExit z μ) :
    μ = b.exitLaw z
  project {z : ℂ} (hz : z ∈ b.domain) :
    (b.exitLaw z).map (fun w => w ^ (b.e : ℕ)) =
      b.base.exitLaw (z ^ (b.e : ℕ))
  prob {z : ℂ} (hz : z ∈ b.domain) :
    b.exitLaw z {w | ‖w‖ = b.low} = ENNReal.ofReal (b.depth z)
  inner_phase (z : ℂ) :
    (b.inner z).map b.phase = (b.exitLaw z).restrict {w | ‖w‖ = b.low}
  conditional {z : ℂ} (hz : z ∈ b.domain) :
    IsProbabilityMeasure (b.conditioned z)
  project_conditioned {z : ℂ} (hz : z ∈ b.domain) :
    (b.conditioned z).map (fun θ => θ ^ (b.e : ℕ)) =
      b.base.conditioned (z ^ (b.e : ℕ))
  h_order : b.h * b.S ∈ Icc (log b.c' - log b.c) (-log b.c)
  /-- Comparison between any two points on the c circle, base annulus. -/
  harnack (he : (b.e : ℕ) = 1) {S₀ : ℝ} (hl : exp (-S₀) < b.c)
    (hs : S₀ ≤ b.S) {z w : ℂ} (hz : ‖z‖ = b.c) (hw : ‖w‖ = b.c) :
    b.exitLaw z ≤ (b.Φ S₀ : ℝ≥0∞) • b.exitLaw w
  /-- Angular mean of an inner exit probability. -/
  mean (s : Set Circle) (hs : MeasurableSet s) :
    Measurable (fun θ : Circle => b.inner (b.root * θ) s) ∧
    (∫⁻ θ : Circle, b.inner (b.root * θ) s ∂OAI.Analysis.Harmonic.circleMeasure) =
      ENNReal.ofReal b.h * OAI.Analysis.Harmonic.circleMeasure s
  /-- Conditional law comparable to Places (base). -/
  inside_haar (he : (b.e : ℕ) = 1) {S₀ : ℝ} (hl : exp (-S₀) < b.c) (hs : S₀ ≤ b.S) :
    WithHaar b.inside (b.Φ S₀)
  /-- Replacement for conditional law on cover. -/
  twirl : b.IsTwirl b.twirl
  /-- Agreements on observables. -/
  agree {ν : Measure Circle} (hn : b.SameBase ν)
    {E : Type} [MeasurableSpace E] {f : Circle → E} (hf : Measurable f)
    (hd : ∀ θ θ' : Circle, θ ^ (b.e : ℕ) = θ' ^ (b.e : ℕ) → f θ = f θ') :
    ν.map f = b.inside.map f

end PairedAnnuli

class ExitTheory : Prop where
  ringLaw (b : PairedAnnuli) : b.RingLaw

namespace PairedAnnuli

variable [ExitTheory] (b : PairedAnnuli)

lemma twirl_spec : b.IsTwirl b.twirl := (ExitTheory.ringLaw b).twirl

instance : IsProbabilityMeasure b.twirl := b.twirl_spec.prob

instance : IsProbabilityMeasure (b.conditioned b.root) :=
  (ExitTheory.ringLaw b).conditional b.root_mem

lemma twirlWithHaar {S₀ : ℝ} (hl : exp (-S₀) < b.c) (hs : S₀ ≤ b.S) :
    WithHaar b.twirl (factor b.c b.c' S₀) :=
  b.twirl_spec.withHaar hl hs

end PairedAnnuli

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
