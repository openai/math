module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.Pi

/-! P1 tensor:measurements. Tests, samples, measurements, models. -/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Support

open Finset MeasureTheory Filter
open scoped Classical Topology


/-- Each test has an interval of possible values. -/
structure Tests (ι : Type*) where
  lo : ι → ℝ
  hi : ι → ℝ

variable {ι : Type*} (T : Tests ι)

abbrev Tests.Val (i : ι) := ↥(Set.Icc (T.lo i) (T.hi i))

/-- Distributions for all tests at a single sample. -/
abbrev Sample := ∀ i, FiniteMeasure (T.Val i)

def reading (s : Sample T) (i : ι) : ℝ := ∫ x : T.Val i, (x : ℝ) ∂(s i)

def mass (s : Sample T) (i : ι) : ℝ := (s i).mass

/-- Bound on the masses. -/
def Cap (B : ℝ) (s : Sample T) : Prop := ∀ i, mass T s i ≤ B

variable {n : ℕ}

abbrev Tests.Draw (L : Fin n → ι) := ∀ a, T.Val (L a)

def draws (L : Fin n → ι) (s : Sample T) : Measure (T.Draw L) :=
  Measure.pi fun a => (s (L a)).toMeasure

instance (L : Fin n → ι) (s : Sample T) : IsFiniteMeasure (draws T L s) := by
  unfold draws
  infer_instance

def tally (L : Fin n → ι) (keep : Fin n → Bool) (x : T.Draw L) : ℝ :=
  ∑ a, if keep a then (x a : ℝ) else 0

/-- Convolution (repetitions allowed) always at the same sample.
Keep only selected occurrences; others retain mass at 0. -/
def distribution (L : Fin n → ι) (keep : Fin n → Bool) (s : Sample T) : Measure ℝ :=
  (draws T L s).map (tally T L keep)

instance (L : Fin n → ι) (keep : Fin n → Bool) (s : Sample T) :
    IsFiniteMeasure (distribution T L keep s) := by
  unfold distribution; infer_instance

/-- Raw measurement with any profile. -/
def raw (L : Fin n → ι) (keep : Fin n → Bool) (f : ℝ → ℝ) (s : Sample T) : ℝ :=
  ∫ x, f x ∂distribution T L keep s

inductive Shape
| total
| first
| hinge (c : ℝ)

def Shape.eval : Shape → ℝ → ℝ
| .total => fun _ => 1
| .first => fun x => x
| .hinge c => fun x => max 0 (x - c)

structure Measurement (ι : Type*) where
  n : ℕ
  list : Fin n → ι
  keep : Fin n → Bool
  shape : Shape

def observe (q : Measurement ι) : Sample T → ℝ :=
  raw T q.list q.keep q.shape.eval

/-- A probability space and measurable tests (weak measurability suffices). -/
structure Model (Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  sample : Ω → Sample T
  meas : ∀ i (f : T.Val i → ℝ), Continuous f →
    Measurable fun ω => ∫ x, f x ∂(sample ω i)

attribute [instance] Model.prob

variable {T} {Ω : Type*} [MeasurableSpace Ω]

def Model.read (P : Model T Ω) (ω : Ω) : ι → ℝ :=
  reading T (P.sample ω)

def Model.capped (P : Model T Ω) (B : ℝ) : Prop := ∀ᵐ ω ∂P.law, Cap T B (P.sample ω)

def Model.mean (P : Model T Ω) (q : Measurement ι) : ℝ :=
  ∫ ω, observe T q (P.sample ω) ∂P.law

variable [TopologicalSpace Ω]

def Model.ofContinuous [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sample : Ω → Sample T) (hc : Continuous sample) : Model T Ω where
  law := μ
  prob := inferInstance
  sample := sample
  meas i f hf :=
    ((FiniteMeasure.continuous_integral_continuousMap (⟨f, hf⟩ : C(T.Val i, ℝ))).comp
      ((continuous_apply _).comp hc)).measurable

lemma Model.continuous_read (P : Model T Ω) (hc : Continuous P.sample) :
    Continuous P.read :=
  continuous_pi fun i =>
    (FiniteMeasure.continuous_integral_continuousMap
      (⟨_, continuous_subtype_val⟩ : C(T.Val i, ℝ))).comp ((continuous_apply _).comp hc)

lemma Model.continuous_mass (P : Model T Ω) (hc : Continuous P.sample) (i : ι) :
    Continuous (fun ω => mass T (P.sample ω) i) :=
  (FiniteMeasure.continuous_mass.comp ((continuous_apply i).comp hc)).subtype_val

end OAI.NumberTheory.Langlands.Tensor.Support
