module

public import OAI.NumberTheory.Langlands.Schatten.Basic
public import OAI.NumberTheory.Langlands.HilbRepDefs
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open TimeGroup _root_.MeasureTheory Set Filter Topology Schatten
open scoped ContDiff NNReal ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {V : HilbRep (TimeGroup K)}
  {f g : TimeGroup K → ℂ}
  {A : (TimeGroup K → ℂ) → V →L[ℂ] V}
  {T : ℝ}

structure Test (f : TimeGroup K → ℂ) : Prop where
  cont : Continuous f
  supp : HasCompactSupport f

def Box (T : ℝ) (f : TimeGroup K → ℂ) : Prop :=
  ∀ z : TimeGroup K, T < |z.1.toAdd| → f z = 0

abbrev Gauge (K : Type) := (TimeGroup K → ℂ) → ℝ≥0∞

/-- Domination allowing constants depending on support. -/
def Dom (W Q : Gauge K) : Prop :=
  ∀ T, ∃ c : ℝ≥0, ∀ f, Test f → Box T f → Q f ≤ c * W f

def Compare (W Q : Gauge K) : Prop := Dom W Q ∧ Dom Q W

variable (V) in
def tc (A : (TimeGroup K → ℂ) → V →L[ℂ] V) : Gauge K :=
  fun f => eTraceNorm (A f)

structure Average (V : HilbRep (TimeGroup K)) (A : (TimeGroup K → ℂ) → V →L[ℂ] V) :
    Prop where
  unitary : V.Unitary
  eval {f : TimeGroup K → ℂ} : Test f → ∀ x, A f x = ∫ z, f z • V.ρ z⁻¹ x ∂kappa K
  traceClass {f : TimeGroup K → ℂ} : CylTest f → IsTraceClass (A f)

/-- Estimates characterizing nuclearity via a Fourier norm W. -/
structure Criterion (V : HilbRep (TimeGroup K)) (A : (TimeGroup K → ℂ) → V →L[ℂ] V)
    (W : Gauge K) : Prop where
  eval {f : TimeGroup K → ℂ} : Test f → ∀ z, ‖f z‖ₑ ≤ W f
  compare : Compare W (tc V A)
  mul {m : ℝ → ℂ} : ContDiff ℝ ∞ m → Dom W (fun f => W fun z => m z.1.toAdd * f z)



end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
