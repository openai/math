module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Core
public import OAI.NumberTheory.Langlands.MotionReg
public import OAI.NumberTheory.Langlands.MotionMeasure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open FundamentalCurve TimeGroup _root_.MeasureTheory Set Filter _root_.Topology Schatten
open scoped ContDiff NNReal ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
  {V : HilbRep (TimeGroup K)}
  {f g : TimeGroup K → ℂ}
  {A : (TimeGroup K → ℂ) → V →L[ℂ] V}
  {T : ℝ}

/-- The regularization runs for this normalized profile, off a null set
(possibly depending on the profile). -/
structure Admits (f : TimeGroup K → ℂ) : Prop where
  ae : ∀ᵐ x ∂placeMeasure K, Integrable (regSub x.rational f) x.symContact
  int : Integrable (fun x => x.reg f) (placeMeasure K)

def regNorm : Gauge K :=
  fun f => ∫⁻ x, ‖x.reg f‖ₑ ∂placeMeasure K

def total (f : TimeGroup K → ℂ) : ℂ :=
  ∫ x, x.reg f ∂placeMeasure K

def DiagonalBound (W : Gauge K) [Wave K] : Prop :=
  Dom W (fun f => ∫⁻ z in {z | |z.1.toAdd| < 1/2}, ‖f z - f 1‖ₑ ∂Wave.omega K)

structure Extension (V : HilbRep (TimeGroup K)) (A : (TimeGroup K → ℂ) → V →L[ℂ] V)
    (W : Gauge K) (pole : TimeGroup K → ℂ) : Prop where
  bound : Dom W regNorm
  admits {f : TimeGroup K → ℂ} : Test f → IsTraceClass (A f) → Admits f
  formula {f : TimeGroup K → ℂ} : Test f → IsTraceClass (A f) →
    total f = (∫ z, pole z * f z ∂kappa K) - trace (A f)



end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
