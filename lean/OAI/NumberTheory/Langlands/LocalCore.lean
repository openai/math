module

public import OAI.NumberTheory.Langlands.DepthBasic
public import OAI.NumberTheory.Langlands.AbelLength
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Evaluations of window lengths

This is the core structure of a local model (Paper 1, §3) in the central case,
agnostic to any product operations. The subobject-completeness axiom is separate,
`LengthComplete`. The arithmetic models at ordinary places have central structure
via scalar families trivializing the shifts.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory

universe u

/-- The non-tensorial part of the window/local model data. -/
class LocalCore (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] where
  Ω : Type u
  [top : TopologicalSpace Ω]
  [meas : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  [t2 : T2Space Ω]
  [compact : CompactSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  [regular : μ.Regular]
  [pos : μ.IsOpenPosMeasure]
  ev : Ω → Length C ℝ
  continuous : ∀ X : C, Continuous (fun e => ev e X)
  mean : ∀ X : C, (∫ e, ev e X ∂μ) = len C X
  torsion : ∀ X : C, ∃ d, tau d X = 0
  /-- Uniform bound on initial profiles. -/
  bounded : ∀ X : C, ∃ K, ∀ e t, 0 ≤ t → (ev e).sb (tau t X).ker ≤ K*t

variable (C : Ac) [Abel C] [TauDepth C] [Measured C] [LocalCore C]

def Eval : Type _ := LocalCore.Ω (C := C)

instance : TopologicalSpace (Eval C) := LocalCore.top
instance : MeasurableSpace (Eval C) := LocalCore.meas
instance : BorelSpace (Eval C) := LocalCore.borel
instance : T2Space (Eval C) := LocalCore.t2
instance : CompactSpace (Eval C) := LocalCore.compact

def evalLaw : Measure (Eval C) := LocalCore.μ
instance : IsProbabilityMeasure (evalLaw C) := LocalCore.prob
instance : (evalLaw C).Regular := LocalCore.regular
instance : (evalLaw C).IsOpenPosMeasure := LocalCore.pos

variable {C}

/-- Evaluated length. -/
def evlen (e : Eval C) : Length C ℝ := LocalCore.ev e

theorem continuous_evlen (X : C) : Continuous (fun e => evlen e X) :=
  LocalCore.continuous X

theorem integral_evlen (X : C) : (∫ e, evlen e X ∂evalLaw C) = len C X :=
  LocalCore.mean X

theorem bounded_evlen (X : C) :
    ∃ K, ∀ e t, 0 ≤ t → (evlen e).sb (tau t X).ker ≤ K*t :=
  LocalCore.bounded X

/-- Bundled category with evaluation data (no tensor structure or
completeness stipulated in this type). -/
structure LocalModel where
  C : Ac
  [abel : Abel C]
  [tau : TauDepth C]
  [measured : Measured C]
  [core : LocalCore C]

attribute [instance] LocalModel.abel LocalModel.tau LocalModel.measured LocalModel.core

end OAI.NumberTheory.Langlands
