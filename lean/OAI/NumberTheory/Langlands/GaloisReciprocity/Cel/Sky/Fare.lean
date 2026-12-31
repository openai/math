module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Plays

/-! Pair kernel and per-law fare. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {e : Amp}

def step (e : Amp) (j : ℕ+) : ℝ := j.val * e.val

def coef (e : Amp) (j : ℕ+) : ℝ := e.val * Real.exp (-step e j / 2)

/-- Compact-support pair test. -/
def chord (d : ℝ) (U V : Profile K) (p : K × K) (x : ℝ) :=
  U (ofAdd x, p.1) * V (ofAdd (x+d), p.2)

def tone (d : ℝ) (U V : Profile K) (p : K × K) : ℝ :=
  ∫ x, chord d U V p x

def echo (e : Amp) (j : ℕ+) (m : ProbabilityMeasure (ℤ → K))
    (U V : Profile K) : ℝ :=
  coef e j * ∫ l, tone (step e j) U V (pairMap j l) ∂m.toMeasure

def fare (e : Amp) (J : Finset ℕ+) (m : ProbabilityMeasure (ℤ → K))
    (U V : Profile K) : ℝ :=
  ∑ j ∈ J, (echo e j m U V + echo e j m V U)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
