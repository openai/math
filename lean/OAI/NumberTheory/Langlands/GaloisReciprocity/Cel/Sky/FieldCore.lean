module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Read
public import OAI.NumberTheory.Langlands.Profile.Basic
public import Mathlib.Data.PNat.Basic

/-! Geometry and labels. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K] {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]

/-- Cell label map. -/
structure Label (K C : Type) [TopologicalSpace K] [TopologicalSpace C] where
  mark : K → C
  onto : Function.Surjective mark
  cont : Continuous mark

attribute [fun_prop] Label.cont

structure Links (C : Type) [TopologicalSpace C] where
  edge : ℕ+ → Set (C × C)
  closed : ∀ j, IsClosed (edge j)

/-- Slope on leg i at offset z. -/
def tick (e : Amp) (i : ℤ) (z : ℝ) := i * e.val + z

/-- Slopes of a leg. -/
def band (e : Amp) (i : ℤ) : Set ℝ := Set.Ico (tick e i 0) (tick e i e.val)

/-- Slopes of legs I. -/
def box (e : Amp) (I : Finset ℤ) : Set ℝ := ⋃ i ∈ I, band e i

/-- Total mass at cap A. -/
def capacity (e A : Amp) (I : Finset ℤ) : ℝ := I.card * e.val * A.val

/-- Profile under the cap. -/
structure Fits (e A : Amp) (I : Finset ℤ) (f : Profile K) : Prop where
  bound : ∀ z, f z ≤ A.val
  supp : ∀ z, z.1.toAdd ∉ box e I → f z = 0

/-- Contact (also used diagonally). -/
def contact (e : Amp) (i j : ℤ) (z : ℝ) :=
  e.val * Real.exp (min (tick e i z) (tick e j z))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
