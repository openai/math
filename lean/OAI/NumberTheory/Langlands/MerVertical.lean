module

public import OAI.NumberTheory.Langlands.MerRegular

/-!
# Vertical growth of meromorphic functions

We work at the two ends of a set specified by real part. Growth conditions include
regularity at sufficiently high absolute imaginary part.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Filter Set

/-- The joint end filter of a vertical strip. -/
def verticalEnd (s : Set ℝ) : Filter ℂ :=
  𝓟 {z | z.re ∈ s} ⊓ comap (fun z ↦ |z.im|) atTop

namespace Mer

/-- Eventual vertical bound including regularity. -/
def VerticalBound (f : Mer) (s : Set ℝ) (k : ℤ) : Prop :=
  ∀ᶠ z in verticalEnd s, f ∈ Reg z ∧ ‖f z‖ ≤ |z.im| ^ k

def IsVerticalPolyOn (f : Mer) (s : Set ℝ) : Prop := ∃ k, f.VerticalBound s k

def IsVerticalRapidOn (f : Mer) (s : Set ℝ) : Prop := ∀ k, f.VerticalBound s k

/-- Polynomial growth on each vertical strip as absolute imaginary part tends
to infinity. -/
def IsVerticalPoly (f : Mer) : Prop := ∀ a b, f.IsVerticalPolyOn (Icc a b)

/-- Rapid decrease on each vertical strip as absolute imaginary part tends
to infinity. -/
def IsVerticalRapid (f : Mer) : Prop := ∀ a b, f.IsVerticalRapidOn (Icc a b)

end Mer

end OAI.NumberTheory.Langlands
