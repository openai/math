module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.FieldCore
public import Mathlib.Data.Nat.Prime.Defs

/-! Places and weights. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

/-- Ordinary places and relation constraints. -/
structure Ports (C : Type) [TopologicalSpace C] where
  omitted : Set Nat.Primes
  Place : Type
  p : Place → Nat.Primes
  good : ∀ v, p v ∉ omitted
  above : Nat.Primes → Finset Place
  mem : ∀ v q, v ∈ above q ↔ p v = q
  wt : Place → ℝ
  nonneg : ∀ v, 0 ≤ wt v
  total : ∀ q ∉ omitted, ∑ v ∈ above q, wt v = 1
  links : Place → Links C

variable {C : Type} [TopologicalSpace C]

def Ports.e (D : Ports C) (v : D.Place) : Amp :=
  ⟨Real.log (D.p v), Real.log_pos (by exact_mod_cast (D.p v).property.one_lt)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
