module

public import OAI.NumberTheory.Langlands.TimeGroup
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.LieTheory.Langlands.SmoothDefs
public import Mathlib.Topology.Algebra.Support

/-!
# Cylindrical tests

Smooth cylindrical functions and tests on the time group of a compact group, as
in P2 §9.1. The Lie levels are all Lie quotients.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TimeGroup

open LieTheory.Langlands

variable {K : Type*} [Group K] [TopologicalSpace K]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth cylindrical function. -/
def CylSmooth (f : TimeGroup K → E) : Prop :=
  ∃ (q : LieQuotient K) (g : TimeGroup q.G → E), Smooth g ∧ f = g ∘ map q.proj

/-- Smooth cylindrical test. -/
structure CylTest (f : TimeGroup K → E) : Prop where
  cylSmooth : CylSmooth f
  hasCompactSupport : HasCompactSupport f

end OAI.NumberTheory.Langlands.TimeGroup
