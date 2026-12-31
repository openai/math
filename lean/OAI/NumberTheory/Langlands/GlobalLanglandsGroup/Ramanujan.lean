module

public import OAI.NumberTheory.Langlands.Tempered
public import OAI.NumberTheory.Langlands.AutCore
public import Mathlib.Data.ENat.Basic

/-! Ramanujan conjecture over number fields. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

/-- All unitary cusps over `F` of ranks at most `N` are tempered everywhere. -/
def Ramanujan (F : Type) [Field F] [NumberField F] (N : ℕ∞) : Prop :=
  ∀ (n : ℕ) [NeZero n], n ≤ N → ∀ π : UCusp F n, π.loc.Tempered
