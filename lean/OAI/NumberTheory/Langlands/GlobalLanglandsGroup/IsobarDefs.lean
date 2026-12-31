module

public import OAI.NumberTheory.Langlands.AutDefs

/-! Unitary isobars as formal multisets. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (F : Type) [Field F] [NumberField F]

/-- Unitary cuspidal representation of positive rank. -/
@[ext] structure TotalCusp where
  rank : ℕ
  ne : rank ≠ 0
  cusp : UCusp F rank

/-- Isobar (unitary summands, zero allowed). -/
abbrev Isobar := Multiset (TotalCusp F)

variable {F} {n : ℕ} [NeZero n] (π : UCusp F n)

namespace TotalCusp

instance (p : TotalCusp F) : NeZero p.rank := ⟨p.ne⟩

def of (π : UCusp F n) : TotalCusp F := ⟨n, NeZero.ne _, π⟩

@[simp] lemma rank_of : (of π).rank = n := rfl

@[simp] lemma of_cusp (p : TotalCusp F) : of p.cusp = p := rfl

@[simp] lemma of_inj (τ : UCusp F n) : of π = of τ ↔ π = τ := by simp [of]

end TotalCusp

namespace Isobar

/-- Singleton. -/
def of (π : UCusp F n) : Isobar F := {TotalCusp.of π}

def rank (I : Isobar F) : ℕ := (I.map TotalCusp.rank).sum

variable (I J : Isobar F) (p : TotalCusp F)

@[simp] lemma rank_zero : rank (0 : Isobar F) = 0 := by simp [rank]

@[simp] lemma rank_add : rank (I + J) = I.rank + J.rank := by simp [rank]

@[simp] lemma rank_cons : rank (p ::ₘ I) = p.rank + I.rank := by simp [rank]

@[simp] lemma rank_singleton : rank {p} = p.rank := by simp [rank]

@[simp] lemma rank_of : rank (of π) = n := rank_singleton _

end Isobar
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
