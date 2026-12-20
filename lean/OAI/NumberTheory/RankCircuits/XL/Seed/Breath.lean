module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Etch
public import OAI.NumberTheory.RankCircuits.XL.Seed.Defect
public import OAI.NumberTheory.RankCircuits.XL.Seed.Soft

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-- A congruence group with clear H¹ and no kernel for our
archimedean marking. -/
structure Breath (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) where
  U : AddSubgroup (Token K)
  stable : tokens.Stable U
  calm : ∀ x ∈ U, Calm S x.raw
  open_ball : ∃ r > 0, ∀ x : Token K, Soft S r (x.raw - 1) → x ∈ U
  rises (Q : Subgroup (Deck K)) : (tokens.sub stable).Clear Q
  faithful : ∀ x : Scroll K, x.1 ∈ U → divAdd x.1 = 0 → etch x = 0 → x = 0

variable {K : Type} [Field K] [NumberField K]
variable {S : Finset Nat.Primes}

def Breath.action (b : Breath K S) : Dance (Deck K) b.U :=
  tokens.sub b.stable

def Breath.Thin (b : Breath K S) (r : ℝ) : Prop :=
  ∀ x ∈ b.U, Soft S r (x.raw - 1)
