module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Spec


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Effective

variable {n : Type} [DecidableEq n] [Fintype n]
variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- Stability even over the original field. -/
def StableOverBase (X : Sys K n) : Prop :=
  ∀ (p : Nat.Primes) (σ : GK K), X.rhoAdic p σ ∈ Set.range (rationalize p)

/-- Conclusion on any system, forgetting the algorithm. -/
structure AdelicResult (X : Sys K n) : Prop where
  /-- One may always take a suitable basis; in fact one giving
      stability over the original field. -/
  stable : ∃ s : GL n ℚ, StableOverBase (framed X s) ∧ Stable (framed X s)
  /-- For any such basis there is an exact image description. -/
  description (s : GL n ℚ) (h : Stable (framed X s)) :
    ∃ r, CorrectFor (framed X s) r

/-- The adelic image theorem: uniform algorithm on expressions
(as for the relation-ideal algorithm), even an algorithm with period
input, and existence assertions on geometric systems. -/
structure Package (geo : GeoPred) (seed : SysData) : Prop where
  algorithm : Algorithm seed
  period : FromPeriod geo
  result : AllSys geo (fun _ _ _ _ _ X => AdelicResult X)

end OAI.NumberTheory.Transcendence.MumfordTate.J
