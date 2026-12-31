module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request
public import OAI.NumberTheory.Langlands.Panel

/-!
# Restriction diagrams with arithmetic parameters

Target `RestrictionThm` (basic version, without wild laws).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

/-- Restriction diagram with valid arithmetic budget and Gaussian panels.
Further laws e.g. the Wild laws may be imposed separately. -/
structure Result (Ω : Type) {K P : GField} (r : Request K P) (c rate : ℝ) where
  C : Ac.{0}
  D : Ac.{0}
  [abelC : Abel C]
  [measuredC : Measured C]
  [completeC : LengthComplete C]
  [abelD : Abel D]
  [measuredD : Measured D]
  [completeD : LengthComplete D]
  diagram : Diagram C r.V r.A K.G
  panel : Panel Ω C D
  valid : diagram.Valid r.world
  bounded : diagram.Bounded r.world (r.budget c)
  rate_eq : panel.rate = rate

attribute [instance] Result.abelC Result.measuredC Result.completeC
  Result.abelD Result.measuredD Result.completeD

/-- Restriction diagrams (basic version). -/
def RestrictionThm : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧
    ∀ {K P : GField} (r : Request K P), r.Valid →
      ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
        Nonempty (Result Ω r c rate)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
