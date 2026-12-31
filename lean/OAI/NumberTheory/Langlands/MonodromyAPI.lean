module

public import OAI.NumberTheory.Langlands.FRep

/-!
# Period monodromy statement

Over de Rham representations and arbitrary algebraic coefficient fields.
Closure uses a more specific monodromy theorem for ℚp coefficients.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

/-- p-adic monodromy. -/
class PeriodMonodromy [PeriodRings] : Prop where
  potSt {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [TopologicalSpace G]
      [Field E] [Algebra ℚ_[p] E] [Algebra.IsAlgebraic ℚ_[p] E]
      {i : G →* Gp p} (hi : IsOpen (Set.range i)) (hc : Continuous i)
      {X : FRep E G} (hx : X.DRAdmissible i) :
    X.PotStAdmissible i

theorem FRep.DRAdmissible.potSt [PeriodRings] [PeriodMonodromy]
    {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [TopologicalSpace G]
    [Field E] [Algebra ℚ_[p] E] [Algebra.IsAlgebraic ℚ_[p] E]
    {i : G →* Gp p} {X : FRep E G} (hx : X.DRAdmissible i)
    (hi : IsOpen (Set.range i)) (hc : Continuous i) :
    X.PotStAdmissible i := PeriodMonodromy.potSt hi hc hx

end OAI.NumberTheory.Langlands
