module

public import OAI.NumberTheory.Langlands.FRep.LocalHT
public import OAI.NumberTheory.Langlands.LocalWDDefs

/-!
# Invariant-lifting interface

Needed for the flag at polygon contact. At p, WD invariants correspond to
crystalline periods fixed by Frobenius, necessarily already in Fil⁰.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

class InvariantLift [PeriodRings] [LocalWDData] : Prop where
  lift {p : ℕ} [Fact p.Prime] {K : Type}
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)} (hx : X.LocalGeometric)
    (ht : ∀ τ i, i ∈ X.localHT τ → i ≤ 0)
    (h : ∃ v : X.localWD, v ≠ 0 ∧ X.localWD.N v = 0 ∧ ∀ g, X.localWD.r.ρ g v = v) :
    ∃ v : X, v ≠ 0 ∧ ∀ g, X.ρ g v = v

end OAI.NumberTheory.Langlands.WeightMonodromy.Polygon
