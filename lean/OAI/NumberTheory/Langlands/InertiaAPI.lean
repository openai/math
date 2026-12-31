module

public import OAI.NumberTheory.Langlands.FRep.LocalHT
public import OAI.NumberTheory.Langlands.FRep.Unramified

/-!
# Finite inertia when all Hodge–Tate labels vanish
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands


/-- Separate consequence using Sen's finite inertia criterion. -/
class GeoInertiaAPI [PeriodRings] : Prop where
  finite_inertia {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal K)}
      (h : X.LocalGeometric) (hp : (resChar K).val = p)
      (h0 : ∀ τ n, n ∈ X.localHT τ → n = 0) :
    (X.ρ '' (AbsGal.inertia K : Set (AbsGal K))).Finite

namespace FRep.LocalGeometric
export GeoInertiaAPI (finite_inertia)
end FRep.LocalGeometric

end OAI.NumberTheory.Langlands
