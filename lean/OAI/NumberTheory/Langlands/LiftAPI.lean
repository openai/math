module

public import OAI.NumberTheory.Langlands.FRep.LocalHT

/-!
# Using an arbitrary p-adic lift
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands


class GeoLiftAPI [PeriodRings] : Prop where
  localGeometric_iff {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal K)}
      (c : ClosureHom ℚ_[p] K) (hc : Isometry c.base) :
    X.LocalGeometric ↔ X.IsContinuous ∧ X.DRAdmissible c.galMap.toMonoidHom
  localHT_eq {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal K)}
      (h : X.LocalGeometric) (c : ClosureHom ℚ_[p] K) (hc : Isometry c.base)
      (τ : PEmbedding p K) :
    X.localHT τ = X.htLabels c.galMap.toMonoidHom (c.labelEquiv hc τ)

namespace FRep
export GeoLiftAPI (localGeometric_iff)
namespace LocalGeometric
export GeoLiftAPI (localHT_eq)
end LocalGeometric
end FRep

end OAI.NumberTheory.Langlands
