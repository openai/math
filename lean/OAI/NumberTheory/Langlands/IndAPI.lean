module

public import OAI.NumberTheory.Langlands.FRep.LocalGeometric.ResAPI
public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs
public import OAI.NumberTheory.Langlands.WD.WDInd

/-! WD realization and induction (API). -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open LocalWeil

class LocalWDIndAPI [PeriodRings] [LocalWDData] : Prop where
  localWD_galInd {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    {X : FRep (QpBar p) (AbsGal L)} (hX : X.LocalGeometric)
    (f : ClosureHom K L) [f.galMap.toMonoidHom.range.FiniteIndex] (hf : Isometry f.base) :
    (X.galInd f).localWD.Iso (X.localWD.ind _ (compatible_map f hf.continuous)
      (isOpenEmbedding_map f hf.continuous).isOpenMap)

namespace FRep.LocalGeometric

export LocalWDIndAPI (localWD_galInd)

end FRep.LocalGeometric
end OAI.NumberTheory.Langlands
