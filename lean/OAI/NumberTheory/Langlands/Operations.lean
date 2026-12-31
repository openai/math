module

public import OAI.NumberTheory.Langlands.CompanionsDefs
public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs

/-!
# Companions and the basic operations

Part of P8 prop:companions-operations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

variable [PeriodRings] {F : Type} [Field F] [NumberField F]
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

structure Companions.Operations (X : FRep (QpBar p) (AbsGal F)) (j : AlgClosure ℚ →+* QpBar p)
    (Y : FRep (QpBar q) (AbsGal F)) (j' : AlgClosure ℚ →+* QpBar q) : Prop where
  iso {X' Y'} (i : X.Iso X') (i' : Y.Iso Y') : X'.Companions j Y' j'
  dual : X.dual.Companions j Y.dual j'
  tate (n) : (X.tate n).Companions j (Y.tate n) j'
  prod {X' Y'} (h : Companions X' j Y' j') : (X.prod X').Companions j (Y.prod Y') j'
  tensor {X' Y'} (h : Companions X' j Y' j') : (X.tensor X').Companions j (Y.tensor Y') j'
  galRes {L : Type} [Field L] [NumberField L] (f : ClosureHom F L) :
    (X.galRes f).Companions j (Y.galRes f) j'
  galInd {K : Type} [Field K] [NumberField K] (f : ClosureHom K F) :
    (X.galInd f).Companions j (Y.galInd f) j'

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

class CompanionsOperations [PeriodRings] : Prop where
  result {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
    {j : AlgClosure ℚ →+* QpBar p} {j' : AlgClosure ℚ →+* QpBar q}
    (h : X.Companions j Y j') : FRep.Companions.Operations X j Y j'
  tateLine (F : Type) [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (j : AlgClosure ℚ →+* QpBar p) (j' : AlgClosure ℚ →+* QpBar q) (n) :
    (FRep.tateLine F p n).Companions j (FRep.tateLine F q n) j'

end OAI.NumberTheory.Langlands.GaloisReciprocity

namespace OAI.NumberTheory.Langlands.FRep.Companions

open GaloisReciprocity

theorem operations [PeriodRings] [CompanionsOperations]
    {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
    {j : AlgClosure ℚ →+* QpBar p} {j' : AlgClosure ℚ →+* QpBar q}
    (h : X.Companions j Y j') : Operations X j Y j' :=
  CompanionsOperations.result h

end OAI.NumberTheory.Langlands.FRep.Companions
