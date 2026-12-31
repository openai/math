module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Mint
public import OAI.NumberTheory.Langlands.DG.Db.Quotient
import OAI.NumberTheory.Langlands.DbSplit
import OAI.NumberTheory.Langlands.DG.DGCat.Equiv
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.DG.Db.Closure

/-!
# Rank realization via complexes
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fid

open scoped Ac

open DG _root_.CategoryTheory

variable [Db.Law] [BUP.Law] [Serre.Available.{0}]
    {I : Type} {U : UFrame I} [U.CI] {H : I → Heart}

attribute [local instance] Db.linearA

/-- Also via cpx: quotient map itself a quasi-equivalence. -/
theorem Profile.complexes (h : Profile U H) (rich : ∀ i, Rich (H i)) :
    (Db.π (Heart.step U H).C).h.IsEquivalence ∧
    (Db.π (Heart.step U H).C).QFF := by
  have := roofLaw
  have := Db.base
  have := Db.pi_equiv (h.rank rich).rich.split
  exact ⟨this,DGCat.Obj.qff _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fid
