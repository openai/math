module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Mint
import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Characterize
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.DG.Db.Closure

/-! Coefficient closures -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fid

theorem profiles :
    DG.Db.Law ∧ BUP.Law ∧ Serre.Available.{0} ∧
    ∀ [DG.Db.Law] [BUP.Law] [Serre.Available.{0}]
      {I : Type} (U : UFrame I) [U.CI] (H : I → Heart), Profile U H := by
  exact ⟨DG.Db.law,BUP.Law.proved,inferInstance,fun U _ H => profile U H⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fid
