module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Warrant
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Recital
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Settlement
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.RecitalProof
import OAI.NumberTheory.Langlands.LatticeModifications.Companion
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.LayoutClosure

/-! # Closure of the two toll laws -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

private theorem layouts : HaveLandings ∧ HaveLayout := by
  exact ⟨haveLandings', haveLayout⟩

theorem warrantLaw_supply : WarrantLaw := by
  exact @warrantLaw layouts.1 layouts.2

theorem recitalLaw_supply : RecitalLaw := by
  exact @recitalLaw layouts.2 layouts.1

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
