module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Palette
import OAI.NumberTheory.RankCircuits.XL.Seed.Dress
import OAI.NumberTheory.RankCircuits.XL.Seed.Scouts

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

theorem swoop : Ells ∧ Scout ∧ North.Chebot := by
  have := fillElls
  have := fillScout
  exact ⟨fillElls,this,fillChebot⟩
