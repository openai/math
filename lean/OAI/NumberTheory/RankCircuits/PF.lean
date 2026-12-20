module

public import OAI.NumberTheory.RankCircuits.PF.Separate
import OAI.NumberTheory.RankCircuits.PriceGeometry.Assembly

public section
namespace OAI.NumberTheory.RankCircuits.PF

theorem exists_formula {S : Scene} (h : S.ModularPrices)
    (K : Type) [Field K] [NumberField K] : Nonempty (Formula S K) := by
  let := Geo.geometry
  obtain ⟨M⟩ := atlas h
  obtain ⟨m⟩ := M.moment (K := K)
  exact m.formula

end OAI.NumberTheory.RankCircuits.PF
