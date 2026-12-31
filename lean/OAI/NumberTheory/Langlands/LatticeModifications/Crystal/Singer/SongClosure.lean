module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Water
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Arena.Account

/-! Solving the Singer arena. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

universe u

theorem proficient : Proficient.{u} water := by
  constructor
  intro d k hd hk T ht I C _ _ _ _ _ _ _ _ _ n S _ _ _ _ U R x y z hs hx hy hz hr hr' ha
  refine water_pass ht hs hr' hz ?_
  intro α _ c G hg
  obtain ⟨r⟩ := ha G hg
  exact r.credit hg c

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
