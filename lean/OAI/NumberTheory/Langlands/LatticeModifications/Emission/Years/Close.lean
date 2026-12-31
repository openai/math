module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Earned
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseHall
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEden
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Closure

/-! # Licence closure -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Supply

attribute [local instance]
  ZenithLaw.proved PIT.Forge.DialLaw.proved haveCastLaw haveCanvasLaw
  haveHallLaw haveEdenLaw Bonus.law FullTest.paintLaw

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {s : ℕ → ℕ} {F : Face} {m : T.Records}

/-- Licence: provenance of sealing at any station. -/
theorem Age.licence {p d} (h : x.Age U p s d F m) :
    x.Earned U s F m := by
  exact h.earns

theorem Vetted.licence (h : x.Vetted U s F m) :
    x.Domestic U s F m := by
  exact h.exhibit

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
