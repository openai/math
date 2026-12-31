module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mini
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas

/-! # Mini licence closure -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Supply

attribute [local instance]
  ZenithLaw.proved PIT.Forge.DialLaw.proved haveCastLaw haveCanvasLaw

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {s : ℕ → ℕ} {F : Face} {m : T.Records}

theorem Age.mini {p d} (h : x.Age U p s d F m) : x.Minis U s F m := by
  exact h.vetted_for_minis.minis

theorem Vetted.mini (h : x.Vetted U s F m) : x.Minis U s F m := by
  exact h.minis

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
