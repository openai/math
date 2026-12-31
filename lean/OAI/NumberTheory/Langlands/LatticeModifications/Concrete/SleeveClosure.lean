module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.SleeveTurn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.SleeveWall
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelConcrete
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.SleeveProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HomeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PlainClosure
import OAI.NumberTheory.Langlands.AG.Net.StackClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TunnelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PalmClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SmithClosure
import OAI.NumberTheory.Langlands.AG.NearClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MintingClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open AG Wall Lamp
open scoped AG.Concrete

variable (R : Roster) [ReelBase R] [Subsingleton R.I]

theorem lampSleeves : SleeveTurn R ∧ SleeveWall R := by
  have := smithAPI R
  have := vNearAPI R.k
  have := (carryAPI R.toGround).toEAPI
  have := chowField R.k R.p
  have := lampHomeAPI R
  have := HomeAPI.scan (R := R)
  have := HomeAPI.plateau (R := R)
  have := HomeAPI.blink (R := R)
  exact ⟨sleeveTurn R plainValid, sleeveWall R⟩

@[scoped instance 100]
theorem lampTurn : SleeveTurn R := (lampSleeves R).1

@[scoped instance 100]
theorem lampWall : SleeveWall R := (lampSleeves R).2

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
