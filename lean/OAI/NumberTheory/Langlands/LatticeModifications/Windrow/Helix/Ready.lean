module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Helix.Layer
import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Assemble
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.CloseSift
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEval
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.CloseYield

/-! # Full Roller ready -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Helix

open DG _root_.CategoryTheory Supply PIT Emission Bonus FullTest Pair.Illum Wisp
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {F : Face} {c : Seal.Mode} {D₀ : Tale.Dress f U F c}
  {g : Pattern D₀} (d : Spool f U)
  {s : ℕ → ℕ} (u : Supplies g s)
  {π : (I → Tokens) → Prop} (a : (stock (port g) π).Arsenal s)
  {e : (port g).Extension} (cert : e.Certified) {z : (port g).Sibling c e}
  {loose : Bool} (w : WatchB (port g) π loose s g.gauge.ink z)


theorem ready {p k} (age : D₀.y.Age U p s k F D₀.m) :
    (layer d u a cert w).Ready := by
  have := haveCanvasLaw
  have := interop
  refine assembled d u a cert w age ((port g).unity age) ((port g).glider age) ?_
  have r := (port g).run age a cert z
  cases loose with
  | false => exact r.strict
  | true => exact r.loose

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Helix
