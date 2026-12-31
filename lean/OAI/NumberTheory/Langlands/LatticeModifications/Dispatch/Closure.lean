module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Ready.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Spicy
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Cork
import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Pleasant
import OAI.NumberTheory.Langlands.LatticeModifications.BrineClosure

/-!
Closure for
* menu on ordinary accepted crown,
* detector given menu and stage.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {q : Nat.Primes}

theorem spicy (l : S.Scope q) : Spicy l := by
  have : HaveLocale := haveLocale
  have := brineAPI l
  exact cork l

variable [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K}

theorem ready (H : Fleet R q) (l : S.Scope q) : Ready H l := by
  have : HaveTrajectory := haveTrajectory
  have : ShellAPI := ShellProof.shellAPI
  exact pleasant H l

end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
