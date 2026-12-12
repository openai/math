module

public import OAI.NumberTheory.Transcendence.Eff.AlgDefs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs

/-! # Effectiveness: matrices, units, ZMod representations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w
variable {m : Type u} {n : Type v} {R : Type w} [ERep m] [ERep n] [ERep R]

/-- Represent by indexed access, like ordinary functions. Reducible here so
that `eff` tactics recognize applications and introduce arguments. -/
@[reducible] instance repMatrix : ERep (Matrix m n R) :=
  @repFun m (fun _ => n → R) _ _

instance repUnits [Monoid R] : ERep Rˣ :=
  .via fun x => (x.val, x.inv)

instance repZMod : ∀ N : ℕ, ERep (ZMod N)
  | 0 => repInt
  | N+1 => repFin (N+1)

example [DecidableEq n] [Fintype n] [CommRing R] :
    ERep (Matrix.GeneralLinearGroup n R) := inferInstance

end OAI.NumberTheory.Transcendence.Effective
