module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-! Deligne splitting input API for 1-motives. -/

public section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

class DeligneForOne : Prop where
  filtrations {n : Type} [DecidableEq n] [Fintype n]
    {M : MHS n} {X : HSys n} (h : X.HasMHS id M) :
    X.W id = M.W ∧ X.F id = M.F
  comm {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {M : MHS n} {N : MHS m} {p : Matrix m n ℂ} (h : M.IsHom N p) (t : HT) :
    p * (M.action t).val = (N.action t).val * p
  action {n : Type} [DecidableEq n] [Fintype n]
    (M : MHS n) (i : ℤ × ℤ) : M.piece i ≤ hodgeSpace M.action i

end OAI.NumberTheory.Transcendence.Groups
