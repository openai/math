module

public import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Extremal
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Operations
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Grading

/-!
# The signed scalar witnesses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι} [StateSpace.Facts]

structure ScalarTest (M : DigitScale ι) where
  C : ℝ
  actionFamily (i : ι) : MatrixAction (M.arena i) (M.k i) C

namespace ScalarTest

variable (W : ScalarTest M)

def rawTest (s : Bool) (L : ι → ℕ) : StateFamily M.toScaledFamily (fun i => Line (L i)) :=
  fun i => (W.actionFamily i).extremalLow s (L i)

def ray (s : Bool) (L : ι → ℕ) : LimitState M.toScaledFamily (fun i => Line (L i)) :=
  (W.rawTest s L).obj

def bandTest (s : Bool) (L : ι → ℕ) : Register M.toScaledFamily L Unit :=
  LimitState.relabel (fun i => (ComplexDigits.unit (L i)).symm.toEquiv) (W.ray s L)

def day (s : Bool) (L : ι → ℕ) : Register M.toScaledFamily (L + M.N) Unit :=
  LimitState.relabel (fun i => (Register.bitsChart Unit (show L + M.N = _ from rfl) i).symm)
    (LimitState.pack (W.bandTest s L) (LimitState.anchor _ _ 1))

def fullTest (s : Bool) : FullRegister M Unit :=
  W.day s M.N

def spark (s : Bool) (L : ι → ℕ) : StateFamily M.toScaledFamily (fun i => ComplexDigits ((L+M.N) i) Unit) :=
  fun i => Circuit.run (ComplexDigits.unit _).symm.toEquiv
    ((W.actionFamily i).spark s (L i) (M.N i) rfl)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
