module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Instrument

/-!
# Displaying an instrument on a word
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X : L.Spool}
variable {d : Type} [Fintype d]
variable {n : ℕ}

variable [SecondCountableTopology T.K]

abbrev context (L : T.Level) (n : ℕ) := (Bunch.ordinary L.ground.Z n).c

abbrev Screen (L : T.Level) (n : ℕ) := L.game.Chart (context L n)

abbrev view (p : Poses L n) : Screen L n →ₐ[B.k] B.model.R := L.game.read p

/-- Word subring in a screen. -/
def sheet (L : T.Level) (n : ℕ) (w : B.pool.Word) : Subalgebra B.k (Screen L n) :=
  (L.game.stage _).word w.rows

/-- Encode an arrow on the underlying word wire. -/
def echo (X : L.Spool) {w : B.pool.Word}
    (h : X.tag = w.baseObj) (e : X.End) : B.model.R :=
  B.put w (h ▸ X.send X (KEnd.hom e))

structure Roll (a : Instrument n d X) (w : B.pool.Word) where
  tag : X.tag = w.baseObj
  read : Poses L n → sheet L n w →ₐ[B.k] X.End
  ink : a.C →ₐ[B.k] sheet L n w
  view_eq p x : view p x.val = echo X tag (read p x)
  ink_eq p y : read p (ink y) = a.act p y

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
