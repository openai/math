module

public import OAI.NumberTheory.Langlands.FundamentalCurve.IsAJStep.Step
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AJStep
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMeshClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure

/-! Regular steps at Lie level. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}

private theorem regular_triple (h : (Level.lie q).IsTape l) :
    l.Regular 0 ∧ (∀ f g, l.Regular f → l.Regular g → l.Regular (f+g)) ∧
      (∀ f, IsAJStep f → l.Regular f) := by
  let := haveMesh
  let := HaveTapeTransfer.proved
  let := Arith.HaveTiltTrick.proved
  let := modesTheory
  exact regular_triple_of h

theorem IsTape.regular_zero (h : (Level.lie q).IsTape l) :
    l.Regular 0 :=
  (regular_triple h).1

theorem IsTape.regular_add (h : (Level.lie q).IsTape l)
    {f g} (hf : l.Regular f) (hg : l.Regular g) : l.Regular (f + g) :=
  (regular_triple h).2.1 _ _ hf hg

theorem IsTape.regular_step (h : (Level.lie q).IsTape l)
    {f} (hf : IsAJStep f) : l.Regular f :=
  (regular_triple h).2.2 _ hf

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
