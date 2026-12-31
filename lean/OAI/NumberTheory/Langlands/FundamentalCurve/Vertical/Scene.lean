module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Label
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Seat
public import OAI.NumberTheory.Langlands.LineExpr

/-!
# Vertical categories with diagonal profiles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
  {L M : T.Level} {a b : Mode}

/-- The arithmetic, generic and line data of a vertical category.
Mode bare, loss and all correspond to V⁰, V⁻ and V respectively.
`Screen` has the functor F on wires (= base neutrals), with readout
`see` of wire cuts in the product. `seat` supplies the horizontal
category. -/
structure Scene (y : J) (L : T.Level) (a : Mode) extends T.Screen y where
  line : Label y L a → R.UnitForm
  seat : Seat F

namespace Scene

variable (S : Scene y L a)

/-- The line properties in all modes. -/
structure Lines : Prop where
  zero : S.line 0 = 0
  add (p q) : S.line (p+q) = S.line p + S.line q
  le_iff (p q) : S.line p ≤ S.line q ↔ p.pat.AELe q.pat
  weight (p) : (S.line p).deg = p.pat.weight
  lub (p q) : IsLUB {S.line p, S.line q} (S.line (p ⊔ q))
  glb (p q) : IsGLB {S.line p, S.line q} (S.line (p ⊓ q))

/-- Horizontal category equals the product without y: on wire cuts,
the horizontal category presents exactly the stage cuts constant on y. -/
def Horizon : Prop :=
  ∀ ⦃X : B.R.N⦄ (v : (T.prod J).pred X),
    (∃ u, S.see (S.seat.cut u) = v) ↔
      (T.stages (fun _ => L)).mem v ∧ (T.const y).mem v


structure Good : Prop where
  shows : S.Shows L
  degree : S.Degree
  coherent : S.R.Coherent
  dense : S.R.IsDense
  generates : S.F.ExprGenerates S.line
  /-- Twisting different summands separately preserves rationality. -/
  rational {X} (e : LineExpr (Label y L a) X) (p : (S.bundle X).Cut) :
    (e.eval S.F.toAF S.line).Rational p ↔ (S.bundle X).Rational p
  lines : S.Lines
  horizon : S.Horizon
  seat : S.seat.Good
  scales : S.seat.wire.Scales 1

end Scene

/-- In full mode: ray of places for each nonnegative profile of
positive mass, pairwise coprime for disjoint profiles. -/
def Scene.Places (S : Scene y L .all) : Prop :=
  let rays := {i : Label y L .all // 0 ≤ i.pat ∧ 0 < i.pat.weight}
  ∃ p : rays → S.R.Place,
    (∀ i t, (p i).path t = S.line (t • i.val)) ∧
    (∀ i, (p i).weight = i.val.pat.weight) ∧
    ∀ i j, (i.val.pat ⊓ j.val.pat).AELe 0 → (p i).Coprime (p j)

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
