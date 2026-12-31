module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval

/-! # The common dyadic refinements

One system of registers at all times; `up` is repeated equal
factors, explicitly on the balanced tree (so each binary vertex
uses the same monoidal isomorphism across all points, places,
generic and local prints). Leaves use the *same* point. This works
on whole prints, not just finite sets.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections.Selection EN

def ArithmeticIntersections.Selection.Time.child : ℕ → Time → Time
  | 0, t => t
  | n+1, t => Time.child n t.half

theorem time_child (n : ℕ) (t : Time) : (t.child n).val = t.val / (2^n) := by
  induction n generalizing t with
  | zero => simp [Time.child]
  | succ n ih =>
    rw [Time.child, ih, pow_succ', div_mul_eq_div_div]
    rfl

namespace EN.Print
variable {K : LabelKit} {C : Ac} [Tensor C] [Rows C]
    {G : Geo K} (S : LMS C) {F : Time → SGFun K.groupoid (Row.core C)}
    (iso : ∀ t : Time, SGBin (F t.half) (F t.half) (F t))
    {A : Lab K}

def up : (n : ℕ) → (t : Time) → S ((F (t.child n)).row A) → S ((F t).row A)
  | 0, _, x => x
  | n+1, t, x =>
    let y := up n t.half x
    S.act ((iso t).iso A) (S.mul y y)

structure Powers (P : ∀ t, Print G S (F t) t) : Prop where
  up_child (t : Time) (n : ℕ) {A} (x : State G A) :
    up S iso n t (P (t.child n) x) = P t x
  dist_child (t : Time) (n : ℕ) {A} (x y : State G A) :
    dist (P (t.child n) x) (P (t.child n) y)^2 =
      dist (P t x) (P t y)^2 / (2^n)

variable {S iso}
theorem Squares.powers {P : ∀ t, Print G S (F t) t} (h : Squares P iso) :
    Powers S iso P where
  up_child t n A x := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih =>
      exact (congrArg (fun z => S.act ((iso t).iso A) (S.mul z z)) (ih t.half)).trans (h t x)
  dist_child t n A x y := by rw [Print.dist_sq, Print.dist_sq, time_child]; ring
end EN.Print

namespace ArithmeticIntersections.GLift
open Arith
section
variable {K : LabelKit} {R : Arith} [HaveSys] [Coherent R] {N : Sky K R}
/-- Dyadic equal tensor factors for every generic flag, local point and evaluated point. -/
theorem dyadic (G : GLift N) [G.Sound] :
    Print.Powers R.generic G.square G.gen ∧
    (∀ v : R.Place, Print.Powers v.system G.square fun t => G.loc t v) ∧
    (∀ (v : R.Place) (ω : v.Eval), Print.Powers ω.system G.square fun t => G.fiber t ω) :=
  ⟨(Sound.squareGen (G := G)).powers, fun v => (Sound.squareLoc (G := G) v).powers,
    fun _ ω => (Sound.squareFiber (G := G) ω).powers⟩

end
open ProbabilityTheory
variable {K : LabelKit} {R : Arith} [HaveSun] [EvalRank] [Full R] {N : Sky K R}
    (G : GLift N) [G.Good] (t : PosReal) {v : R.Place}
    (ω : v.Eval) {A : Lab K} (x y : State N.gen A)

/-- Compatibility also at *every* specialization. In particular,
the common refinements apply there. -/
theorem fiber_spec :
    ω.canSun (G.gen t x) = G.fiber t ω (N.fiberSun ω x) := by
  have := G.blue
  rw [← Sky.Good.eval_sun, ← G.eval t ω _ (Sky.Good.reg_sun _ _), ← G.solar]
  exact (v.canSpec.rep_app ..).symm

theorem spec_dist :
    dist (ω.canSun (G.gen t x)) (ω.canSun (G.gen t y)) ^ 2 =
      t.val * dist (N.fiberSun ω x) (N.fiberSun ω y) ^ 2 := by
  rw [fiber_spec, fiber_spec, Print.dist_sq]

theorem spec_displacement :
    displacement (ω.canSun (G.gen t x)) (ω.canSun (G.gen t y)) =
      gaussianReal 0 (dist (ω.canSun (G.gen t x)) (ω.canSun (G.gen t y)) ^ 2).toNNReal := by
  rw [spec_dist, fiber_spec, fiber_spec, G.fiberLaw]

omit [G.Good] in
theorem spec_dist_le :
    dist (ω.canSun (G.gen t x)) (ω.canSun (G.gen t y)) ≤
      dist (G.gen t x) (G.gen t y) :=
  ω.canSun.dist_le ..

end ArithmeticIntersections.GLift
end OAI.NumberTheory.Langlands
