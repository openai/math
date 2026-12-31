module

public import OAI.NumberTheory.Langlands.LMS.Test
public import OAI.NumberTheory.Langlands.LMS.Family

/-!
# Synchronization via tests (statement)

Paper 1 realization Q, core deterministic argument including balancing.
Paper 7 Wave variant reuses this.
-/

@[expose] public section

universe u

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C]

/-- Input: seed pairs closed under tensor and including the tests,
determinate (centered up to scalar), paired with tests identically. -/
structure Synchronized (S T : LMS C) (p : ∀ {A}, S A → T A → Prop) : Prop where
  test {A} (m : Test A) : p (m.eval S) (m.eval T)
  tensor {A B} {x : S A} {x' : T A} {y : S B} {y' : T B}
    (hx : p x x') (hy : p y y') : p (S.mul x y) (T.mul x' y')
  fst {A} {x : S A} {x' : T A} (hx : p x x') : S.Centered (shift x (-rk x))
  snd {A} {x : S A} {x' : T A} (hx : p x x') : T.Centered (shift x' (-rk x'))
  eq {A} {x : S A} {x' : T A} (hx : p x x') (m : Test A) :
    pairing x (m.eval S) = pairing x' (m.eval T)

/-- See `haveSync` in SyncClosure. -/
class HaveSync : Prop where
  extend {C : Ac.{u}} [Tensor C] [Rows C] {S T : LMS C} [S.Cone] [T.Cone]
      {p : ∀ {A}, S A → T A → Prop} (h : Synchronized S T p) :
    ∃ F : S.Rel T, F.Isometric ∧ ∀ {A} {x : S A} {x' : T A}, p x x' → F.has x x'

end OAI.NumberTheory.Langlands.LMS
