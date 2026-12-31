module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank
public import OAI.NumberTheory.Langlands.GradeDefs
public import OAI.NumberTheory.Langlands.EN.LowAll

import Mathlib.Tactic.Positivity

/-!
# Finite meter calculus (interface)

Paper 7 tests-measurements MT1, MT3 and MT5: fresh minimality,
promotion to a reading and witness extension along a port.
For a `Geo finiteKit` with `Control` and `Split`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Lab

variable {G : Geo finiteKit} {X Y : L} {A : AL}

/-- Every reading is preserved, even as to error bounds. -/
def Improves (x' x : State G X) : Prop :=
  ∀ ⦃A : AL⦄ (r : Em G A) (f : X → A), miss r x' f ≤ miss r x f

lemma Improves.refl (x : State G X) : Improves x x := fun _ _ _ => le_rfl

lemma Improves.trans {x y z : State G X} (h : Improves x y) (e : Improves y z) :
    Improves x z := fun _ r f => (h r f).trans (e r f)

lemma Improves.sees {x y : State G X} (h : Improves x y)
    {r : Em G A} {f : X → A} (hr : Sees r y f) : Sees r x f := by
  rw [sees_iff] at hr ⊢
  exact le_antisymm ((h r f).trans_eq hr) (miss_nonneg ..)

lemma Improves.low {x y : State G X} (h : Improves x y) {b}
    (hy : LowAll y b) : LowAll x b :=
  fun A f => h.sees (r := Em.c G A b) (f := f) (hy A f)

/-- State in coordinates d=b−f(a) (port) and a (kernel). -/
def joined (r : Em G A) (x : State G X) (f : X → A) :
    State G (A.lab.prod X) :=
  push ((shear A ⟨f,True.intro⟩).symm.trans (.swap X A.lab))
    (x ⊗ₑ r.state)

/-- Promote x to a reading of f at r. -/
def promote (r : Em G A) (x : State G X) (f : X → A) : State G X :=
  (grade (joined r x f)).2

/-- A constant bounding the cost of promotion per unit error. -/
def fee (δ : ℝ) (r : Em G A) : ℝ :=
  Real.sqrt (G.rate A.lab) + δ * (2 * dist r.state 0)

lemma fee_nonneg {δ : ℝ} (hd : 0 ≤ δ) (r : Em G A) : 0 ≤ fee δ r := by
  unfold fee
  positivity

class FiniteAPI (G : Geo finiteKit) : Prop where
  /-- Extract the second summand in a reading upon grading. -/
  miss_snd_add {X Y : L} {A : AL} (r : Em G A) {x : State G (X.prod Y)}
      {b} (low : LowAll x b) (f : X → A) (g : Y → A) :
    miss r (grade x).2 g ≤ miss r x (fun a => f a.1 + g a.2)
  miss_snd {X Y : L} {A : AL} (r : Em G A) (x : State G (X.prod Y)) (g : Y → A) :
    miss r (grade x).2 g ≤ miss r x (fun a => g a.2)
  miss_fst {X Y : L} {A : AL} (r : Em G A) (x : State G (X.prod Y)) (f : X → A) :
    miss r (grade x).1 f ≤ miss r x (fun a => f a.1)

  /-- Four-point comparison by sorting. -/
  sort_dist {A : AL} {x y : State G A.lab} (he : Emits A x y)
      {r s : Em G A} (h : r ≤ s) :
    dist x s.state ^ 2 + dist y r.state ^ 2 ≤
      dist x r.state ^ 2 + dist y s.state ^ 2
  fresh_lon {A : AL} {x : State G A.lab} {r : Em G A}
      (h : Sees r x id) :
    lon r.state ≤ lon x
  fresh {A : AL} {x : State G A.lab} {r : Em G A} (h : Sees r x id)
      (hr : Em.c G A 0 ≤ r) {δ} (hd : 0 ≤ δ) :
    cap δ r + δ * dist x r.state ^ 2 ≤ cost δ x

  promote_improves {X : L} {A : AL} (r : Em G A)
      (x : State G X) (f : X → A) :
    Improves (promote r x f) x
  promote_sees {X : L} {A : AL} (r : Em G A)
      {x : State G X} {b} (hx : LowAll x b) (f : X → A) :
    Sees r (promote r x f) f
  promote_move {X : L} {A : AL} (r : Em G A)
      (x : State G X) (f : X → A) :
    dist (promote r x f) x ≤ miss r x f
  promote_fee {X : L} {A : AL} (r : Em G A)
      (x : State G X) (f : X → A) {δ} (hd : 0 ≤ δ) :
    cost δ (promote r x f) ≤ cost δ x + fee δ r * miss r x f

  promote_upgrade_move {X : L} {A : AL} (r : Em G A)
      {x : State G X} {f : X → A} {q : Em G A} (h : Sees q x f) :
    dist (promote r x f) x ≤ dist r q
  promote_cost {X : L} {A : AL} {r : Em G A}
      {x : State G X} {f : X → A} {q : Em G A} (h : Sees q x f)
      (hq : Em.c G A 0 ≤ q) (hqr : q ≤ r) {δ} (hd : 0 ≤ δ) :
    cost δ (promote r x f) ≤ cost δ x + (cap δ r - cap δ q)

  /-- A fresh witness for r recovering every old error. -/
  witness {X : L} {A C : AL} {r : Em G (A.prod C)} {x : State G X}
      {b} (hx : LowAll x b) (hr : Em.c G _ b ≤ r)
      {q : Em G A} (hq : (grade (A := A.lab) (B := C.lab) r.state).1 = q.state)
      {f} (h : Sees q x f) :
    ∃ y : State G (X.prod C.lab), LowAll y b ∧
      Sees r y (fun a => (f a.1, a.2)) ∧
      ∀ {D : AL} (t : Em G D) (g : X → D),
        miss t y (fun a => g a.1) = miss t x g

export FiniteAPI (miss_snd_add miss_snd miss_fst sort_dist fresh_lon fresh
  promote_improves promote_sees promote_move promote_fee promote_upgrade_move promote_cost witness)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
