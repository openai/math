module

public import OAI.NumberTheory.Langlands.PPTerm.Term
public import Mathlib.Algebra.Order.Monoid.Defs

/-!
# Total cost of inputs to a PP term
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PPTerm

universe u v
variable {C : Ac.{u}} {V : C → Type v} {X : C} {G H : Type*}

section

variable [AddZeroClass G]

/-- Total cost, counting inputs with repetition. -/
@[simp] def cost (w : ∀ {Y}, V Y → G) {X : C} : PPTerm V X → G
  | .var i => w i
  | .top => 0
  | .bot => 0
  | .sup t t' => cost w t + cost w t'
  | .inf t t' => cost w t + cost w t'
  | .map _ t => cost w t
  | .pre _ t => cost w t

@[simp] theorem cost_zero (t : PPTerm V X) : t.cost (fun _ => (0 : G)) = 0 := by
  induction t <;> simp_all only [cost, add_zero]

theorem cost_congr (t : PPTerm V X) {w w' : ∀ {Y}, V Y → G}
    (h : ∀ ⦃Y⦄ (i : V Y), w i = w' i) :
    t.cost w = t.cost w' :=
  congrArg (fun f : ∀ {Y}, V Y → G => cost f t) (funext fun _ => funext fun i => h i)

theorem cost_post [AddZeroClass H] (f : G → H) (h0 : f 0 = 0)
    (ha : ∀ a b, f (a + b) = f a + f b)
    (t : PPTerm V X) (w : ∀ {Y}, V Y → G) :
    t.cost (fun i => f (w i)) = f (t.cost w) := by
  induction t <;> simp_all only [cost]

end

variable [AddCommMonoid G]

theorem cost_add (t : PPTerm V X) (w w' : ∀ {Y}, V Y → G) :
    t.cost (fun i => w i + w' i) = t.cost w + t.cost w' := by
  induction t <;> simp_all only [cost, add_zero] <;> exact add_add_add_comm ..

variable [PartialOrder G] [IsOrderedAddMonoid G]

theorem cost_mono (t : PPTerm V X) {w w' : ∀ {Y}, V Y → G}
    (h : ∀ ⦃Y⦄ (i : V Y), w i ≤ w' i) :
    t.cost w ≤ t.cost w' := by
  induction t with
  | var i => exact h i
  | top | bot => exact le_rfl
  | sup _ _ h k | inf _ _ h k => exact add_le_add h k
  | map _ _ h | pre _ _ h => exact h

theorem cost_nonneg (t : PPTerm V X) {w : ∀ {Y}, V Y → G}
    (h : ∀ ⦃Y⦄ (i : V Y), 0 ≤ w i) :
    0 ≤ t.cost w :=
  (t.cost_zero).symm.le.trans (t.cost_mono h)

end OAI.NumberTheory.Langlands.PPTerm
