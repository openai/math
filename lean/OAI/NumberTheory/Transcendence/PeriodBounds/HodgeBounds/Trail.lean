module

public import Mathlib.Algebra.Group.Hom.Defs

/-!
# Bounded trail syntax

For *Arithmetic estimates* §H, a small syntax to compose steps and gates. Keeps the product
(rightmost factor traversed first); forgets the exact list and permits
different decompositions for different checks. Suitable for
bounding leakage (vertices can carry states), short-step accuracy
(vertices can carry accumulated permutations), grade bounds, etc.

Analogous to `Relation.ReflTransGen`; compare also e.g.
`OAI.Combinatorics.DirectedWalk` (explicit list),
`IteratedPeriods.MonodromyChains` (more specific travel),
`PeriodRelations.W.ExactNetworkSpec` (another product walk).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

variable {α : Type*} {M : Type*} [Monoid M]

/-- `Trail P n x y a`: one can reach `y` from `x` in at most `n`
steps of `P` with product `a`. -/
inductive Trail (P : α → α → M → Prop) : ℕ → α → α → M → Prop where
  | refl (n : ℕ) (x : α) : Trail P n x x 1
  | tail {n : ℕ} {x y z : α} {a b : M} (s : Trail P n x y a) (h : P y z b) :
      Trail P (n+1) x z (b * a)

namespace Trail

variable {P Q : α → α → M → Prop} {n m : ℕ} {x y z : α} {a b : M}

theorem mono (s : Trail P n x y a) (h : n ≤ m) : Trail P m x y a := by
  induction s generalizing m with
  | refl => exact .refl ..
  | tail _ p ih =>
    cases m with
    | zero => exact (Nat.not_succ_le_zero _ h).elim
    | succ m => exact .tail (ih (Nat.le_of_succ_le_succ h)) p

theorem single (h : P x y a) : Trail P 1 x y a := by
  simpa only [mul_one] using tail (refl 0 x) h

theorem trans (s : Trail P n x y a) (t : Trail P m y z b) :
    Trail P (n+m) x z (b * a) := by
  induction t with
  | refl => rw [one_mul]; exact s.mono (Nat.le_add_right ..)
  | tail _ h ih => rw [mul_assoc]; exact (ih s).tail h

theorem mul (t : Trail P m y z b) (s : Trail P n x y a) :
    Trail P (m+n) x z (b * a) := by
  rw [Nat.add_comm]
  exact s.trans t

theorem head (h : P x y a) (t : Trail P n y z b) : Trail P (n+1) x z (b * a) :=
  t.mul (.single h)

theorem imp (s : Trail P n x y a) (h : ∀ ⦃x y a⦄, P x y a → Q x y a) :
    Trail Q n x y a := by
  induction s with
  | refl => exact .refl ..
  | tail _ p ih => exact ih.tail (h p)

variable {β : Type*} {N : Type*} [Monoid N] {R : β → β → N → Prop}

/-- Change vertices and labels; e.g. change frame at each vertex. -/
theorem change (s : Trail P n x y a) (f : α → β) (g : α → α → M → N)
    (g_one : ∀ x, g x x 1 = 1)
    (g_mul : ∀ x y z a b, g x z (b * a) = g y z b * g x y a)
    (h : ∀ ⦃x y a⦄, P x y a → R (f x) (f y) (g x y a)) :
    Trail R n (f x) (f y) (g x y a) := by
  induction s with
  | refl => rw [g_one]; exact .refl ..
  | @tail _ x y z _ _ _ p ih =>
    rw [g_mul x y z]
    exact ih.tail (h p)

theorem map (s : Trail P n x y a) (f : α → β) (g : M →* N)
    (h : ∀ ⦃x y a⦄, P x y a → R (f x) (f y) (g a)) :
    Trail R n (f x) (f y) (g a) :=
  s.change f (fun _ _ => g) (fun _ => g.map_one)
    (fun _ _ _ a b => g.map_mul b a) h

theorem mapVertices (s : Trail P n x y a) {S : β → β → M → Prop} (f : α → β)
    (h : ∀ ⦃x y a⦄, P x y a → S (f x) (f y) a) :
    Trail S n (f x) (f y) a :=
  s.map f (MonoidHom.id _) h

end Trail
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
