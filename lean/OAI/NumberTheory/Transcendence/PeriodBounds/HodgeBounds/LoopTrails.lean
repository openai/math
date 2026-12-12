module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Trail
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopSyntax
public import Mathlib.Order.Filter.Basic

/-!
# Trails for songs and tunes
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

variable {α M : Type*} [Monoid M] {P : α → α → M → Prop} {n : ℕ}

theorem Trail.play (s : EvaluationDiagram M n) (rev : Bool) (x y : Fin (n+1) → α)
    (up : ∀ i : Fin n, P (x i.castSucc) (x i.succ) (s.up i))
    (down : ∀ i : Fin n, P (y i.succ) (y i.castSucc) (s.down i))
    (hit : P (x (Fin.last n)) (y (Fin.last n)) (s.hit rev)) :
    Trail P (2*n+1) (x 0) (y 0) (s.play rev) :=
  s.play_induct rev (fun i => Trail P (2*(n-i.val)+1) (x i) (y i))
    (by simpa using Trail.single hit)
    (fun i _ ih => by
      rw [mul_assoc]
      exact ((ih.head (up i)).tail (down i)).mono (by simp; omega))

variable {I : Type*} [Fintype I] (o : FullOrder I) {len : I → ℕ}

theorem Trail.tuneLoop (s : ∀ i, EvaluationDiagram M (len i)) (rev : Bool) (d : I → ℕ)
    {x : α} (h : ∀ i, Trail P (d i) x x ((s i).play rev)) :
    Trail P (∑ i, d i) x x (tune o s rev) :=
  tuneInduct o s rev d (fun k => Trail P k x x) (.refl _ _) (fun i _ _ => (h i).mul)

-- Adapts tuneInduct (PeriodBounds.HodgeBounds.LoopSyntax).
theorem Trail.tuneMove {A : Type*} [AddCommMonoid A]
    (s : ∀ i, EvaluationDiagram M (len i)) (rev : Bool) (d : I → ℕ) (f : I → A)
    (x : A → α)
    (h : ∀ i a, Trail P (d i) (x a) (x (f i+a)) ((s i).play rev)) :
    Trail P (∑ i, d i) (x 0) (x (∑ i, f i)) (tune o s rev) := by
  rw [← march_sum o d rev, ← march_sum o f rev]
  unfold tune
  generalize march o rev = l
  induction l with
  | nil => exact .refl ..
  | cons i l ih => exact (h i _).mul ih

theorem Trail.eventually_map {x y : α} {m : M} (s : Trail P n x y m)
    {R : Type*} {L : Filter R} {β N : R → Type*} [∀ r, Monoid (N r)]
    {Q : ∀ r, β r → β r → N r → Prop}
    (f : ∀ r, α → β r) (g : ∀ r, M →* N r)
    (h : ∀ ⦃x y m⦄, P x y m → ∀ᶠ r in L, Q r (f r x) (f r y) (g r m)) :
    ∀ᶠ r in L, Trail (Q r) n (f r x) (f r y) (g r m) := by
  induction s with
  | refl => exact .of_forall fun _ => by rw [map_one]; exact .refl ..
  | tail _ a ih =>
    filter_upwards [ih,h a] with _ s t
    rw [map_mul]
    exact s.tail t

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
