module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RouteBounds

/-!
# A syntax for the loop of *Arithmetic estimates* H and K

One excursion: there by elementary steps, shear, back.
For the "inverse" loop (not literally inverse), we take the
same steps out and back, double-use them, with negated shear.
Sequence of excursions in some fixed order.

Compare Trail in this project for flexible contours,
and e.g. Weft — see that file.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

/-- One excursion's moves. `up i` is move from node i to next,
`down i` the other direction.
`hit true` for inverse loop. -/
structure EvaluationDiagram (M : Type*) (n : ℕ) where
  up : Fin n → M
  down : Fin n → M
  hit : Bool → M

namespace EvaluationDiagram
variable {M : Type*} [Monoid M] {n : ℕ} (s : EvaluationDiagram M n)

def part (rev : Bool) (i : Fin (n+1)) : M :=
  Fin.reverseInduction (motive := fun _ => M)
    (s.hit rev) (fun j r => s.down j * r * s.up j) i

def play (rev : Bool) : M := s.part rev 0

lemma part_last (rev) : s.part rev (Fin.last n) = s.hit rev :=
  Fin.reverseInduction_last

lemma part_castSucc (rev) (i : Fin n) :
    s.part rev i.castSucc = s.down i * s.part rev i.succ * s.up i :=
  Fin.reverseInduction_castSucc i

lemma play_induct (rev : Bool) (P : Fin (n+1) → M → Prop)
    (hit : P (Fin.last n) (s.hit rev))
    (step : ∀ (i : Fin n) (x : M), P i.succ x → P i.castSucc (s.down i * x * s.up i)) :
    P 0 (s.play rev) := by
  suffices ∀ i, P i (s.part rev i) from this _
  intro i
  induction i using Fin.reverseInduction with
  | last => rw [part_last]; exact hit
  | cast i ih => rw [part_castSucc]; exact step _ _ ih

end EvaluationDiagram

variable {M I : Type*} [Monoid M] [Fintype I] {len : I → ℕ} (o : FullOrder I)

def march (rev : Bool) : List I :=
  if rev then o.order.reverse else o.order

/-- Loop, same prior order on all realizations; rightmost factor traversed first. -/
def tune (s : ∀ i, EvaluationDiagram M (len i)) (rev : Bool) : M :=
  ((march o rev).map (fun i => (s i).play rev)).prod

lemma march_sum {A : Type*} [AddCommMonoid A] (w : I → A) (rev : Bool) :
    ((march o rev).map w).sum = ∑ i, w i := by
  cases rev <;> simp [march, o.sum]

lemma tuneInduct (s : ∀ i, EvaluationDiagram M (len i)) (rev : Bool)
    {A : Type*} [AddCommMonoid A] (w : I → A) (P : A → M → Prop)
    (base : P 0 1)
    (step : ∀ (i a x), P a x → P (w i+a) ((s i).play rev * x)) :
    P (∑ i, w i) (tune o s rev) := by
  unfold tune
  rw [← march_sum o w rev]
  generalize march o rev = l
  induction l with
  | nil => simpa using base
  | cons i l ih => simpa using step i _ _ ih

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
