module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Sprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Run
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Reserving word places
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Cube PIT Supply

variable {I : Type} {M : Machine I} {n : ℕ}

def Post.Real (post : Post M) (s : Station I) :=
  ∀ {A m x E c}, post A m x E c →
    Swell M s x (Batch.word A E) (fun _ => x) m c

/-- A booked launch after a word. Requires annual disjointness
and eligibility of the corner and every vertex, and word-grid laws. -/
structure Booking (s : Station I) (post : Post M) (m : I → Marker)
    (φ : Flight M n) (x u : Qty) (c : ℝ) (A : I → Tokens) (E : Battery M) : Prop where
  starts : post A m x E c
  apart : ∀ᶠ i in s.U.f, Disjoint (A i) (φ.all i)
  before : s.Before φ.all (fun i => (m i).word)
  grid : Grid s.U post φ.f (φ.way A) m (rates x u) E c

/-- Booking service needed at the pin in question. -/
def Post.Reserves (post : Post M) (s : Station I) (m : I → Marker) :=
  ∀ {n} {φ : Flight M n} {x u c}, φ.Valid s u → φ.First s →
    (∀ j, ∀ᶠ i in s.U.f, (φ.Y j i).Steps) → s.F.White x → 0 ≤ c →
      ∃ A E, Booking s post m φ x u c A E

variable {s : Station I} {post : Post M} {m : I → Marker} {φ : Flight M n}
variable {x u : Qty} {c : ℝ} {A : I → Tokens} {E : Battery M}

lemma Booking.placed (h : Booking s post m φ x u c A E) (r : post.Real s) :
    Wage.Placed s φ m x c (Batch.word A E) := by
  refine ⟨⟨_,r h.starts⟩, ?_, h.before⟩
  filter_upwards [h.apart] with i d
  simpa

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
