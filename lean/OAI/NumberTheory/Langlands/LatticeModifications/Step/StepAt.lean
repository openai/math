module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsStep

/-! # Step in a single factor -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

variable {n : ℕ} {E A : Type} (D : ℕ → A → A → Prop)

open Classical in
def At (s : Step n E) (e : E) (x y : A) : Prop :=
  if s.factor = e then
    if s.down then D s.rank x y else D s.rank y x
  else x = y

variable {s : Step n E} {e : E} {x y : A}

lemma at_idle (ne : s.factor ≠ e) : At D s e x y ↔ x = y := by rw [At, ite_eq_right ne]

lemma at_down (he : s.factor = e) (hd : s.down = true) :
    At D s e x y ↔ D s.rank x y := by rw [At, ite_eq_left he, ite_eq_left hd]

lemma at_up (he : s.factor = e) (hd : s.down = false) :
    At D s e x y ↔ D s.rank y x := by rw [At, ite_eq_left he, ite_eq_right (by simp [hd])]

lemma at_rev : At D s.rev e y x ↔ At D s e x y := by
  unfold At
  rw [rev_factor, rev_rank, rev_down]
  split
  · cases s.down <;> simp
  · exact eq_comm

lemma at_embedding {B : Type} {D' : ℕ → B → B → Prop} {f : A → B}
    (hi : Function.Injective f) (hf : ∀ r x y, D' r (f x) (f y) ↔ D r x y) :
    At D' s e (f x) (f y) ↔ At D s e x y := by
  simp [At, hf, hi.eq_iff]

end OAI.NumberTheory.Langlands.LatticeModifications.Step
