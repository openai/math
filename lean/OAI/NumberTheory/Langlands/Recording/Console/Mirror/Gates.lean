module

public import OAI.NumberTheory.Langlands.Recording.Console.Mirror
public import OAI.NumberTheory.Langlands.Recording.Console.Flip

/-! Conditional reflections and the bidiagonal multiplexing identity. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

namespace Mirror

variable {C : Ac.{0}} {X Y : C} {K : Type}

structure Keys (q : K → Mor Y Y) : Prop where
  sq (k) : q k ≫ₐ q k = q k
  off {k k'} : k ≠ k' → q k ≫ₐ q k' = 0

variable (q : K ⊕ K → Mor Y Y) (h : Keys q)
include h

def fold (k : K) := q (.inl k) + q (.inr k)

theorem folded : Keys (fold q) := by
  constructor
  · intro k
    simp [fold,Mor.seq_add,Mor.add_seq,h.sq,h.off]
  · intro k j e
    simp [fold,Mor.seq_add,Mor.add_seq,h.off,e]

variable [Fintype K]

def ctl := ∑ k, q (.inr k)

theorem off_aux (k) : ctl q ≫ₐ q (.inl k) = 0 ∧ q (.inl k) ≫ₐ ctl q = 0 := by
  simp [ctl,Mor.seq_sum,Mor.sum_seq,h.off]

theorem on_aux (k) :
    ctl q ≫ₐ q (.inr k) = q (.inr k) ∧ q (.inr k) ≫ₐ ctl q = q (.inr k) := by
  unfold ctl
  constructor
  · rw [Mor.sum_seq,Finset.sum_eq_single k]
    · exact h.sq _
    · exact fun i _ ne => h.off (by simpa using ne)
    · simp
  · rw [Mor.seq_sum,Finset.sum_eq_single k]
    · exact h.sq _
    · exact fun i _ ne => h.off (by simpa using Ne.symm ne)
    · simp

theorem ctl_sq : ctl q ≫ₐ ctl q = ctl q := by
  change ctl q ≫ₐ (∑ _, _) = _
  rw [Mor.seq_sum]
  exact Finset.sum_congr rfl fun k _ => (on_aux q h k).1

variable [Tensor C] {n : ℕ} {r c : Fin (n+1)}
    (p : BiproData (fun _ : Fin (n+1) => X))

def turn (σ : Fin (n+1) → Fin (n+1)) := toggle (perm p σ) (ctl q)

def slot (p : BiproData (fun _ : Fin (n+1) => X)) (r c : Fin (n+1))
    (f : Mor (p.obj ⊗ₒ Y) (p.obj ⊗ₒ Y)) :=
  (p.incl c ▷ₐ _) ≫ₐ f ≫ₐ (p.proj r ▷ₐ _)

omit h in
theorem slot_tensor (f : Mor p.obj p.obj) (g : Mor Y Y) :
    slot p r c (f ⊗ₐ g) = p.entry p f r c ⊗ₐ g := by
  simp [slot,tMap_seq_tMap,BiproData.entry]

theorem gate (k : K) (x y : Mor X X) (l : c ≤ r) (g : r.val ≠ n) :
    slot p r c (turn q p col ≫ₐ (train p x y ⊗ₐ fold q k) ≫ₐ turn q p row) =
      if c = r then (x ⊗ₐ q (.inl k)) + (y ⊗ₐ q (.inr k)) else 0 := by
  have add (a b : Mor (p.obj ⊗ₒ Y) (p.obj ⊗ₒ Y)) :
      slot p r c (a+b) = slot p r c a + slot p r c b := by simp [slot,Mor.seq_add,Mor.add_seq]
  obtain ⟨u,v⟩ := off_aux q h k
  obtain ⟨s,t⟩ := on_aux q h k
  unfold turn fold
  rw [tMap_add,Mor.add_seq,Mor.seq_add,skip _ _ _ u v,swap_in _ _ _ s t,add,
    slot_tensor,slot_tensor,track_zero _ _ _ l,track_one _ _ _ l g]
  split <;> simp

theorem gates (a : K ⊕ K → Mor X X) (l : c ≤ r) (g : r.val ≠ n) :
    slot p r c (turn q p col ≫ₐ
      (∑ k, train p (a (.inl k)) (a (.inr k)) ⊗ₐ fold q k) ≫ₐ turn q p row) =
      if c = r then (∑ j, a j ⊗ₐ q j) else 0 := by
  have sum (f : K → Mor (p.obj ⊗ₒ Y) (p.obj ⊗ₒ Y)) :
      slot p r c (∑ k, f k) = ∑ k, slot p r c (f k) := by rw [slot,Mor.sum_seq,Mor.seq_sum]; rfl
  rw [Mor.sum_seq,Mor.seq_sum,sum]
  simp only [gate q h p _ _ _ l g]
  split
  · rw [Finset.sum_add_distrib,Fintype.sum_sum_type]
  · simp

end Mirror

end OAI.NumberTheory.Langlands.Recording.Console
