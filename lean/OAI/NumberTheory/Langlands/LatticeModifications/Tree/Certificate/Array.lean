module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Vectors
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Generation
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Packing finitely many slots

We use a slightly weaker notion than coproduct: a split room for
each column; this permits e.g. one extra untracked summand. Convenient
because the descent hypothesis just puts A and A⊕D in the class of
permitted inputs, not zero or arbitrary isomorphic objects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate

open scoped Ac

variable {V : Ac.{0}} {A B : V} {M : Type} {d : Finset M}

structure Room (A : V) (d : Finset M) where
  D : V
  j (m : M) : Mor A D
  p (m : M) : Mor D A
  diag : ∀ m ∈ d, j m ≫ₐ p m = aid A
  off : ∀ m ∈ d, ∀ i ∈ d, m ≠ i → j m ≫ₐ p i = 0

theorem room {P : V → Prop} (a : P A) (h : ∀ D, P D → P (bip A D)) (d : Finset M) :
    ∃ R : Room A d, P R.D := by
  classical
  induction d using Finset.induction_on with
  | empty =>
    exact ⟨⟨A, 0, 0, by simp, by simp⟩, a⟩
  | @insert i d _ ih =>
    obtain ⟨R,hr⟩ := ih
    refine ⟨⟨bip A R.D,
      fun m => if m = i then bip.inl else R.j m ≫ₐ bip.inr,
      fun m => if m = i then bip.fst else bip.snd ≫ₐ R.p m, ?_, ?_⟩, h _ hr⟩
    · intro m hm
      by_cases e : m = i
      · simp [e]
      · have u : m ∈ d := (Finset.mem_insert.mp hm).resolve_left e
        simp [e,R.diag m u]
    · intro m hm n hn ne
      by_cases e : m = i
      · subst m; simp [ne.symm]
      by_cases f : n = i
      · simp [e,f]
      have u : m ∈ d := (Finset.mem_insert.mp hm).resolve_left e
      have v : n ∈ d := (Finset.mem_insert.mp hn).resolve_left f
      simp [e,f,R.off m u n v ne]

def Room.total (R : Room A d) (r : M → Mor A B) : Mor R.D B :=
  ∑ m ∈ d, R.p m ≫ₐ r m

lemma Room.total_eq (R : Room A d) (r : M → Mor A B) (m) (hm : m ∈ d) :
    R.j m ≫ₐ R.total r = r m := by
  rw [Room.total, Mor.seq_sum, Finset.sum_eq_single m]
  · rw [← Mor.seq_assoc, R.diag m hm, Mor.aid_seq]
  · intro i hi h
    rw [← Mor.seq_assoc, R.off m hm i hi h.symm, Mor.zero_seq]
  · exact fun u => (u hm).elim

lemma capture [Abel V] (r : M → Mor A B) (d : Finset M) :
    ∃ (Y : V) (w : Vec M Y A), finiteRange r d ≤ (dot r w).range := by
  obtain ⟨R,_⟩ := room (A := A) (P := fun _ => True) trivial (fun _ _ => trivial) d
  refine ⟨R.D, ∑ m ∈ d, Finsupp.single m (R.p m), finiteRange_le fun m hm => ?_⟩
  simp only [map_sum, dot_single]
  change _ ≤ (R.total r).range
  rw [← R.total_eq r m hm]
  exact Mor.range_seq_le ..

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate
