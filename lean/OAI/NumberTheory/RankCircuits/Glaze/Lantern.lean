module
public import OAI.NumberTheory.RankCircuits.Glaze.Guard

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open Real Classical

variable {K I J L : Type*} [NormedRing K]

/-- Sparse matrix approximately supported on S, up to small through-rank. -/
def Lantern (h δ ε : ℝ) (S : I → I → Prop) (A : Matrix I I K) : Prop :=
  Guard h A ∧
  ∃ (B U V : Matrix I I K) (t : Finset I),
    Guard h B ∧ Guard h U ∧ Guard h V ∧
    (∀ i j, ¬ S i j → B i j = 0) ∧
    (∀ i j, i ∉ t → V i j = 0) ∧
    (t.card : ℝ) ≤ δ * Nat.card I ∧
    ∀ i j, ‖A i j - B i j - ∑' k, U i k * V k j‖ ≤ exp ε

variable {S S' : I → I → Prop} {h δ ε : ℝ} {A : Matrix I I K}

lemma Lantern.mono (H : Lantern h δ ε S A) {h' δ' ε' : ℝ}
    (hm : h ≤ h') (dm : δ ≤ δ') (em : ε ≤ ε') : Lantern h' δ' ε' S A := by
  obtain ⟨a, B, U, V, t, b, u, v, o, z, c, e⟩ := H
  refine ⟨a.mono hm, B, U, V, t, b.mono hm, u.mono hm, v.mono hm, o, z,
    c.trans (mul_le_mul_of_nonneg_right dm (by positivity)), fun i j => ?_⟩
  exact (e i j).trans (exp_le_exp.mpr em)

lemma Lantern.widen (H : Lantern h δ ε S A)
    (r : ∀ i j, S i j → S' i j) : Lantern h δ ε S' A := by
  obtain ⟨a, B, U, V, t, b, u, v, o, z, c, e⟩ := H
  exact ⟨a, B, U, V, t, b, u, v, fun i j f => o i j (mt (r i j) f), z, c, e⟩

section Blocks

variable (s : J × L ≃ I)

/-- Assemble equal-size blocks in a matrix. -/
def tile (a : J → Matrix L L K) : Matrix I I K :=
  Matrix.of fun i j => if (s.symm i).1 = (s.symm j).1
    then a (s.symm i).1 (s.symm i).2 (s.symm j).2 else 0

@[simp]
lemma tile_apply [DecidableEq J] (a : J → Matrix L L K) (x y : J) (i j : L) :
    tile s a (s (x,i)) (s (y,j)) = if x = y then a x i j else 0 := by simp [tile]

lemma tile_of (a : J → Matrix L L K)
    (off : ∀ x y i j, x ≠ y → A (s (x,i)) (s (y,j)) = 0)
    (on : ∀ x i j, A (s (x,i)) (s (x,j)) = a x i j) :
    A = tile s a := by
  ext i j
  obtain ⟨⟨x,i⟩,rfl⟩ := s.surjective i
  obtain ⟨⟨y,j⟩,rfl⟩ := s.surjective j
  rw [tile_apply]
  split
  · subst y; exact on ..
  exact off _ _ _ _ ‹_›

lemma tile_mul [Fintype I] [Finite J] [Fintype L] (a b : J → Matrix L L K) :
    tile s a * tile s b = tile s (fun j => a j * b j) := by
  cases nonempty_fintype J
  ext i j
  obtain ⟨⟨x,i⟩,rfl⟩ := s.surjective i
  obtain ⟨⟨y,j⟩,rfl⟩ := s.surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp s, Fintype.sum_prod_type]
  simp only [tile_apply]
  rw [Finset.sum_eq_single x _ (by simp)]
  · by_cases w : x = y <;> simp [w, Matrix.mul_apply]
  · intro z _ w; simp [Ne.symm w]

lemma tile_one [DecidableEq I] [DecidableEq L] :
    (1 : Matrix I I K) = tile s (fun _ => 1) := by
  apply tile_of
  · intro x y i j h
    simp [h]
  · simp [Matrix.one_apply]

lemma tile_pow [Fintype I] [DecidableEq I] [Finite J] [Fintype L] [DecidableEq L]
    (a : J → Matrix L L K) (n : ℕ) :
    tile s a ^ n = tile s (fun j => a j ^ n) := by
  induction n with
  | zero => simpa using tile_one (K := K) s
  | succ n ih => simp only [pow_succ, ih, tile_mul]

lemma guard_tile [Finite J] [Finite L] {a : J → Matrix L L K}
    (H : ∀ j, Guard h (a j)) : Guard h (tile s a) := by
  cases nonempty_fintype J
  cases nonempty_fintype L
  let := Fintype.ofEquiv _ s
  apply Guard.iff.mpr; intro i
  obtain ⟨⟨x,i⟩,rfl⟩ := s.surjective i
  rw [← Equiv.sum_comp s, Fintype.sum_prod_type]
  simp only [tile_apply]
  rw [Finset.sum_eq_single x _ (by simp)]
  · simpa using Guard.iff.mp (H x) i
  intro z _ w; simp [Ne.symm w]

lemma lantern_tile [Finite J] [Finite L] {a : J → Matrix L L K}
    (H : ∀ x, Lantern h δ ε (fun i j => S (s (x,i)) (s (x,j))) (a x)) :
    Lantern h δ ε S (tile s a) := by
  cases nonempty_fintype J
  cases nonempty_fintype L
  let := Fintype.ofEquiv _ s
  choose B U V t b u v o z c e using fun x => (H x).2
  let piece (x : J) := (t x).image (fun i => s (x,i))
  refine ⟨guard_tile s (fun x => (H x).1), tile s B, tile s U, tile s V, Finset.univ.biUnion piece,
    guard_tile s b, guard_tile s u, guard_tile s v, ?_, ?_, ?_, ?_⟩
  · intro i j h
    obtain ⟨⟨x,i⟩,rfl⟩ := s.surjective i
    obtain ⟨⟨y,j⟩,rfl⟩ := s.surjective j
    rw [tile_apply]
    split
    · subst y; exact o x i j h
    rfl
  · intro i j h
    obtain ⟨⟨x,i⟩,rfl⟩ := s.surjective i
    obtain ⟨⟨y,j⟩,rfl⟩ := s.surjective j
    rw [tile_apply]
    split
    · exact z x i j fun hi => h (Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_univ _, Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩)
    rfl
  · refine (Nat.cast_le (α := ℝ) |>.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    have q x : (↑(piece x).card : ℝ) ≤ _ :=
      le_trans (Nat.cast_le.mpr Finset.card_image_le) (c x)
    refine (Finset.sum_le_sum fun x _ => q x).trans (le_of_eq ?_)
    rw [← Nat.card_congr s]
    simp [Nat.card_eq_fintype_card]; ring
  · intro i j
    obtain ⟨⟨x,i⟩,rfl⟩ := s.surjective i
    obtain ⟨⟨y,j⟩,rfl⟩ := s.surjective j
    rw [tsum_fintype, ←Matrix.mul_apply, tile_mul]
    simp only [tile_apply]
    split
    · subst y; simpa [tsum_fintype, Matrix.mul_apply] using e x i j
    · simpa using (exp_pos ε).le

end Blocks
end OAI.NumberTheory.RankCircuits.Glaze
