module

public import OAI.NumberTheory.Langlands.Search.Tile.Balance

/-!
# Menu of candidate marker rectangles

Core columns, age height a positive number of chunks. Each threshold set
of reward (with all but one square fixed) is covered by one of these with
small excess area.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

abbrev Menu (n : ℕ) := Bin n × Fin (B n)

variable {g n : ℕ}

lemma chunk_pos (g n : ℕ) : 0 < chunk g n :=
  Nat.pos_of_mul_pos_right ((chunk_mul ..).symm ▸ M_pos g n)

lemma cols_chunk (a : Ax g) :
    (cols g n a : ℝ) * chunk g n =
      Fintype.card (Square g n a) / (B n : ℝ) := by
  simp only [Square, Col, Age, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    chunk_cast, mul_div_assoc]

lemma core_strict (a : Ax g) (b : Bin n) : coreLeft a b < coreRight a b := by
  have : 1 < B n := by have := b.isLt; omega
  have : chunk g n < M g n :=
    by simpa [chunk_mul] using (Nat.mul_lt_mul_of_pos_left this (chunk_pos g n))
  unfold coreLeft coreRight
  split
  · rw [show b.val + 2 = b.val + 1 + 1 by rfl, add_mul (_+1), one_mul]
    omega
  · decide

namespace Menu

variable (d : Menu n) (a : Ax g)

def stamp : Stamp g n a :=
  ⟨coreLeft a d.1, coreRight a d.1, chunk g n * (d.2.val + 1)⟩

lemma ok : (d.stamp a).OK :=
  ⟨core_strict .., (core_ok ..).2,
    (Nat.mul_le_mul_left _ d.2.isLt).trans_eq (chunk_mul ..)⟩

lemma mem (u : Square g n a) :
    u ∈ (d.stamp a).squares ↔
      u.1 ∈ core a d.1 ∧ u.2.val < (d.stamp a).height := by
  simp [Stamp.mem_squares, core, stamp]

lemma card :
    (d.stamp a).squares.ncard = (core a d.1).card * (d.stamp a).height := by
  rw [Stamp.card_squares _ (d.ok a), core, strip_card (core_ok ..).2]
  rfl

/-- Covers a set of central squares with small excess area. -/
structure Cover (s : Finset (Square g n a)) : Prop where
  center : ∀ u ∈ s, Central d.1 u
  mem : ∀ u ∈ s, u ∈ (d.stamp a).squares
  card : (d.stamp a).squares.ncard ≤ s.card + 2 * (cols g n a * chunk g n)

variable {a}

lemma cover_of_nonempty (b : Bin n) (s : Finset (Square g n a)) (hne : s.Nonempty)
    (hc : ∀ u ∈ s, Central b u)
    (hl : ∀ u ∈ s, ∀ v, Central b v → v.2 ≤ u.2 → v ∈ s) :
    ∃ d : Menu n, d.1 = b ∧ d.Cover a s := by
  obtain ⟨u,hu,hm⟩ := s.exists_max_image Prod.snd hne
  let y := u.2.val
  have hy : y < M g n := u.2.isLt
  let d : Menu n := (b, ⟨y / chunk g n, (Nat.div_lt_iff_lt_mul (chunk_pos ..)).mpr
    (by simpa [mul_comm (B n), chunk_mul] using hy)⟩)

  have eq : (d.stamp a).height = (y / chunk g n + 1) * chunk g n := mul_comm ..
  have lt : y < (d.stamp a).height :=
    eq.symm ▸ (Nat.div_lt_iff_lt_mul (chunk_pos ..)).mp (Nat.lt_succ_self _)
  refine ⟨d,rfl,hc,fun v hv => (d.mem ..).mpr
    ⟨(hc _ hv).2, lt_of_le_of_lt (Fin.le_def.mp (hm v hv)) lt⟩, ?_⟩
  have sub : core a b ×ˢ strip (M g n) (chunk g n) y ⊆ s := by
    intro v hv
    obtain ⟨hc',hy'⟩ := Finset.mem_product.mp hv
    obtain ⟨lo,hi⟩ := mem_strip.mp hy'
    exact hl u hu v ⟨not_lt.mpr lo, hc'⟩ hi.le
  have card := Finset.card_le_card sub
  rw [Finset.card_product, strip_card hy.le] at card
  have e : (d.stamp a).height ≤ (y - chunk g n) + chunk g n * 2 := by
    rw [eq, add_mul, one_mul]
    have := Nat.div_mul_le_self y (chunk g n)
    omega
  rw [d.card]
  apply (Nat.mul_le_mul_left _ e).trans
  rw [mul_add, ← mul_assoc, mul_comm 2]
  exact Nat.add_le_add card (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by simpa using Finset.card_le_univ (core a d.1))))


open Function

lemma cover_reward (b : Bin n) (x : Cell g n) {t : ℝ} (ht : 0 < t)
    (s : Finset (Square g n a)) (hs : ∀ u, u ∈ s ↔ t ≤ reward b (update x a u))
    (hne : s.Nonempty) :
    (∃ d : Menu n, d.1 = b ∧ d.Cover a s) ∧
      ∀ u ∈ s, Center b (update x a u) := by
  have hc u (hu : u ∈ s) : Center b (update x a u) := by
    by_contra h
    simpa [reward,h] using ht.trans_le ((hs _).mp hu)
  refine ⟨cover_of_nonempty b s hne (fun u hu => by simpa using hc _ hu a) ?_, hc⟩
  intro u hu v hv h
  have cv : Center b (update x a v) := by
    intro i
    by_cases e : i = a
    · subst i; simpa using hv
    · simpa [e] using hc _ hu i
  refine (hs v).mpr (((hs u).mp hu).trans ?_)
  rw [reward, reward, mask_pos cv, mask_pos (hc u hu), one_mul, one_mul,
    ψ_update, ψ_update]
  exact max_le_max (sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr h) le_rfl) (Nat.cast_nonneg _))) le_rfl

end Menu
end OAI.NumberTheory.Langlands.Search.Tile
