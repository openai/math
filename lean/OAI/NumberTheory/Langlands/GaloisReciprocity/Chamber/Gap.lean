module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Voice.PileOut
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Biscore.BiscoreGrid
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Stack opposition gap

For a hot stack on S let δ(B) be the pairing defect against cooling block B.
If B ⊆ S this is nonnegative. The increment δ(B ∪ A) − δ(B) for disjoint
A ⊆ S is bounded in terms of the opposition error on the hot sub-stack on A.
This uses superadditivity of pairing and respect of that sub-stack (even
before it qualifies as a measurement itself) by the cool measurement on B.

Conversely, a small full gap forces small opposition error on each sub-stack.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Fintype ι]
  {b : Rig U R ι}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {V : Voice b L}

section

local notation "F" => Score2 L

private lemma dist_norm (x : F) :
    dist x 0 = √(x.pair x) := by rw [← Score2.pairing_eq, pairing_self, Real.sqrt_sq dist_nonneg]

private lemma dist_sum (x y : F) {n : ℝ} (hx : x.pair x = n) (hy : y.pair y = n) :
    dist (x+y) 0 = √(2 * (n + x.pair y)) := by
  rw [dist_norm, Score2.toScore_add, Score.add_pair_self x.l2 y.l2, hx, hy]
  congr 1; ring

private lemma pair_super (x y z : F) :
    x.pair z + y.pair z ≤ (x+y).pair z :=
  Score.pair_add_le x.l2 y.l2 z.l2

private lemma pair_lip (x y z : F) :
    (x + y).pair z ≤ x.pair z + dist y 0 * dist z 0 := by
  rw [← Score2.pairing_eq, ← Score2.pairing_eq, ← sub_le_iff_le_add',
    ← Score2.coneAdd_eq, ← dist_coneAdd_left x y]
  exact (abs_le.mp (abs_pairing_sub_le ..)).2

end

namespace Voice
variable {s t a : Set ι} {u : ι → b.Sensor}

lemma gap_ice (V : Voice b L) (s u t) :
    V.gap s u t = t.ncard + (V.ice t).pair (V.fire s u) := by rw [gap, Score.pair_comm]

lemma gap_empty (V : Voice b L) (s u) : V.gap s u ∅ = 0 := by
  simp [gap, b.stack_empty]

lemma gap_singleton [DecidableEq ι] (V : Voice b L) (j u) :
    V.gap {j} u {j} = V.rowGap j (u j) := by
  rw [gap, b.stack_singleton, b.stack_axis, Set.ncard_singleton, Nat.cast_one]; rfl

namespace Tuned
variable [Finite R] {r : ℝ} (h : V.Tuned r)
include h
variable (o : V.ok (b.stack s u 1))
include o

lemma gap_nonneg (k : t ⊆ s) : 0 ≤ V.gap s u t :=
  (V.gap_ice ..).ge.trans' (neg_le_iff_add_nonneg'.mp (h.ice_fire o k))

lemma gap_dist :
    dist (V.ice s + V.fire s u) 0 = √(2 * V.gap s u s) := by
  rw [V.gap_ice]; exact dist_sum _ _ (h.ice_self s) (h.fire_self o)

lemma gap_union_le (k : a ⊆ s) (p : V.ok (b.stack a u 1)) (d : Disjoint t a) :
    V.gap s u (t ∪ a) ≤ V.gap s u t + √(2 * V.gap a u a) * √s.ncard := by
  have c := (h.pile_zero t).comm (h.pile_zero a) (b.apart_pile _ _ d)
  have e : V.ice (t ∪ a) + V.fire a u = V.ice t + (V.ice a + V.fire a u) := by
    rw [h.ice_union d]
    exact Score2.toScore_injective (c.2.flip.assoc (h.respects_fire d p).flip)
  rw [V.gap_ice, V.gap_ice s u, Set.ncard_union_eq d, Nat.cast_add,
    add_assoc, add_assoc (t.ncard : ℝ) ((V.ice t).pair _), add_le_add_iff_left]
  rw [add_comm (a.ncard : ℝ)]
  calc
    _ ≤ (V.ice (t ∪ a)).pair (V.fire s u) + (V.fire a u).pair (V.fire s u) :=
      add_le_add le_rfl ((h.fire_fire o p k).trans_eq (Score.pair_comm ..))
    _ ≤ (V.ice (t ∪ a) + V.fire a u).pair (V.fire s u) := pair_super ..
    _ ≤ _ := by
      rw [e, ← h.gap_dist p, ← h.fire_self o, ← dist_norm]
      exact pair_lip ..

lemma gap_sub_le (k : a ⊆ s) (p : V.ok (b.stack a u 1)) :
    V.gap a u a ≤ √(2 * V.gap s u s) * √a.ncard := by
  have d : Disjoint (s \ a) a := Set.disjoint_sdiff_left
  have e : V.ice (s \ a) + V.ice a = V.ice s := by
    rw [← h.ice_union d, Set.sdiff_union_of_subset k]
  have q := pair_super (V.ice (s \ a)) (V.ice a) (V.fire a u)
  rw [e, add_comm] at q
  rw [V.gap_ice, add_comm]
  calc
    _ ≤ (V.ice s).pair (V.fire a u) + (V.fire s u).pair (V.fire a u) :=
      add_le_add ((le_add_of_nonneg_right (h.ice_apart d p)).trans q) (h.fire_fire o p k)
    _ ≤ (V.ice s + V.fire s u).pair (V.fire a u) := pair_super ..
    _ ≤ _ := by
      rw [← h.gap_dist o, ← h.fire_self p, ← dist_norm, ← Score2.pairing_eq]
      exact (abs_le.mp (abs_pairing_le ..)).2

variable [DecidableEq ι] {j : ι}

lemma gap_insert_le (k : j ∈ s) (p : V.ok (b.row j (u j))) (d : j ∉ t) :
    V.gap s u (insert j t) ≤ V.gap s u t + √(2 * V.rowGap j (u j)) * √s.ncard := by
  rw [← V.gap_singleton, ← Set.singleton_union, Set.union_comm]
  exact h.gap_union_le o (Set.singleton_subset_iff.mpr k) (b.stack_singleton u j ▸ p)
    (Set.disjoint_singleton_right.mpr d)

lemma rowGap_le (k : j ∈ s) (p : V.ok (b.row j (u j))) :
    V.rowGap j (u j) ≤ √(2 * V.gap s u s) := by
  simpa only [V.gap_singleton, Set.ncard_singleton, Nat.cast_one, Real.sqrt_one, mul_one]
    using h.gap_sub_le o (Set.singleton_subset_iff.mpr k) (b.stack_singleton u j ▸ p)

omit o
variable {v : b.Sensor}

lemma rowGap_nonneg (p : V.ok (b.row j v)) : 0 ≤ V.rowGap j v := by
  rw [← V.gap_singleton j (fun _ => v)]
  exact h.gap_nonneg (by rw [b.stack_singleton]; exact p) Set.Subset.rfl

lemma row_iff_gap (p : V.ok (b.row j v)) : V.Row j v ↔ V.rowGap j v ≤ 0 := by
  have e := h.gap_dist (s:={j}) (u:=fun _ => v) (by rw [b.stack_singleton]; exact p)
  rw [add_comm, fire, ice, b.stack_singleton, b.stack_axis, V.gap_singleton] at e
  rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num), mul_zero,
      ← Real.sqrt_eq_zero', ← e, dist_eq_zero]
  exact ⟨Row.opp, fun k => ⟨p,k⟩⟩

include o

lemma row_of_gap (k : j ∈ s) (p : V.ok (b.row j (u j))) (g : V.gap s u s ≤ 0) :
    V.Row j (u j) :=
  (h.row_iff_gap p).mpr ((h.rowGap_le o k p).trans_eq
    (Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_two g)))

end Tuned
end Voice

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
