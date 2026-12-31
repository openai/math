module

public import OAI.NumberTheory.Langlands.GM.Height

/-!
# Ordered determinant indices; discreteness for dominant recursion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}


lemma lift_denom (w : Weight G) :
    ∃ (n : ℕ), 0 < n ∧ ∃ m : ι → ℤ, (∀ i, (m i : ℚ) = n * w.val i) ∧
      wtInt G m = n • w := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) w.val
  have hp : 0 < b.val * b.val := mul_self_pos.mpr (nonZeroDivisors.ne_zero b.prop)
  let n := (b.val * b.val).toNat
  have hn : (n : ℤ) = b.val * b.val := Int.toNat_of_nonneg hp.le
  refine ⟨n, by exact_mod_cast (hn.symm ▸ hp), ?_⟩
  have H (i) : ∃ x : ℤ, (x : ℚ) = n * w.val i := by
    obtain ⟨y, hy⟩ := hb i
    simp only [eq_intCast, zsmul_eq_mul] at hy
    exact ⟨b.val * y, by rw [Int.cast_mul, hy, ← mul_assoc, ← Int.cast_mul, ← hn, Int.cast_natCast]⟩
  choose m hm using H
  refine ⟨m, hm, wt_ext fun r => ?_⟩
  rw [wdot_comm _ r, wdot_comm _ r, wtInt_sum, map_sum, map_nsmul, wdot_comm r w]
  simp only [map_zsmul, wdot_eps, zsmul_eq_mul, hm, mul_assoc, ← Finset.mul_sum, nsmul_eq_mul]
  rfl

def OrderedRows (G : Subgroup Aˣ) (m : ι → ℤ) : Prop :=
  ∀ i j, Pos (eps G i - eps G j) → m j ≤ m i

lemma Dominant.rows {w : Weight G} (hw : Dominant w) :
    ∃ (n : ℕ), 0 < n ∧ ∃ m, OrderedRows G m ∧ wtInt G m = n • w := by
  obtain ⟨n, hn, m, hm, he⟩ := lift_denom w
  refine ⟨n, hn, m, fun i j ha => ?_, he⟩
  have h := hw.pos ha
  rw [wdot_comm, map_sub, wdot_eps, wdot_eps, sub_nonneg] at h
  rw [← Int.cast_le (R := ℚ), hm, hm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma diff_rows (w : Weight G) :
    ∃ p q, OrderedRows G p ∧ OrderedRows G q ∧ wtInt G p - wtInt G q = w := by
  obtain ⟨k, rfl⟩ := wtInt_surjective G w
  obtain ⟨n, hn, m, hm, -⟩ := lift_denom (summit G)
  have lt (i j) (ha : Pos (eps G i - eps G j)) : m j < m i := by
    rw [← Int.cast_lt (R := ℚ), hm, hm]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    simpa [high] using ha.up
  obtain ⟨M, hM⟩ := Finite.exists_le fun x : ι × ι => (k x.2 - k x.1).toNat
  refine ⟨k + M • m, M • m, fun i j ha => ?_, fun i j ha => ?_, by simp⟩
  · simp only [Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    have h : k j - k i ≤ (M : ℤ) := Int.toNat_le.mp (hM (i, j))
    have h' : 1 ≤ m i - m j := by have := lt i j ha; omega
    linarith [mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg M)]
  · simp only [Pi.smul_apply]
    simp only [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (lt i j ha).le (by positivity)

lemma high_rank (G : Subgroup Aˣ) :
    ∃ (f : Weight G → ℕ), ∀ u v, Dominant u → Dominant v →
      high u < high v → f u < f v := by
  obtain ⟨n, hn, m, hm, -⟩ := lift_denom (summit G)
  let r (w : Weight G) := n * high w
  have int (w : Weight G) : ∃ x : ℤ, (x : ℚ) = r w := by
    obtain ⟨p, rfl⟩ := wtInt_surjective G w
    refine ⟨∑ i, m i * p i, ?_⟩
    simp only [r, high, wtInt_sum, map_sum, map_zsmul, wdot_eps, zsmul_eq_mul,
      Finset.mul_sum, Int.cast_sum, Int.cast_mul, hm]
    apply Finset.sum_congr rfl fun _ _ => by ring
  choose z hz using int
  refine ⟨fun w => (z w).toNat, fun u v hu _ h => ?_⟩
  have h₁ : 0 ≤ z u := by
    rw [← Int.cast_le (R := ℚ), Int.cast_zero, hz]
    exact mul_nonneg (by positivity) hu.high_nonneg
  have h₂ : z u < z v := by
    rw [← Int.cast_lt (R := ℚ), hz, hz]
    exact mul_lt_mul_of_pos_left h (by positivity)
  exact (Int.toNat_lt_toNat (h₁.trans_lt h₂)).mpr h₂

lemma OrderedRows.induct (P : Weight G → Prop)
    (step : ∀ s : Finset ι, (∀ i j, Pos (eps G i - eps G j) → j ∈ s → i ∈ s) →
      P (∑ i ∈ s, eps G i))
    (inv : P (-∑ i, eps G i))
    (add : ∀ u v, P u → P v → P (u+v))
    (m) (hm : OrderedRows G m) : P (wtInt G m) := by
  have z : P 0 := by simpa using step ∅ (by simp)
  have aux (b : ℕ) : ∀ k, OrderedRows G k →
      (∀ i, 0 ≤ k i ∧ k i ≤ b) → P (wtInt G k) := by
    induction b with
    | zero =>
      intro k _ hk
      have : k = 0 := funext fun i => le_antisymm (by simpa using (hk i).2) (hk i).1
      simpa [this]
    | succ b ih =>
      intro k hk hB
      let p i : ℤ := if 0 < k i then 1 else 0
      have hp : P (wtInt G p) := by
        convert step (Finset.univ.filter fun i => 0 < k i) ?_
        · simp [wtInt_sum, p, ite_smul, Finset.sum_filter]
        intro i j ha
        simpa using fun h => lt_of_lt_of_le h (hk i j ha)
      rw [← sub_add_cancel k p, map_add]
      apply add _ _ _ hp
      apply ih
      · intro i j ha
        have := hk i j ha
        simp only [Pi.sub_apply, p]
        split_ifs <;> omega
      · intro i
        have := hB i
        simp only [Pi.sub_apply, p]
        split_ifs <;> omega
  have neg (n : ℕ) : P (wtInt G (fun _ => -(n : ℤ))) := by
    induction n with
    | zero => simpa [wtInt_sum]
    | succ n ih =>
      have h := add _ _ inv ih
      simpa [wtInt_sum, neg_add, add_smul, Finset.sum_add_distrib] using h
  obtain ⟨b, hb⟩ := Finite.exists_le (fun i => (m i).natAbs)
  let d := fun _ : ι => -(b : ℤ)
  rw [← sub_add_cancel m d, map_add]
  apply add _ _ _ (neg b)
  apply aux (b+b)
  · exact fun i j ha => sub_le_sub (hm i j ha) (le_refl (d i))
  · intro i
    have := hb i
    simp only [Pi.sub_apply, d]
    omega
