module

public import OAI.Tactic.SIMD.Vertical.Core

/-!
# Vertical SIMD: changing row count
-/

@[expose] public section

namespace OAI.Tactic.SIMD.Vertical

/-- Split planes recursively to transform the row layout.
For broadcast (`n = 1`) this expands constant bits into full planes.
Skip all-zero blocks, helpful for small constants in large widths. -/
def mapPlanes (n m : Nat) (f : Nat → Nat) (p : Nat) : Nat → Nat :=
  p.rec f fun q ih x => cond (x.beq 0) 0 (
    let b := Nat.mul (one q) n
    Nat.lor (ih (cut b x))
      (Nat.shiftLeft (ih (x.shiftRight b)) (Nat.mul (one q) m)))

def resize (n m w x : Nat) :=
  cond (n.beq m) x (mapPlanes n m (cut (min n m)) (depth w) x)

def odd (x : Nat) := (x.mod 2).beq 1

theorem odd_eq (x : Nat) : odd x = x.testBit 0 := by
  apply Bool.eq_iff_iff.mpr
  rw [odd, Nat.beq_eq, Nat.testBit_zero, decide_eq_true_eq]
  rfl

def broadcast (n w k : Nat) :=
  mapPlanes 1 n (fun x => cond (odd x) (mask n) 0)
    (depth w) (cut w k)

/-- Hypothesis `hf`: for output row `i` in each block,
`f` copies row `j` (or writes zero if `j ≥ n`). -/
theorem testBit_mapPlanes {n m i j p k x : Nat} {f : Nat → Nat}
    (hi : i < m)
    (hf : ∀ x k, (f x).testBit (k*m+i) =
      (decide (k < 1) && decide (j < n) && x.testBit (k*n+j))) :
    (mapPlanes n m f p x).testBit (k*m+i) =
      (decide (k < 2^p) && decide (j < n) && x.testBit (k*n+j)) := by
  induction p generalizing x k with
  | zero => rw [Nat.pow_zero]; exact hf x k
  | succ p ih =>
    change (cond (x.beq 0) 0
      (mapPlanes n m f p (cut (one p*n) x) |||
        (mapPlanes n m f p (x >>> (one p*n)) <<< (one p*m)))).testBit _ = _
    by_cases hx : x = 0
    · subst x; simp
    rw [show x.beq 0 = false by simpa [← Bool.not_eq_true] using hx, Bool.cond_false, one_eq, Nat.testBit_or,
      testBit_shl_v hi, ih, ih, testBit_shr_v, Nat.pow_succ]
    by_cases hj : j < n
    · rw [testBit_cut_v hj]
      by_cases h : 2^p ≤ k
      · rw [Nat.add_sub_of_le h]
        simp [hj, h, Nat.not_lt.mpr h, show k - 2^p < 2^p ↔ k < 2^p*2 by omega]
      · simp [hj, h, Nat.lt_of_not_ge h, show k < 2^p*2 by omega]
    · simp [hj]

theorem lane_resize {n m w x i : Nat} (hi : i < m) :
    lane m w (resize n m w x) i = if i < n then lane n w x i else 0 := by
  unfold resize
  cases he : n.beq m
  · refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
    rw [Bool.cond_false, lane_getLsbD hk, testBit_mapPlanes (j := i) hi]
    · rw [decide_eq_true (Nat.lt_of_lt_of_le hk (le_pow_depth w))]
      split
      next h => rw [lane_getLsbD hk, decide_eq_true h]; rfl
      next h => rw [decide_eq_false h]; exact BitVec.getLsbD_zero.symm
    · intro y j
      rw [testBit_cut]
      cases j with
      | zero => simp [hi, Nat.lt_min, Bool.and_comm]
      | succ j =>
        rw [Nat.succ_mul, decide_eq_false (by omega), decide_eq_false (by omega)]
        simp
  · obtain rfl := Nat.eq_of_beq_eq_true he
    simp [hi]

theorem lane_broadcast {n w k i : Nat} (hi : i < n) :
    lane n w (broadcast n w k) i = BitVec.ofNat w k := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  rw [broadcast, lane_getLsbD hj, testBit_mapPlanes (j := 0) hi]
  · rw [BitVec.getLsbD_ofNat]
    simp [Nat.lt_of_lt_of_le hj (le_pow_depth w), testBit_cut, hj]
  · intro x t
    rw [odd_eq]
    cases t with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      cases x.testBit 0 <;> simp [testBit_mask, hi]
    | succ t =>
      cases x.testBit 0 <;>
        simp [testBit_mask, Nat.succ_mul, show ¬ (t*n + n + i < n) by omega]

end OAI.Tactic.SIMD.Vertical
