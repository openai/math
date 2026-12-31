module

public import OAI.Tactic.SIMD.Vertical.Splat
public import OAI.Tactic.SIMD.Vertical.Zero

/-!
# Vertical SIMD: shifts
-/

@[expose] public section

namespace OAI.Tactic.SIMD.Vertical

/-- Fixed left shift. For reduction only small shift amounts should be used. -/
def shlConst (n w d x : Nat) := cut (w.mul n) (x.shiftLeft (d.mul n))
def lshrConst (n w d x : Nat) := Nat.shiftRight (cut (w.mul n) x) (d.mul n)

/-- Like `mux`, but skips reduction when the control is all-zero or all-one.
(This laziness is for kernel reduction, not compiled execution.) -/
def muxSkip (n w c x y : Nat) :=
  let b := cut n c
  cond (b.beq 0) y (cond (b.beq (mask n)) x (mux n w c x y))

def shiftLoop (n w : Nat) (op : Nat → Nat → Nat) (p x y : Nat) : Nat :=
  p.rec x fun q z => muxSkip n w (y.shiftRight (q.mul n)) (op (one q) z) z

def shift (n w k : Nat) (op : Nat → Nat → Nat) (x y : Nat) :=
  let p := min (depth w) k
  let lo := shiftLoop n w op p x (cut (p.mul n) y)
  cond (p.beq k) lo
    (muxSkip n w (eq n k (lshrConst n k p y) 0) lo 0)

def shl (n w k x y : Nat) := shift n w k (shlConst n w) x y
def lshr (n w k x y : Nat) := shift n w k (lshrConst n w) x y

theorem lane_shlConst {n w d x i : Nat} (hi : i < n) :
    lane n w (shlConst n w d x) i = lane n w x i <<< d := by
  change lane n w (cut (w*n) (x <<< (d*n))) i = _
  rw [lane_cut hi]
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  rw [BitVec.getLsbD_shiftLeft, lane_getLsbD hj, testBit_shl_v hi,
      lane_getLsbD (show j-d < w by omega)]
  simp [hj, ← Nat.not_lt]

theorem lane_lshrConst {n w d x i : Nat} (hi : i < n) :
    lane n w (lshrConst n w d x) i = lane n w x i >>> d := by
  change lane n w (cut (w*n) x >>> (d*n)) i = _
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  rw [BitVec.getLsbD_ushiftRight, lane_getLsbD hj, testBit_shr_v, testBit_cut_v hi]
  by_cases h : d+j < w
  · rw [lane_getLsbD h, decide_eq_true h, Bool.and_true]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false h, Bool.and_false]

theorem bit0_lane {n x i : Nat} : (lane n 1 x i)[0] = x.testBit i := by
  rw [← BitVec.getLsbD_eq_getElem, lane_getLsbD (by decide), Nat.zero_mul, Nat.zero_add]

theorem lane_muxSkip {n w c x y i : Nat} (hi : i < n) :
    lane n w (muxSkip n w c x y) i =
      cond (lane n 1 c i)[0] (lane n w x i) (lane n w y i) := by
  have h : (lane n 1 c i)[0] = (cut n c).testBit i := by
    rw [bit0_lane, testBit_cut, decide_eq_true hi, Bool.and_true]
  unfold muxSkip
  simp only
  cases e : (cut n c).beq 0
  · rw [Bool.cond_false]
    cases e' : (cut n c).beq (mask n)
    · exact lane_mux hi
    · rw [h, Nat.eq_of_beq_eq_true e', testBit_mask, decide_eq_true hi]; rfl
  · rw [h, Nat.eq_of_beq_eq_true e, Nat.zero_testBit]; rfl

private theorem lane_shift {n w k x y i : Nat} (hi : i < n)
    {op : Nat → Nat → Nat} (s : BitVec w → Nat → BitVec w)
    (hok : ∀ d z, lane n w (op d z) i = s (lane n w z i) d)
    (zero : ∀ z, s z 0 = z)
    (plus : ∀ z a b, s z (a + b) = s (s z a) b)
    (large : ∀ z d, w ≤ d → s z d = 0) :
    lane n w (shift n w k op x y) i =
      s (lane n w x i) (lane n k y i).toNat := by
  let p := min (depth w) k
  have loop (q : Nat) (hq : q ≤ p) :
      lane n w (shiftLoop n w op q x (cut (p*n) y)) i =
        s (lane n w x i) ((lane n k y i).toNat % 2^q) := by
    induction q with
    | zero =>
        rw [Nat.pow_zero, Nat.mod_one, zero]
        rfl
    | succ q ih =>
      let z := shiftLoop n w op q x (cut (p*n) y)
      change lane n w
        (muxSkip n w (cut (p*n) y >>> (q*n)) (op (one q) z) z) i = _
      rw [lane_muxSkip hi, hok, ih (by omega), one_eq, bit0_lane,
          Nat.testBit_shiftRight, testBit_cut_v hi, decide_eq_true (show q < p from hq), Bool.and_true,
          ← lane_getLsbD (show q < k from Nat.lt_of_lt_of_le hq (Nat.min_le_right ..)),
          Nat.mod_pow_succ, ← Nat.toNat_testBit, plus]
      rw [show (lane n k y i).toNat.testBit q = (lane n k y i).getLsbD q by rfl]
      cases (lane n k y i).getLsbD q <;> simp [zero]
  let lo := shiftLoop n w op p x (cut (p*n) y)
  change lane n w
    (cond (p.beq k) lo (muxSkip n w (eq n k (lshrConst n k p y) 0) lo 0)) i = _
  cases h : p.beq k
  · rw [Bool.cond_false, lane_muxSkip hi, loop p (Nat.le_refl _), lane_eq hi,
        lane_lshrConst hi, lane_zero, lane_zero,
        ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofBool,
        decide_eq_true rfl, Bool.true_and]
    have guard : ((lane n k y i >>> p) == 0) = decide ((lane n k y i).toNat < 2^p) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
      rw [show (0 : BitVec k).toNat = 0 by simp, Nat.div_eq_zero_iff,
          or_iff_right (Nat.ne_of_gt (Nat.two_pow_pos p))]
    rw [guard]
    by_cases b : (lane n k y i).toNat < 2^p
    · rw [decide_eq_true b, Bool.cond_true, Nat.mod_eq_of_lt b]
    · rw [decide_eq_false b, Bool.cond_false]
      symm
      apply large
      have := Nat.ne_of_beq_eq_false h
      rw [show p = depth w by unfold p at *; omega] at b
      exact Nat.le_trans (le_pow_depth _) (Nat.le_of_not_gt b)
  · rw [Bool.cond_true, loop p (Nat.le_refl _), Nat.eq_of_beq_eq_true h,
        Nat.mod_eq_of_lt (lane n k y i).isLt]

theorem lane_shl {n w k x y i : Nat} (hi : i < n) :
    lane n w (shl n w k x y) i = lane n w x i <<< (lane n k y i).toNat :=
  lane_shift hi (· <<< ·) (fun _ _ => lane_shlConst hi)
    BitVec.shiftLeft_zero BitVec.shiftLeft_add (fun _ _ h => BitVec.shiftLeft_eq_zero h)

theorem lane_lshr {n w k x y i : Nat} (hi : i < n) :
    lane n w (lshr n w k x y) i = lane n w x i >>> (lane n k y i).toNat :=
  lane_shift hi (· >>> ·) (fun _ _ => lane_lshrConst hi)
    BitVec.ushiftRight_zero BitVec.shiftRight_add (fun _ _ h => BitVec.ushiftRight_eq_zero h)

end OAI.Tactic.SIMD.Vertical
