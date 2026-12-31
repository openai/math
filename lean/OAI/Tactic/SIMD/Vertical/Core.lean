module

public import OAI.Tactic.SIMD.Lane

/-!
# Vertical SIMD: primitives

Operations designed to reduce quickly in the kernel: definitions use the raw
`Nat` constants rather than type-class notation, and `Nat.rec` for recursion.
See `Vertical.Basic` for API conventions.
-/

@[expose] public section

namespace OAI.Tactic.SIMD.Vertical

def one (b : Nat) := Nat.shiftLeft 1 b
def mask (b : Nat) := Nat.sub (one b) 1
def cut (b x : Nat) := Nat.land x (mask b)

/-- Ceiling log₂ (0 at 0). -/
def depth (n : Nat) := cond (Nat.ble 2 n) (Nat.succ (n.sub 1).log2) 0

def not (n w x : Nat) := Nat.xor x (mask (w.mul n))
def append (n _hi lo x y : Nat) :=
  let b := lo.mul n
  Nat.lor (Nat.shiftLeft x b) (cut b y)

def extract (n w start len x : Nat) :=
  let y := cond (start.beq 0) x (x.shiftRight (start.mul n))
  cut (Nat.mul (min len (w.sub start)) n) y

theorem one_eq (b : Nat) : one b = 2^b := Nat.one_shiftLeft b
theorem testBit_mask {b i : Nat} : (mask b).testBit i = decide (i < b) := by
  unfold mask
  rw [one_eq]
  exact Nat.testBit_two_pow_sub_one b i

theorem testBit_cut {b x i : Nat} :
    (cut b x).testBit i = (x.testBit i && decide (i < b)) := by
  change (x &&& mask b).testBit i = _
  rw [Nat.testBit_and, testBit_mask]

theorem le_pow_depth (n : Nat) : n ≤ 2^depth n := by
  unfold depth
  by_cases hn : 2 ≤ n
  · rw [Nat.ble_eq_true_of_le hn]
    have := Nat.lt_log2_self (n := n-1)
    change n ≤ 2^((n-1).log2 + 1)
    omega
  · exact Nat.le_trans (m := 1) (by omega) (Nat.two_pow_pos _)

theorem offset_lt_iff {n i k w : Nat} (hi : i < n) : k*n+i < w*n ↔ k < w := by
  constructor
  · intro h
    by_cases hk : k < w
    · exact hk
    · have := Nat.mul_le_mul_right n (show w ≤ k by omega)
      omega
  · intro hk
    have := Nat.mul_le_mul_right n hk
    rw [Nat.succ_mul] at this
    omega

theorem testBit_mask_v {n w i k : Nat} (hi : i < n) :
    (mask (w*n)).testBit (k*n+i) = decide (k < w) := by
  simp only [testBit_mask, offset_lt_iff hi]

theorem testBit_cut_v {n w x i k : Nat} (hi : i < n) :
    (cut (w*n) x).testBit (k*n+i) = (x.testBit (k*n+i) && decide (k < w)) := by
  simp only [testBit_cut, offset_lt_iff hi]

theorem testBit_shl_v {n x d i k : Nat} (hi : i < n) :
    (x <<< (d*n)).testBit (k*n+i) =
      (decide (d ≤ k) && x.testBit ((k-d)*n+i)) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : d ≤ k
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_mul, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    simp
  · have h' := (offset_lt_iff hi).2 (Nat.lt_of_not_ge h)
    simp [h, Nat.not_le_of_gt h']

theorem testBit_shr_v {n x d i k : Nat} :
    (x >>> (d*n)).testBit (k*n+i) = x.testBit ((d+k)*n+i) := by
  rw [Nat.testBit_shiftRight, Nat.add_mul, Nat.add_assoc]

theorem lane_and {n w x y i : Nat} (_hi : i < n) :
    lane n w (Nat.land x y) i = lane n w x i &&& lane n w y i := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [BitVec.getLsbD_and, lane_getLsbD hk, lane_getLsbD hk, lane_getLsbD hk]
  exact Nat.testBit_and ..

theorem lane_or {n w x y i : Nat} (_hi : i < n) :
    lane n w (Nat.lor x y) i = lane n w x i ||| lane n w y i := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [BitVec.getLsbD_or, lane_getLsbD hk, lane_getLsbD hk, lane_getLsbD hk]
  exact Nat.testBit_or ..

theorem lane_xor {n w x y i : Nat} (_hi : i < n) :
    lane n w (Nat.xor x y) i = lane n w x i ^^^ lane n w y i := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [BitVec.getLsbD_xor, lane_getLsbD hk, lane_getLsbD hk, lane_getLsbD hk]
  exact Nat.testBit_xor ..

theorem lane_zero {n w i : Nat} : lane n w 0 i = 0 := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [lane_getLsbD hk, Nat.zero_testBit]
  exact BitVec.getLsbD_zero.symm

theorem lane_one_bit {n x i : Nat} :
    lane n 1 x i = BitVec.ofBool (x.testBit i) := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [lane_getLsbD hk, BitVec.getLsbD_ofBool, show k = 0 by omega]
  simp only [Nat.zero_mul, Nat.zero_add, decide_true, Bool.true_and]

theorem lane_mask {n w i : Nat} (hi : i < n) :
    lane n w (mask (w*n)) i = BitVec.allOnes w := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [BitVec.getLsbD_allOnes, lane_getLsbD hk, testBit_mask_v hi]

theorem lane_cut {n w x i : Nat} (hi : i < n) :
    lane n w (cut (w*n) x) i = lane n w x i := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [lane_getLsbD hk, lane_getLsbD hk, testBit_cut_v hi, decide_eq_true hk, Bool.and_true]

theorem lane_not {n w x i : Nat} (hi : i < n) :
    lane n w (Vertical.not n w x) i = ~~~(lane n w x i) := by
  change lane _ _ (x ^^^ mask (w*n)) i = _
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [BitVec.getLsbD_not, lane_getLsbD hk, lane_getLsbD hk, Nat.testBit_xor,
    testBit_mask_v hi, decide_eq_true hk]
  cases x.testBit (k*n+i) <;> rfl

theorem lane_append {n h l x y i : Nat} (hi : i < n) :
    lane n (h+l) (append n h l x y) i = lane n h x i ++ lane n l y i := by
  change lane _ _ ((x <<< (l*n)) ||| cut (l*n) y) i = _
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [lane_getLsbD hk, Nat.testBit_or, testBit_shl_v hi, testBit_cut_v hi,
    BitVec.getLsbD_append]
  split
  next hkl => rw [lane_getLsbD hkl]; simp [hkl, Nat.not_le_of_gt hkl]
  next hkl =>
    rw [lane_getLsbD (show k-l < h by omega)]
    simp [hkl, Nat.le_of_not_gt hkl]

theorem lane_extract {n w start len x i : Nat} (hi : i < n) :
    lane n len (extract n w start len x) i =
      (lane n w x i).extractLsb' start len := by
  have h : extract n w start len x =
      cut (min len (w-start) * n) (x >>> (start*n)) := by
    cases start with
    | zero => simp [extract]
    | succ => rfl
  rw [h]
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [lane_getLsbD hk, testBit_cut_v hi, testBit_shr_v,
    BitVec.getLsbD_extractLsb', decide_eq_true hk, Bool.true_and]
  by_cases hs : start+k < w
  · rw [lane_getLsbD hs, decide_eq_true (by omega), Bool.and_true]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (by omega), Bool.and_false]

end OAI.Tactic.SIMD.Vertical
