module

public import OAI.Tactic.SIMD.Vertical.Core

/-!
# Vertical SIMD: parallel prefix adder
-/

@[expose] public section

namespace OAI.Tactic.SIMD.Vertical

/-- Kogge-Stone doubling. Each bit position stores carry generate/propagate
for the block of up to `2^p` bits ending there. -/
def carryGP (n p x y : Nat) : Nat × Nat :=
  p.rec (Nat.land x y, Nat.xor x y) fun q gp =>
    let d := Nat.mul (one q) n
    (gp.1.lor (gp.2.land (gp.1.shiftLeft d)),
     gp.2.land (gp.2.shiftLeft d))

def add (n w x y : Nat) :=
  let g := (carryGP n (depth (w.sub 1)) x y).1
  cut (w.mul n) (Nat.xor (Nat.xor x y) (g.shiftLeft n))

def sub (n w x y : Nat) := Vertical.not n w (add n w (Vertical.not n w x) y)

private theorem carryGP_succ {n p x y : Nat} :
    carryGP n (p+1) x y = (
      (carryGP n p x y).1 ||| ((carryGP n p x y).2 &&&
        ((carryGP n p x y).1 <<< (one p*n))),
      (carryGP n p x y).2 &&& ((carryGP n p x y).2 <<< (one p*n))
    ) := rfl

private theorem carryGP_spec {n p x y i k : Nat} (hi : i < n) (c : Nat → Bool)
    (c0 : c 0 = false)
    (cs : ∀ j ≤ k, c (j+1) =
      Bool.atLeastTwo (x.testBit (j*n+i)) (y.testBit (j*n+i)) (c j)) :
    c (k+1) =
      ((carryGP n p x y).1.testBit (k*n+i) ||
       ((carryGP n p x y).2.testBit (k*n+i) && c (k+1 - 2^p))) := by
  induction p generalizing k with
  | zero =>
    change c (k+1) =
      ((x &&& y).testBit (k*n+i) || ((x ^^^ y).testBit (k*n+i) && c (k+1 - 2^0)))
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.pow_zero, Nat.add_sub_cancel,
      cs k (Nat.le_refl _)]
    cases x.testBit (k*n+i) <;> cases y.testBit (k*n+i) <;> cases c k <;> rfl
  | succ p ih =>
    rw [ih cs, carryGP_succ, one_eq]
    simp only [Nat.testBit_or, Nat.testBit_and, testBit_shl_v hi, Nat.pow_succ]
    by_cases h : 2^p ≤ k
    · rw [show k+1 - 2^p = (k - 2^p)+1 by omega,
          ih (k := k - 2^p) (fun j hj => cs j (Nat.le_trans hj (Nat.sub_le ..))),
          show k - 2^p + 1 - 2^p = k+1 - 2^p*2 by omega]
      simp [h, Bool.and_or_distrib_left, Bool.and_assoc, Bool.or_assoc]
    · rw [show k+1 - 2^p = 0 by omega, c0]
      simp [h]

private theorem carryGP_out {n p w x y i k : Nat} (hi : i < n) (hk : k < w)
    (hp : k < 2^p) :
    (carryGP n p x y).1.testBit (k*n+i) =
      BitVec.carry (k+1) (lane n w x i) (lane n w y i) false := by
  symm
  let c b := BitVec.carry b (lane n w x i) (lane n w y i) false
  have c0 : c 0 = false := BitVec.carry_zero
  change c (k+1) = _
  rw [carryGP_spec (p := p) (x := x) (y := y) hi c c0]
  · rw [show k+1 - 2^p = 0 by omega, c0, Bool.and_false, Bool.or_false]
  · intro j hj
    have hj' : j < w := by omega
    simp only [c, BitVec.carry_succ, lane_getLsbD hj']

theorem lane_add {n w x y i : Nat} (hi : i < n) :
    lane n w (add n w x y) i = lane n w x i + lane n w y i := by
  change lane n w (cut (w*n)
    ((x ^^^ y) ^^^ ((carryGP n (depth (w-1)) x y).1 <<< n))) i = _
  rw [lane_cut hi]
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [BitVec.getLsbD_add hk, lane_getLsbD hk, lane_getLsbD hk, lane_getLsbD hk,
      Nat.testBit_xor, Nat.testBit_xor, Bool.xor_assoc, Nat.testBit_shiftLeft]
  cases k with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add, decide_eq_false (by omega), BitVec.carry_zero]
    rfl
  | succ k =>
    rw [Nat.succ_mul, decide_eq_true (by omega), Bool.true_and,
      show k*n + n + i - n = k*n+i by omega,
      carryGP_out hi (show k < w by omega)
        (Nat.lt_of_lt_of_le (by omega) (le_pow_depth (w-1)))]

theorem lane_sub {n w x y i : Nat} (hi : i < n) :
    lane n w (sub n w x y) i = lane n w x i - lane n w y i := by
  rw [sub, lane_not hi, lane_add hi, lane_not hi]
  rw [BitVec.not_eq_neg_add, BitVec.not_eq_neg_add]
  grind

end OAI.Tactic.SIMD.Vertical
