module
public import OAI.Tactic.SIMD.Vertical.Core

/-!
# Applying one routing of rows plane-by-plane

Used to implement slicing and concatenation on large chunks, with less
bit work than some fully-parallel algorithms. Divide and conquer in the
plane dimension; cuts/merges move contiguous bits. We use logarithmic
recursion to build a zipper by doubling.

Time tradeoff: linear scalar cost in the number of planes.
-/

@[expose] public section
namespace OAI.Tactic.SIMD.Vertical.Doubling

abbrev Op := Nat → Nat → Nat

/-- Starting from a zipper for `t` planes, build one for `2^p*t` planes. -/
def build (a b n p : Nat) : Nat → Op → Op :=
  p.rec (fun _ f => f) fun _ ih t f =>
    let l := t.mul a
    let r := t.mul b
    let k := t.mul n
    ih (t.add t) fun x y =>
      Nat.lor (f (x.land (mask l)) (y.land (mask r)))
        ((f (x.shiftRight l) (y.shiftRight r)).shiftLeft k)

/-- Apply an operation uniformly to each plane, low `w` planes only
on output. Inputs of `a,b` rows, output of `n` rows. -/
def zip (a b n w : Nat) (plane : Op) (x y : Nat) :=
  cut (w.mul n) (build a b n (depth w) 1 plane x y)

private def Copies (a b n t i : Nat) (rhs : Bool) (j : Nat) (f : Op) : Prop :=
  ∀ x y k, (f x y).testBit (k*n+i) =
    (decide (k < t) && (cond rhs y x).testBit (k * (cond rhs b a) + j))

private theorem copies_build {a b n t i : Nat} {rhs : Bool} {j : Nat} {f : Op}
    (hi : i < n) (hj : j < cond rhs b a) (hf : Copies a b n t i rhs j f) (p : Nat) :
    Copies a b n (2^p*t) i rhs j (build a b n p t f) := by
  induction p generalizing t f with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact hf
  | succ p ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.two_mul]
    change Copies a b n (2^p*(t+t)) i rhs j (build a b n p (t+t) fun x y =>
      f (cut (t*a) x) (cut (t*b) y) |||
        ((f (x >>> (t*a)) (y >>> (t*b))) <<< (t*n)))
    apply ih
    intro x y k
    rw [Nat.testBit_or, testBit_shl_v hi, hf, hf]
    cases rhs <;> simp only [Bool.cond_false, Bool.cond_true] at hj ⊢ <;>
      rw [testBit_cut_v hj, testBit_shr_v]
    all_goals
      by_cases hk : k < t
      · simp [hk, Nat.not_le_of_gt hk, show k < t+t by omega]
      · have h : t ≤ k := Nat.le_of_not_gt hk
        simp [hk, h, Nat.add_sub_of_le h, show k - t < t ↔ k < t+t by omega]

private theorem lane_zip {a b n w x y i : Nat} (rhs : Bool) (j : Nat) {f : Op}
    (hi : i < n) (hj : j < cond rhs b a) (hf : Copies a b n 1 i rhs j f) :
    lane n w (zip a b n w f x y) i =
      lane (cond rhs b a) w (cond rhs y x) j := by
  change lane n w (cut (w*n) _) i = _
  rw [lane_cut hi]
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [lane_getLsbD hk, lane_getLsbD hk, copies_build hi hj hf, Nat.mul_one,
    decide_eq_true (Nat.lt_of_lt_of_le hk (le_pow_depth _)), Bool.true_and]

def slice (w m start n x : Nat) :=
  zip m 0 n w (fun a _ => (a.shiftRight start).land (mask n)) x 0

def join (w m n x y : Nat) :=
  zip m n (m.add n) w
    (fun a b => (a.land (mask m)).lor ((b.land (mask n)).shiftLeft m)) x y

theorem lane_slice {w m start n x i : Nat} (hn : start + n ≤ m) (hi : i < n) :
    lane n w (slice w m start n x) i = lane m w x (start+i) := by
  unfold slice
  refine lane_zip false (start+i) hi (show start+i < m by omega) ?_
  intro a _ k
  change (cut n (a >>> start)).testBit _ = (decide (k<1) && a.testBit (k*m+(start+i)))
  rw [testBit_cut, Nat.testBit_shiftRight]
  cases k with
  | zero => simp [hi]
  | succ k => simp [show ¬((k+1)*n+i < n) by rw [Nat.succ_mul]; omega]

theorem lane_join {w m n x y i : Nat} (hi : i < m+n) :
    lane (m+n) w (join w m n x y) i =
      if i < m then lane m w x i else lane n w y (i-m) := by
  change lane (m+n) w (zip m n (m+n) w
    (fun a b => cut m a ||| ((cut n b) <<< m)) x y) i = _
  split
  · rename_i h
    refine lane_zip false i hi h ?_
    intro a b k
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_cut, testBit_cut]
    cases k with
    | zero => simp [h, Nat.not_le_of_gt h]
    | succ k =>
      rw [Nat.succ_mul, decide_eq_false (by omega)]
      simp [show ¬(k*(m+n)+(m+n)+i-m < n) by omega]
  · rename_i h
    have hj : i-m < n := by omega
    refine lane_zip true (i-m) hi hj ?_
    intro a b k
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_cut, testBit_cut]
    cases k with
    | zero => simp [h, Nat.le_of_not_gt h, hj]
    | succ k =>
      rw [Nat.succ_mul, decide_eq_false (by omega)]
      simp [show ¬(k*(m+n)+(m+n)+i-m < n) by omega]

end OAI.Tactic.SIMD.Vertical.Doubling
