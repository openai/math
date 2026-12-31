module

public import OAI.Tactic.SIMD.Vertical.Core

/-!
# Vertical SIMD: replication and mux
-/

@[expose] public section

namespace OAI.Tactic.SIMD.Vertical

/-- Broadcast the low plane to `w` planes. Repeated (almost) doubling. -/
def splatAux (n x p : Nat) : Nat → Nat :=
  p.rec (fun w => cut (w.mul n) x) fun _ ih w =>
    let d := w.div 2
    let y := ih (w.sub d)
    Nat.lor y (y.shiftLeft (d.mul n))

def splat (n w x : Nat) : Nat := splatAux n x (depth w) w

def mux (n w c x y : Nat) : Nat :=
  Nat.xor (Nat.land (splat n w c) (x.xor y)) y

theorem testBit_splat {n w x i k : Nat} (hi : i < n) :
    (splat n w x).testBit (k*n+i) = (x.testBit i && decide (k < w)) := by
  suffices H : ∀ (p : Nat), w ≤ 2^p →
      (splatAux n x p w).testBit (k*n+i) = (x.testBit i && decide (k < w)) from
    H _ (le_pow_depth w)
  intro p hp
  induction p generalizing w k with
  | zero =>
    change (cut (w*n) x).testBit (k*n+i) = _
    rw [testBit_cut_v hi]
    by_cases h : k < w
    · rw [show k = 0 by rw [Nat.pow_zero] at hp; omega, Nat.zero_mul, Nat.zero_add]
    · rw [decide_eq_false h, Bool.and_false, Bool.and_false]
  | succ p ih =>
    rw [Nat.pow_succ] at hp
    change ((splatAux n x p (w-w/2)) |||
      (splatAux n x p (w-w/2) <<< ((w/2)*n))).testBit (k*n+i) = _
    have hw : w-w/2 ≤ 2^p := by omega
    rw [Nat.testBit_or, testBit_shl_v hi, ih hw, ih hw]
    grind

theorem lane_splat {n w x i : Nat} (hi : i < n) :
    lane n w (splat n w x) i = cond (x.testBit i) (BitVec.allOnes w) 0 := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [lane_getLsbD hk, testBit_splat hi]
  cases x.testBit i
  · exact BitVec.getLsbD_zero.symm
  · exact BitVec.getLsbD_allOnes.symm

theorem lane_mux {n w c x y i : Nat} (hi : i < n) :
    lane n w (mux n w c x y) i =
      cond (lane n 1 c i)[0] (lane n w x i) (lane n w y i) := by
  rw [mux, lane_xor hi, lane_and hi, lane_xor hi, lane_splat hi,
      ← BitVec.getLsbD_eq_getElem, lane_getLsbD (show 0 < 1 by decide),
      Nat.zero_mul, Nat.zero_add]
  cases c.testBit i <;> simp [BitVec.xor_assoc]

end OAI.Tactic.SIMD.Vertical
