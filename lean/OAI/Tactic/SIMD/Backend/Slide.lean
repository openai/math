module
public import OAI.Tactic.SIMD.Backend.Chunks

/-!
Cheap realignment for equal-length rows.
-/

@[expose] public section
namespace OAI.Tactic.SIMD.Backend

open Vertical

def slideRows (w n d x y : Nat) :=
  let k := n.sub d
  cut (w.mul n) <| mux n w (mask k) (x.shiftRight d) (y.shiftLeft k)

theorem lane_slideRows {w n d x y i : Nat} (hi : i < n) (hd : d ≤ n) :
    lane n w (slideRows w n d x y) i =
    if d+i < n then lane n w x (d+i) else lane n w y (d+i-n) := by
  change lane n w (cut (w*n) (mux n w (mask (n-d)) (x >>> d) (y <<< (n-d)))) i = _
  rw [lane_cut hi, lane_mux hi, ← BitVec.getLsbD_eq_getElem,
      lane_getLsbD (by decide), Nat.zero_mul, Nat.zero_add, testBit_mask]
  split
  · rw [decide_eq_true (by omega), Bool.cond_true]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [lane_getLsbD hk, lane_getLsbD hk, Nat.testBit_shiftRight]
    congr 1
    omega
  · rw [decide_eq_false (by omega), Bool.cond_false]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [lane_getLsbD hk, lane_getLsbD hk, Nat.testBit_shiftLeft,
        decide_eq_true (by omega), Bool.true_and]
    congr 1
    omega

def Block.slide (w : Nat) (f : Col w) (a n d : Nat)
    (x : Block w f ⟨a,n⟩) (y : Block w f ⟨a+n,n⟩)
    (hd : Nat.ble d n = true) : Block w f ⟨a+d,n⟩ :=
  ⟨slideRows w n d x.val y.val, by
    intro i hi
    change i < n at hi
    change lane n w _ i = f (a+d+i)
    have := Nat.le_of_ble_eq_true hd
    rw [lane_slideRows hi this]
    split
    · rw [Nat.add_assoc]
      exact x.proof _ (show d+i < n from by omega)
    · rw [show a+d+i = a+n+(d+i-n) by omega]
      exact y.proof _ (show d+i-n < n from by omega)⟩

end OAI.Tactic.SIMD.Backend
