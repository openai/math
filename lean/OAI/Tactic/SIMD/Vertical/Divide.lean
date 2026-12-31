module

public import OAI.Tactic.SIMD.Vertical.Shift
public import OAI.Tactic.SIMD.Vertical.Compare
public import OAI.Tactic.SIMD.Vertical.Add

/-!
# Vertical SIMD: division (slow)
-/

@[expose] public section

namespace OAI.Tactic.SIMD.Vertical

def shiftIn (n w x c : Nat) := cut (w.mul n) (append n w 1 x c)

def divStep (n w x y j : Nat) (qr : Nat × Nat) : Nat × Nat :=
  let r := shiftIn n w qr.2 (extract n w j 1 x)
  let borrow := ult n w r y
  (shiftIn n w qr.1 (Vertical.not n 1 borrow), muxSkip n w borrow r (sub n w r y))

def divLoop (n w x y s : Nat) : Nat × Nat → Nat × Nat :=
  s.rec (fun qr => qr) fun j ih qr => ih (divStep n w x y j qr)

def udiv (n w x y : Nat) :=
  muxSkip n w (eq n w y 0) 0 (divLoop n w x y w (0,0)).1

def umod (n w x y : Nat) :=
  muxSkip n w (eq n w y 0) x (divLoop n w x y w (0,0)).2

private theorem lane_shiftIn {n w x c i : Nat} (hi : i < n) :
    lane n w (shiftIn n w x c) i = (lane n w x i).shiftConcat (lane n 1 c i)[0] := by
  change lane n w (cut (w*n) (append n w 1 x c)) i = _
  rw [lane_cut hi]
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  rw [lane_getLsbD hj, ← lane_getLsbD (show j < w+1 by omega), lane_append hi,
    BitVec.getLsbD_append, BitVec.getLsbD_shiftConcat, decide_eq_true hj, Bool.true_and]
  cases j with
  | zero => rfl
  | succ => simp

private theorem bit0_extract {j w : Nat} {x : BitVec w} :
    (x.extractLsb' j 1)[0] = x.getLsbD j := by
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb']
  simp

private theorem bit0_ofBool (b : Bool) : (BitVec.ofBool b)[0] = b := by
  cases b <;> rfl

private def StateMatches (n w i s : Nat) (qr : Nat × Nat)
    (scalar : BitVec.DivModState w) : Prop :=
  scalar.wn = s ∧ lane n w qr.1 i = scalar.q ∧ lane n w qr.2 i = scalar.r

private theorem matches_step {n w x y i s : Nat} {qr : Nat × Nat}
    {scalar : BitVec.DivModState w} (hi : i < n)
    (h : StateMatches n w i (s+1) qr scalar) :
    StateMatches n w i s (divStep n w x y s qr)
      (BitVec.divSubtractShift ⟨lane n w x i, lane n w y i⟩ scalar) := by
  rcases h with ⟨hw,hq,hr⟩
  simp only [StateMatches, divStep, lane_muxSkip hi, lane_sub hi, lane_shiftIn hi,
    lane_not hi, BitVec.getElem_not, lane_ult hi, bit0_ofBool, lane_extract hi,
    bit0_extract, hq, hr, BitVec.divSubtractShift, hw, Nat.add_sub_cancel,
    BitVec.ult_eq_decide, BitVec.lt_def]
  split
  · rename_i h; rw [decide_eq_true h]; exact ⟨rfl, rfl, rfl⟩
  · rename_i h; rw [decide_eq_false h]; exact ⟨rfl, rfl, rfl⟩

private theorem matches_loop {n w x y i s : Nat} {qr : Nat × Nat}
    {scalar : BitVec.DivModState w} (hi : i < n)
    (h : StateMatches n w i s qr scalar) :
    StateMatches n w i 0 (divLoop n w x y s qr)
      (BitVec.divRec s ⟨lane n w x i, lane n w y i⟩ scalar) := by
  induction s generalizing qr scalar with
  | zero => exact h
  | succ s ih => exact ih (matches_step (x := x) (y := y) hi h)

private theorem lane_divPair {n w x y i : Nat} (hi : i < n) :
    lane n w (udiv n w x y) i = lane n w x i / lane n w y i ∧
    lane n w (umod n w x y) i = lane n w x i % lane n w y i := by
  simp only [udiv, umod, lane_muxSkip hi, lane_eq hi, lane_zero, bit0_ofBool]
  by_cases hy : lane n w y i = 0
  · rw [hy, BEq.refl, Bool.cond_true, Bool.cond_true]
    exact ⟨BitVec.udiv_zero.symm, BitVec.umod_zero.symm⟩
  · have hp : 0#w < lane n w y i := by
      rw [BitVec.lt_def]
      have hne : (lane n w y i).toNat ≠ (0#w).toNat := fun h => hy (BitVec.toNat_inj.mp h)
      simpa using Nat.pos_of_ne_zero (by simpa using hne)
    rw [beq_eq_false_iff_ne.mpr hy, Bool.cond_false, Bool.cond_false,
        BitVec.udiv_eq_divRec hp, BitVec.umod_eq_divRec hp]
    have init : StateMatches n w i w (0,0) (BitVec.DivModState.init w) :=
      ⟨rfl, lane_zero, lane_zero⟩
    exact (matches_loop hi init).2

theorem lane_udiv {n w x y i : Nat} (hi : i < n) :
    lane n w (udiv n w x y) i = lane n w x i / lane n w y i :=
  (lane_divPair hi).1

theorem lane_umod {n w x y i : Nat} (hi : i < n) :
    lane n w (umod n w x y) i = lane n w x i % lane n w y i :=
  (lane_divPair hi).2

end OAI.Tactic.SIMD.Vertical
