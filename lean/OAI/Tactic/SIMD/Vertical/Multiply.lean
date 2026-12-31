module

public import OAI.Tactic.SIMD.Vertical.Shift
public import OAI.Tactic.SIMD.Vertical.Add

/-!
# Vertical SIMD: multiplication by partial products
-/

@[expose] public section

namespace OAI.Tactic.SIMD.Vertical

/-- Carry-save add; returns two words summing to a+b+c. -/
def csa (n w a b c : Nat) : Nat × Nat :=
  let p := Nat.xor a b
  (p.xor c, shlConst n w 1 (Nat.lor (a.land b) (p.land c)))

def mulTerm (n w x y j : Nat) : Nat :=
  muxSkip n w (extract n w j 1 y) (shlConst n w j x) 0

def mulLoop (n w x y s : Nat) : Nat × Nat :=
  s.rec (mulTerm n w x y 0, 0) fun j ab =>
    let c := mulTerm n w x y j.succ
    cond (c.beq 0) ab (csa n w ab.1 ab.2 c)

def mul (n w x y : Nat) :=
  let ab := mulLoop n w x y w
  add n w ab.1 ab.2

private theorem double {w : Nat} (x : BitVec w) : x <<< 1 = x + x := by
  rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq,
      Nat.pow_one, Nat.mul_two]

private theorem halfAdd {w : Nat} (x y : BitVec w) :
    (x ^^^ y) + ((x &&& y) + (x &&& y)) = x + y := by
  have a (x y : BitVec w) : (x &&& ~~~y) + (x &&& y) = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero] <;> ext i <;> simp <;> grind
  have b := a y x
  rw [BitVec.and_comm y x] at b
  have c : (x &&& ~~~y) + (y &&& ~~~x) = x ^^^ y := by
    rw [BitVec.add_eq_or_of_and_eq_zero] <;> ext i <;> simp <;> grind
  calc
    _ = ((x &&& ~~~y) + (x &&& y)) + ((y &&& ~~~x) + (x &&& y)) := by rw [← c]; grind
    _ = _ := by rw [a, b]

private theorem fullAdd {w : Nat} (a b c : BitVec w) :
    ((a ^^^ b) ^^^ c) + (((a &&& b) ||| ((a ^^^ b) &&& c)) <<< 1) =
    a + b + c := by
  rw [double, ← BitVec.add_eq_or_of_and_eq_zero]
  · have := halfAdd a b
    have := halfAdd (a ^^^ b) c
    grind
  · ext i; simp; grind

private def represented (n w i : Nat) (ab : Nat × Nat) :=
  lane n w ab.1 i + lane n w ab.2 i

private theorem represented_step {n w i c : Nat} (hi : i < n) (ab : Nat × Nat) :
    represented n w i (cond (c.beq 0) ab (csa n w ab.1 ab.2 c)) =
      represented n w i ab + lane n w c i := by
  cases e : c.beq 0
  · simp only [Bool.cond_false, represented, csa, lane_shlConst hi, lane_xor hi,
      lane_and hi, lane_or hi]
    exact fullAdd ..
  · rw [Bool.cond_true, Nat.eq_of_beq_eq_true e, lane_zero, show (0 : BitVec w) = 0#w by rfl, BitVec.add_zero]

private theorem lane_mulTerm {n w x y i j : Nat} (hi : i < n) :
    lane n w (mulTerm n w x y j) i =
      if (lane n w y i).getLsbD j then lane n w x i <<< j else 0 := by
  rw [mulTerm, lane_muxSkip hi, lane_extract hi, lane_shlConst hi, lane_zero,
      ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb',
      decide_eq_true (by decide), Bool.true_and, Nat.add_zero]
  cases (lane n w y i).getLsbD j <;> rfl

private theorem represented_mulLoop {n w x y i s : Nat} (hi : i < n) :
    represented n w i (mulLoop n w x y s) =
      BitVec.mulRec (lane n w x i) (lane n w y i) s := by
  induction s with
  | zero =>
    change lane n w (mulTerm n w x y 0) i + lane n w 0 i = _
    rw [lane_zero, show (0 : BitVec w) = 0#w by rfl, BitVec.add_zero, lane_mulTerm hi,
        BitVec.shiftLeft_zero, BitVec.mulRec_zero_eq]
  | succ j ih =>
    let ab := mulLoop n w x y j
    let c := mulTerm n w x y (j+1)
    change represented n w i (cond (c.beq 0) ab (csa n w ab.1 ab.2 c)) = _
    rw [represented_step hi, ih, lane_mulTerm hi, BitVec.mulRec_succ_eq]

theorem lane_mul {n w x y i : Nat} (hi : i < n) :
    lane n w (mul n w x y) i = lane n w x i * lane n w y i := by
  simp only [mul]
  rw [lane_add hi, BitVec.mul_eq_mulRec]
  exact represented_mulLoop hi

end OAI.Tactic.SIMD.Vertical
