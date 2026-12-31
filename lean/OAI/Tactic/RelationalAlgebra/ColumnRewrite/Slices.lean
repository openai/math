module

public import OAI.Tactic.BitVec
public import OAI.Tactic.RelationalAlgebra.ColumnRewrite.Scalar

/-!
Rewriting bit slices. Normalizer pushes extracts through append, mux,
bitwise operations and (optionally) lookup; fuses adjacent extracts.
Also treats shifts by literals and powers-of-two arithmetic as static
wirings.
-/

public section
namespace OAI.Tactic.RelationalAlgebra.ColumnRewrite
open OAI.Tactic.SIMD

open Col
variable (n : Nat)

theorem appLeft (w) (x : Col w) (y : Col 0) : Same n (app w 0 x y) x :=
  same fun _ _ => by simp [app]

theorem appRight (w) (x : Col 0) (y : Col w) : Same n (app 0 w x y) y :=
  ⟨fun _ _ => by rw [app, BitVec.append_of_zero_width _ _ rfl, BitVec.toNat_cast]⟩

theorem groupLeft (i j k) (x : Col i) (y : Col j) (z : Col k) :
    Same n (app i (j+k) x (app j k y z)) (app (i+j) k (app i j x y) z) :=
  ⟨fun _ _ => by simp only [app, BitVec.append_assoc, BitVec.toNat_cast]⟩

theorem groupRight (i j k) (x : Col i) (y : Col j) (z : Col k) :
    Same n (app (i+j) k (app i j x y) z) (app i (j+k) x (app j k y z)) :=
  ⟨fun _ _ => by simp only [app, BitVec.append_assoc, BitVec.toNat_cast]⟩

theorem fuse (w s h l) (x : Col w) :
    Same n (app h l (extract w (s+l) h x) (extract w s l x)) (extract w s (h+l) x) :=
  same fun _ _ => by
    simp only [app, extract, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl]

theorem split (w s h l) (x : Col w) :
    Same n (extract w s (h+l) x) (app h l (extract w (s+l) h x) (extract w s l x)) :=
  symm _ _ _ _ (fuse n w s h l x)

theorem extractId (w) (x : Col w) : Same n (extract w 0 w x) x :=
  same fun _ _ => by simp [extract]

theorem extractHigh (w s k) (x : Col w) (h : w.ble s = true) :
    Same n (extract w s k x) (lit k 0) :=
  same fun _ _ => by
    simp at h
    simp only [extract, lit]
    refine BitVec.eq_of_getLsbD_eq fun i _ => ?_
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_of_ge _ _ (by omega : w ≤ s+i)]
    simp

theorem extractLeft (w k s r) (x : Col w) (y : Col k) (h : k.ble s = true) :
    Same n (extract (w+k) s r (app w k x y)) (extract w (s-k) r x) :=
  same fun _ _ => by
    simp only [extract, app]
    exact BitVec.extractLsb'_append_eq_of_le (by simpa using h)

theorem extractRight (w k s r) (x : Col w) (y : Col k) (h : Nat.ble (s+r) k = true) :
    Same n (extract (w+k) s r (app w k x y)) (extract k s r y) :=
  same fun _ _ => by
    simp only [extract, app]
    exact BitVec.extractLsb'_append_eq_of_add_le (by simpa using h)

theorem extractExtract (w t k s r) (x : Col w) (h : Nat.ble (s+r) k = true) :
    Same n (extract k s r (extract w t k x)) (extract w (t+s) r x) :=
  same fun _ _ => by
    simp at h
    simp only [extract]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp [hi, show s+i < k by omega, Nat.add_assoc]

theorem extractMux (w s k) (c : Col 1) (x y : Col w) :
    Same n (extract w s k (mux w c x y)) (mux k c (extract w s k x) (extract w s k y)) :=
  same fun i _ => by
    simp only [extract, mux]
    cases (c i)[0] <;> rfl

theorem extractNot (w s k) (x : Col w) (h : Nat.ble (s+k) w = true) :
    Same n (extract w s k (Col.not w x)) (Col.not k (extract w s k x)) :=
  same fun _ _ => by
    simp at h
    simp only [extract, Col.not]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp [hi, show s+i < w by omega]

theorem extractAnd (w s k) (x y : Col w) :
    Same n (extract w s k (Col.and w x y))
      (Col.and k (extract w s k x) (extract w s k y)) :=
  same fun _ _ => by simp [extract, Col.and, BitVec.extractLsb'_and]

theorem extractOr (w s k) (x y : Col w) :
    Same n (extract w s k (Col.or w x y))
      (Col.or k (extract w s k x) (extract w s k y)) :=
  same fun _ _ => by simp [extract, Col.or, BitVec.extractLsb'_or]

theorem extractXor (w s k) (x y : Col w) :
    Same n (extract w s k (Col.xor w x y))
      (Col.xor k (extract w s k x) (extract w s k y)) :=
  same fun _ _ => by simp [extract, Col.xor, BitVec.extractLsb'_xor]

/-! Static shifts. -/

theorem litNat {w c : Nat} (h : c.blt (radix w) = true) (i) :
    (lit w c i).toNat = c := by
  rw [lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  simpa [radix_eq] using h

theorem zeroShl (w k) (y : Col k) : Same n (shl w k (lit w 0) y) (lit w 0) :=
  same fun _ _ => by simp [shl, lit, BitVec.zero_shiftLeft]

theorem zeroLshr (w k) (y : Col k) : Same n (lshr w k (lit w 0) y) (lit w 0) :=
  same fun _ _ => by simp [lshr, lit, BitVec.zero_ushiftRight]

theorem shlLarge (w k s : Nat) (x : Col w) (h : s.blt (radix k) = true) (h' : w.ble s = true) :
    Same n (shl w k x (lit k s)) (lit w 0) :=
  same fun _ _ => by
    rw [shl, litNat h, BitVec.shiftLeft_eq_zero (by simpa using h')]
    rfl

theorem shlLit (w k s : Nat) (x : Col w) (h : s.blt (radix k) = true) (h' : s.blt w = true) :
    Same n (shl w k x (lit k s)) (app (w-s) s (extract w 0 (w-s) x) (lit s 0)) :=
  ⟨fun _ _ => by
    rw [shl, litNat h, BitVec.shiftLeft_eq_concat_of_lt (by simpa using h'), BitVec.toNat_cast]
    rfl⟩

theorem lshrLarge (w k s : Nat) (x : Col w) (h : s.blt (radix k) = true) (h' : w.ble s = true) :
    Same n (lshr w k x (lit k s)) (lit w 0) :=
  same fun _ _ => by
    rw [lshr, litNat h, BitVec.ushiftRight_eq_zero (by simpa using h')]
    rfl

theorem lshrLit (w k s : Nat) (x : Col w) (h : s.blt (radix k) = true) :
    Same n (lshr w k x (lit k s)) (extract w s w x) :=
  same fun _ _ => by rw [lshr, litNat h, extract, BitVec.extractLsb'_eq_ushiftRight]

private theorem litPow (w s i) : lit w (radix s) i = BitVec.twoPow w s := by
  rw [lit, ← BitVec.toNat_inj, BitVec.toNat_twoPow, BitVec.toNat_ofNat, radix_eq]

theorem mulPow (w s : Nat) (x : Col w) (h : s.blt w = true) :
    Same n (mul w x (lit w (radix s))) (app (w-s) s (extract w 0 (w-s) x) (lit s 0)) :=
  ⟨fun _ _ => by
    rw [mul, litPow, BitVec.mul_twoPow_eq_shiftLeft]
    rw [BitVec.shiftLeft_eq_concat_of_lt (by simpa using h), BitVec.toNat_cast]
    rfl⟩

theorem divPow (w s : Nat) (x : Col w) (h : s.blt w = true) :
    Same n (udiv w x (lit w (radix s))) (extract w s w x) :=
  same fun _ _ => by
    rw [udiv, litPow, extract, BitVec.extractLsb'_eq_ushiftRight, BitVec.udiv_twoPow_eq_of_lt (by simpa using h)]

theorem modPow (w s : Nat) (x : Col w) (h : s.blt w = true) :
    Same n (umod w x (lit w (radix s))) (app (w-s) s (lit (w-s) 0) (extract w 0 s x)) :=
  ⟨fun _ _ => by
    rw [umod, litPow, BitVec.toNat_umod, BitVec.toNat_twoPow_of_lt (by simpa using h)]
    simp [app, extract, lit]⟩

/-! Split comparisons at tuple boundaries. -/

private theorem parts {h l} (x : BitVec (h+l)) :
    x.extractLsb' l h ++ x.extractLsb' 0 l = x := by
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega),
    BitVec.extractLsb'_eq_self]

variable (h l : Nat) (x y : Col (h+l))
local notation "hi" => extract (h+l) l h
local notation "lo" => extract (h+l) 0 l

theorem eqSplit :
    Same n (Col.eq (h+l) x y)
      (Col.and 1 (Col.eq h (hi x) (hi y)) (Col.eq l (lo x) (lo y))) :=
  same fun i _ => by
    unfold Col.eq Col.and extract
    ext j hj
    simp only [BitVec.getElem_ofBool, BitVec.getElem_and]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Bool.and_eq_true]
    refine ⟨fun e => by rw [e]; exact ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨a,b⟩
    rw [← parts (x i), ← parts (y i), a, b]

private theorem lex {a b p q t : Nat} (hp : p < t) (hq : q < t) :
    a*t+p < b*t+q ↔ a < b ∨ a = b ∧ p < q := by
  rcases Nat.lt_trichotomy a b with e|e|e
  · have f := Nat.mul_le_mul_right t e
    rw [Nat.succ_mul] at f
    omega
  · subst a; omega
  · have f := Nat.mul_le_mul_right t e
    rw [Nat.succ_mul] at f
    omega

private theorem value {h l} (z : BitVec (h+l)) :
    z.toNat = (z.extractLsb' l h).toNat * 2^l + (z.extractLsb' 0 l).toNat := by
  have e := congrArg BitVec.toNat (parts z)
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _),
    Nat.shiftLeft_eq] at e
  exact e.symm

theorem ultSplit :
    Same n (ult (h+l) x y)
      (Col.or 1 (ult h (hi x) (hi y))
        (Col.and 1 (Col.eq h (hi x) (hi y)) (ult l (lo x) (lo y)))) :=
  same fun i _ => by
    unfold Col.eq ult Col.or Col.and extract
    ext j hj
    simp only [BitVec.getElem_ofBool, BitVec.getElem_or, BitVec.getElem_and]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, BitVec.ult_iff_toNat_lt,
      beq_iff_eq, ← BitVec.toNat_inj]
    rw [value (x i), value (y i)]
    exact lex (BitVec.isLt _) (BitVec.isLt _)

end OAI.Tactic.RelationalAlgebra.ColumnRewrite
