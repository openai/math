module
public import OAI.Tactic.RelationalAlgebra.ColumnRewrite.Slices

/-!
Simplifications involving column operations, indices, lookups and ranks.
-/

public section
namespace OAI.Tactic.RelationalAlgebra.ColumnRewrite
open OAI.Tactic.SIMD

open Col
variable (n : Nat)

theorem indexOne (w) : Same 1 (Col.index w) (lit w 0) :=
  same fun i hi => by rw [show i=0 by omega]; rfl

theorem indexLow (w k) (h : k.ble w = true) :
    Same n (extract w 0 k (Col.index w)) (Col.index k) :=
  ⟨fun _ _ => by
    have d := Nat.pow_dvd_pow 2 (by simpa using h : k ≤ w)
    simp [extract, Col.index, Nat.mod_mod_of_dvd _ d]⟩

theorem ultIndex (w m : Nat) (hm : m.blt (radix w) = true) (h : n.ble m = true) :
    Same n (ult w (Col.index w) (lit w m)) (lit 1 1) :=
  same fun i hi => by
    have : i % 2^w < m :=
      Nat.lt_of_le_of_lt (Nat.mod_le ..) (Nat.lt_of_lt_of_le hi (by simpa using h))
    have g : (Col.index w i).ult (lit w m i) = true := by
      rw [BitVec.ult_iff_toNat_lt, litNat hm]; simpa [Col.index]
    rw [ult, g]
    rfl

private theorem indexNat {n k i} (h : n.ble (radix k) = true) (hi : i<n) :
    (Col.index k i).toNat = i := by
  rw [Col.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le hi (by simpa [radix_eq] using h)

theorem widenIndex (h l) (hn : n.ble (radix l) = true) :
    Same n (app h l (lit h 0) (Col.index l)) (Col.index (h+l)) :=
  ⟨fun _ hi => by
    have hn' : n ≤ 2^l := by simpa [radix_eq] using hn
    have hn'' : n ≤ 2^(h+l) :=
      Nat.le_trans hn' (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
    rw [app, BitVec.toNat_append, indexNat hn hi,
      indexNat (by simpa [radix_eq] using hn'') hi]
    simp [lit]⟩

/-- The permuted sparse-filter certificates have queries `i + offset` into
an in-bounds interval of a table. Use slicing instead of gathering. -/
theorem lookupOffset (w k m s : Nat) (x : Col w)
    (h : Nat.ble (s+n) m = true) (hn : Nat.ble (s+n) (radix k) = true) :
    Same n (lookup w k m x (add k (Col.index k) (lit k s))) (drop s x) :=
  same fun i hi => by
    simp at h
    have hn' : s+n ≤ 2^k := by simpa [radix_eq] using hn
    rw [lookup, add, Col.get, BitVec.toNat_add, Col.index, lit,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.add_mod,
      Nat.mod_eq_of_lt (by omega : i+s < 2^k), ite_eq_left (by omega : i+s < m),
      drop, Nat.add_comm]

theorem lookupIndex (w k m) (x : Col w)
    (h : n.ble (radix k) = true) (hm : n.ble m = true) :
    Same n (lookup w k m x (Col.index k)) (drop 0 x) :=
  same fun i hi => by
    have hi' := Nat.lt_of_lt_of_le hi (by simpa using hm : n ≤ m)
    rw [lookup, indexNat h hi, Col.get, ite_eq_left hi']
    simp [drop]

theorem lookupIndexPad (w k m) (x : Col w) (h : n.ble (radix k) = true) :
    Same n (lookup w k m x (Col.index k)) (cat m x (lit w 0)) :=
  same fun i hi => by
    rw [lookup, indexNat h hi, Col.get, cat]
    split <;> rfl

theorem lookupSingle (w k m s : Nat) (x : Col w)
    (h : s.blt (radix k) = true) (hm : s.blt m = true) :
    Same 1 (lookup w k m x (lit k s)) (drop s x) :=
  same fun i hi => by
    rw [lookup, litNat h, Col.get, ite_eq_left (by simpa using hm : s < m)]
    rw [drop, show i=0 by omega, Nat.add_zero]

theorem lookupHigh (w k m s : Nat) (x : Col w)
    (h : s.blt (radix k) = true) (hm : m.ble s = true) :
    Same n (lookup w k m x (lit k s)) (lit w 0) :=
  same fun _ _ => by
    have : ¬ s < m := by simp at hm; omega
    rw [lookup, litNat h, Col.get, ite_eq_right this]
    rfl

theorem dropId (w) (x : Col w) : Same n (drop 0 x) x :=
  same fun _ _ => by simp [drop]

/-- `i-d` lookup (e.g. adjacent rows for join certificates). -/
theorem lookupEarlier (w k d) (x : Col w)
    (h : Nat.ble (n+d) (radix k) = true) :
    Same n (lookup w k n x (sub k (Col.index k) (lit k d)))
      (cat d (lit w 0) (drop 0 x)) :=
  same fun i hi => by
    have g : n+d ≤ 2^k := by simpa [radix_eq] using h
    have g' : n.ble (radix k) = true := by simp [radix_eq]; omega
    have hk : Nat.blt d (radix k) = true := by simp [radix_eq]; omega
    rw [lookup, sub, Col.get, BitVec.toNat_sub, indexNat g' hi, litNat hk, cat]
    by_cases hi' : i < d
    · rw [Nat.mod_eq_of_lt (by omega : 2^k-d+i < 2^k)]
      simp [hi', show ¬2^k-d+i < n by omega, lit]
    · have r : (2^k - d + i) % 2^k = i-d := by
        rw [show 2^k-d+i = 2^k+(i-d) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp [r, show i-d<n by omega, hi', drop]

private theorem withGuard (w k m) (x : Col w) (y : Col k) (z : Col w)
    (h : m.blt (radix k) = true)
    (g : ∀ i, x (y i).toNat = z i) :
    Same n (lookup w k m x y) (mux w (ult k y (lit k m)) z (lit w 0)) :=
  same fun i _ => by
    rw [lookup, Col.get, g, mux, ult, BitVec.getElem_ofBool]
    have a : (y i).ult (lit k m i) = decide ((y i).toNat < m) := by
      simp [BitVec.ult, litNat h]
    rw [a]
    split <;> simp [*, lit]

private theorem noGuard (w k m) (x : Col w) (y : Col k) (z : Col w)
    (h : (radix k).ble m = true) (g : ∀ i, x (y i).toNat = z i) :
    Same n (lookup w k m x y) z :=
  same fun i _ => by
    have hi := Nat.lt_of_lt_of_le (y i).isLt (by simpa [radix_eq] using h : 2^k ≤ m)
    rw [lookup, Col.get, ite_eq_left hi, g]

theorem fromLit (w k m c) (y : Col k) (h : m.blt (radix k) = true) :
    Same n (lookup w k m (lit w c) y)
      (mux w (ult k y (lit k m)) (lit w c) (lit w 0)) :=
  withGuard _ _ _ _ _ _ _ h (fun _ => rfl)

theorem fromLitFull (w k m c) (y : Col k) (h : (radix k).ble m = true) :
    Same n (lookup w k m (lit w c) y) (lit w c) :=
  noGuard _ _ _ _ _ _ _ h (fun _ => rfl)

theorem fromZero (w k m) (y : Col k) :
    Same n (lookup w k m (lit w 0) y) (lit w 0) :=
  same fun _ _ => by rw [lookup, Col.get]; split <;> rfl

private theorem fromIndexAux (w k) (y : Col k) (i) :
    Col.index w (y i).toNat = extract k 0 w y i := by
  rw [← BitVec.toNat_inj]
  simp [Col.index, extract]

theorem fromIndex (w k m) (y : Col k) (h : m.blt (radix k) = true) :
    Same n (lookup w k m (Col.index w) y)
      (mux w (ult k y (lit k m)) (extract k 0 w y) (lit w 0)) :=
  withGuard _ _ _ _ _ _ _ h (fromIndexAux w k y)

theorem fromIndexFull (w k m) (y : Col k) (h : (radix k).ble m = true) :
    Same n (lookup w k m (Col.index w) y) (extract k 0 w y) :=
  noGuard _ _ _ _ _ _ _ h (fromIndexAux w k y)

theorem lookupShorter (w l k m) (x : Col w) (y : Col k) :
    Same n (lookup w (l+k) m x (app l k (lit l 0) y)) (lookup w k m x y) :=
  same fun _ _ => by simp [lookup, app, lit, BitVec.toNat_append]

theorem lookupApp (h l k m) (a : Col h) (b : Col l) (y : Col k) :
    Same n (lookup (h+l) k m (app h l a b) y)
      (app h l (lookup h k m a y) (lookup l k m b y)) :=
  same fun _ _ => by
    simp only [lookup, Col.get, app]
    split
    · rfl
    · simp

theorem extractLookup (w k m s l) (x : Col w) (y : Col k) :
    Same n (extract w s l (lookup w k m x y)) (lookup l k m (extract w s l x) y) :=
  same fun _ _ => by
    simp only [extract, lookup, Col.get]
    split <;> simp

theorem lookupExtract (w k m s l) (x : Col w) (y : Col k) :
    Same n (lookup l k m (extract w s l x) y) (extract w s l (lookup w k m x y)) :=
  symm _ _ _ _ (extractLookup ..)

theorem extractCat (w m s l) (x y : Col w) :
    Same n (extract w s l (cat m x y)) (cat m (extract w s l x) (extract w s l y)) :=
  same fun _ _ => by simp only [extract, cat]; split <;> rfl

theorem extractDrop (w r s l) (x : Col w) :
    Same n (extract w s l (drop r x)) (drop r (extract w s l x)) :=
  same fun _ _ => rfl

theorem rankZero (w k m) (x : Col w) :
    Same n (rankCol w k m x (lit w 0)) (lit k 0) := by
  have h : Col.countLT x 0 m = 0 := by
    induction m with
    | zero => simp [Col.countLT]
    | succ _ ih =>
      rw [Col.countLT, ih, ite_eq_right]
      simp [BitVec.lt_def]
  apply same; intro i _
  rw [rankCol, rankCount]
  change BitVec.ofNat k (Col.countLT x 0 m) = _
  rw [h]
  rfl

theorem rankLit (w k m c) (y : Col w) :
    Same n (rankCol w k m (lit w c) y)
      (mux k (ult w (lit w c) y) (lit k (cut k m)) (lit k 0)) :=
  same fun i _ => by
    have h : Col.countLT (lit w c) (y i) m =
        if BitVec.ofNat w c < y i then m else 0 := by
      induction m with
      | zero => simp [Col.countLT]
      | succ _ ih =>
        rw [Col.countLT, ih, lit]
        split <;> rfl
    rw [rankCol, rankCount, h, mux, ult, lit, BitVec.getElem_ofBool, BitVec.ult_eq_decide]
    split
    · rw [decide_eq_true ‹_›, Bool.cond_true, lit, ← BitVec.toNat_inj]
      simp [cut, radix_eq]
    · rw [decide_eq_false ‹_›, Bool.cond_false, lit]

end OAI.Tactic.RelationalAlgebra.ColumnRewrite
