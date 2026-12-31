module

public import OAI.Tactic.SIMD.Reify.OptimizeEquiv

/-!
Rules for append and extract, targeting in-range single extracts.
-/

public section

namespace OAI.Tactic.SIMD.Reify.Optimize

variable {Var Lut : Nat → Type}
local notation "T" => Tm Var Lut

theorem appLeft (w) (x : T w) (y : T 0) : Same x (.app x y) :=
  same fun _ _ => by simp [Tm.eval]

theorem appRight (w) (x : T 0) (y : T w) : Same y (.app x y) :=
  ⟨fun _ _ => by rw [Tm.eval, BitVec.append_of_zero_width _ _ rfl, BitVec.toNat_cast]⟩

theorem groupLeft (i j k) (x : T i) (y : T j) (z : T k) :
    Same (.app (.app x y) z) (.app x (.app y z)) :=
  ⟨fun _ _ => by simp only [Tm.eval, BitVec.append_assoc, BitVec.toNat_cast]⟩

theorem groupRight (i j k) (x : T i) (y : T j) (z : T k) :
    Same (.app x (.app y z)) (.app (.app x y) z) :=
  ⟨fun _ _ => by simp only [Tm.eval, BitVec.append_assoc, BitVec.toNat_cast]⟩

theorem fuse (w s h l) (x : T w) :
    Same (.extract s (h+l) x) (.app (.extract (s+l) h x) (.extract s l x)) :=
  same fun _ _ => by simp only [Tm.eval, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl]

theorem split (w s h l) (x : T w) :
    Same (.app (.extract (s+l) h x) (.extract s l x)) (.extract s (h+l) x) :=
  same fun _ _ => by simp only [Tm.eval, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl]

theorem extractId (w) (x : T w) : Same x (.extract 0 w x) :=
  same fun _ _ => by simp [Tm.eval]

theorem extractHigh (w s n) (x : T w) (h : w.ble s = true) :
    Same (.lit n 0) (.extract s n x) :=
  same fun _ _ => by
    simp at h
    simp only [Tm.eval]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_of_ge _ _ (by omega : w ≤ s+i)]
    simp

theorem extractLeft (w k s n) (x : T w) (y : T k) (h : k.ble s = true) :
    Same (.extract (s-k) n x) (.extract s n (.app x y)) :=
  same fun _ _ => by
    simp only [Tm.eval]
    exact (BitVec.extractLsb'_append_eq_of_le (by simpa using h)).symm

theorem extractRight (w k s n) (x : T w) (y : T k) (h : Nat.ble (s+n) k = true) :
    Same (.extract s n y) (.extract s n (.app x y)) :=
  same fun _ _ => by
    simp only [Tm.eval]
    exact (BitVec.extractLsb'_append_eq_of_add_le (by simpa using h)).symm

theorem extractExtract (w t k s n) (x : T w) (h : Nat.ble (s+n) k = true) :
    Same (.extract (t+s) n x) (.extract s n (.extract t k x)) :=
  same fun _ _ => by
    simp at h
    simp only [Tm.eval]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp [hi, show s+i < k by omega, Nat.add_assoc]

theorem extractMux (w s n) (c : T 1) (x y : T w) :
    Same (.mux c (.extract s n x) (.extract s n y)) (.extract s n (.mux c x y)) :=
  same fun v l => by
    simp only [Tm.eval]
    cases (c.eval v l)[0] <;> rfl

end OAI.Tactic.SIMD.Reify.Optimize
