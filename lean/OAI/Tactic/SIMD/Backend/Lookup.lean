module
public import OAI.Tactic.SIMD.Backend.Packets

/-! Lookup via a routed bundle and full-vector index check. -/

@[expose] public section
namespace OAI.Tactic.SIMD.Backend

open Vertical

/-- Zero-extension via clipping. -/
def clip (n w x : Nat) := cut (w.mul n) x

theorem lane_clip {n w k x i : Nat} (hi : i < n) :
    lane n k (clip n w x) i = (lane n w x i).setWidth k := by
  change lane n k (cut (w*n) x) i = _
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_setWidth, lane_getLsbD hj, testBit_cut_v hi]
  by_cases h : j < w
  · rw [lane_getLsbD h]; simp [hj,h]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [h]

theorem lane_clip_toNat {n w k x i : Nat} (hi : i < n) (hw : w ≤ k) :
    (lane n k (clip n w x) i).toNat = (lane n w x i).toNat := by
  rw [lane_clip hi, BitVec.toNat_setWidth_of_le hw]

theorem clip_eq_toNat {n w k x y i : Nat} (hi : i < n)
    (h : Nat.beq (clip n w x) (clip n k y) = true) :
    (lane n w x i).toNat = (lane n k y i).toNat := by
  rw [← lane_clip_toNat hi (Nat.le_max_left w k), Nat.eq_of_beq_eq_true h,
    lane_clip_toNat hi (Nat.le_max_right _ _)]

def inRange (n k m idx : Nat) :=
  let l := max k (tagBits m)
  Vertical.ult n l (clip n k idx) (broadcast n l m)

theorem lane_inRange {n k m idx i : Nat} (hi : i < n) :
    (lane n 1 (inRange n k m idx) i)[0] =
    decide ((lane n k idx i).toNat < m) := by
  have hm : m < 2^(max k (tagBits m)) :=
    Nat.lt_of_lt_of_le (tagBits_ok m) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  unfold inRange
  rw [lane_ult hi, lane_broadcast hi, BitVec.ult_eq_decide,
    lane_clip_toNat hi (Nat.le_max_left _ _), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  simp

def checkInRangeKeys (n k m idx key : Nat) :=
  let cond := inRange n k m idx
  Nat.beq (clip n k (mux n k cond idx 0))
    (clip n (tagBits m) (mux n (tagBits m) cond key 0))

def zeroOutside (n k m w idx value : Nat) := mux n w (inRange n k m idx) value 0

/-- Fast path when keys match on all lanes. -/
def lookupExact (w k m : Nat) (f : Col w) (q : Col k)
    (s : Span) (u : Block k q s) (v : Bundle w m f s.len)
    (check : Nat.beq (clip s.len k u.val)
      (clip s.len (tagBits m) (keys w m s.len v.val)) = true) :
    Block w (Col.lookup w k m f q) s :=
  ⟨payload w m s.len v.val, by
    intro i hi
    rw [delivered v hi, ← clip_eq_toNat hi check, u.proof i hi]
    rfl⟩

def lookupGeneral (w k m : Nat) (f : Col w) (q : Col k)
    (s : Span) (u : Block k q s) (v : Bundle w m f s.len)
    (check : checkInRangeKeys s.len k m u.val (keys w m s.len v.val) = true) :
    Block w (Col.lookup w k m f q) s :=
  ⟨zeroOutside s.len k m w u.val (payload w m s.len v.val), by
    intro i hi
    unfold Col.lookup
    rw [← u.proof i hi, zeroOutside, lane_mux hi, lane_inRange hi]
    by_cases h : (lane s.len k u.val i).toNat < m
    · rw [decide_eq_true h, Bool.cond_true]
      unfold checkInRangeKeys at check
      have := clip_eq_toNat hi check
      rw [lane_mux hi, lane_mux hi, lane_inRange hi,
        decide_eq_true h, Bool.cond_true, Bool.cond_true] at this
      rw [delivered v hi, this]
    · rw [decide_eq_false h, Bool.cond_false, lane_zero, Col.get, ite_eq_right h]⟩

/-- Fast path when requests exactly match a contiguous source block. -/
def lookupSpan (w k m : Nat) (f : Col w) (q : Col k)
    (n b : Nat) (a : Nat) (u : Block k q ⟨b,n⟩) (v : Block w f ⟨a,n⟩)
    (bound : Nat.ble (a+n) m = true)
    (check : Nat.beq (clip n k u.val)
      (clip n (tagBits m) (indices (tagBits m) a n)) = true) :
    Block w (Col.lookup w k m f q) ⟨b,n⟩ :=
  ⟨v.val, by
    intro i hi
    change i < n at hi
    have bai : a+i < m := by have := Nat.le_of_ble_eq_true bound; omega
    unfold Col.lookup
    rw [← u.proof i hi, clip_eq_toNat hi check, lane_indices hi,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans bai (tagBits_ok m)),
      Col.get, ite_eq_left bai]
    exact v.proof i hi⟩

end OAI.Tactic.SIMD.Backend
