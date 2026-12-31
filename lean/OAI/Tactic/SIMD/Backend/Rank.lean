module
public import OAI.Tactic.SIMD.Backend.Lookup
public import OAI.Tactic.SIMD.Col.Rank

/-!
# Sorted rank via routed pairs

For a table of length `m`, use a table of `m+1` boundary pairs
`(previous, next)`, padding with sentinels at the ends.
Checking all pairs nondecreasing certifies sortedness. Checking that
a query falls in a packet's interval certifies that packet's key (the
boundary index) gives the rank; here the low bound at key zero is ignored.

The empty packet (zero packet, decoded index all-ones) cannot pass:
both values zero, and the key nonzero.
-/

@[expose] public section
namespace OAI.Tactic.SIMD.Backend

open Vertical

def lower (w : Nat) (f : Col w) :=
  Col.cat 1 (Col.lit w 0) f

def upper (w m : Nat) (f : Col w) :=
  Col.cat m f (Col.not w (Col.lit w 0))

def pairs (w m : Nat) (f : Col w) :=
  Col.app w w (upper w m f) (lower w f)

def ordered (w m : Nat) (f : Col w) :=
  Col.not 1 (Col.ult w (upper w m f) (lower w f))

def sortedOfOrdered (w m : Nat) (f : Col w)
    (u : Ticket (Col.All (m+1) (ordered w m f))) :
    Ticket (Col.Sorted m f) :=
  ⟨0, by
    intro i hi
    have h := u.proof (i+1) (by omega)
    unfold ordered Col.not Col.ult lower upper Col.cat at h
    rw [ite_eq_left hi, ite_eq_right (by omega), Nat.add_sub_cancel,
      BitVec.ult_eq_decide] at h
    apply BitVec.le_def.mpr
    by_cases l : (f (i+1)).toNat < (f i).toNat
    · rw [decide_eq_true l] at h
      contradiction
    · omega⟩

/-- If the key and payload pass the interval checks, the key gives rank.
Covers the empty packet via the totalization of `Col.get`. -/
theorem bracket {w m k : Nat} {f : Col w} (hs : Col.Sorted m f)
    (r : Nat) (x : BitVec w) (p : BitVec (w+w))
    (hp : p = Col.get (m+1) (pairs w m f) r)
    (hl : 0 < r → p.extractLsb' 0 w < x)
    (hu : x ≤ p.extractLsb' w w) :
    Col.rank k m f x = BitVec.ofNat k r := by
  subst p
  by_cases hr : r < m+1
  · apply Col.rank_eq hs r (by omega)
    · intro h
      have := hl h
      rw [Col.get, ite_eq_left hr, pairs, Col.app, BitVec.extractLsb'_append_eq_right,
        lower, Col.cat, ite_eq_right (by omega)] at this
      exact this
    · intro h
      rw [Col.get, ite_eq_left hr, pairs, Col.app, BitVec.extractLsb'_append_eq_left,
        upper, Col.cat, ite_eq_left h] at hu
      exact hu
  · have := hl (by omega)
    have hz : Col.get (m+1) (pairs w m f) r = 0#(w+w) := by
      rw [Col.get, ite_eq_right hr]
      rfl
    rw [hz, BitVec.extractLsb'_zero] at this hu
    exact (Nat.not_lt_of_ge (BitVec.le_def.mp hu) (BitVec.lt_def.mp this)).elim

def bracketsOk (n w d key p x : Nat) :=
  let lo := Vertical.extract n (w+w) 0 w p
  let hi := Vertical.extract n (w+w) w w p
  let pass := Nat.lor (Vertical.eq n d key 0) (ult n w lo x)
  Bool.and (Nat.beq (cut n pass) (mask n)) (Nat.beq (cut n (ult n w hi x)) 0)

private theorem passLane {n pass i : Nat} (hi : i < n)
    (h : Nat.beq (cut n pass) (mask n) = true) :
    lane n 1 pass i = BitVec.ofBool true := by
  rw [← lane_cut hi, Nat.one_mul, Nat.eq_of_beq_eq_true h, lane_one_bit,
    testBit_mask, decide_eq_true hi]

theorem bracketsOk_spec {n w d key p x i : Nat} (hi : i < n)
    (h : bracketsOk n w d key p x = true) :
    (0 < (lane n d key i).toNat →
      (lane n (w+w) p i).extractLsb' 0 w < lane n w x i) ∧
    lane n w x i ≤ (lane n (w+w) p i).extractLsb' w w := by
  simp only [bracketsOk, Bool.and_eq_true] at h
  constructor
  · intro hn
    have t := passLane hi h.1
    have hn' : lane n d key i ≠ 0 := by
      intro z
      rw [z] at hn
      simp at hn
    rw [lane_or hi, lane_eq hi, lane_zero, beq_eq_false_iff_ne.mpr hn',
      lane_ult hi, lane_extract hi, BitVec.ult_eq_decide] at t
    rw [BitVec.lt_def]
    apply Decidable.byContradiction
    intro h'
    rw [decide_eq_false h'] at t
    contradiction
  · have hz := congrArg (fun y => lane n 1 y i) (Nat.eq_of_beq_eq_true h.2)
    have hcut (v) : lane n 1 (cut n v) i = lane n 1 v i := by
      simpa only [Nat.one_mul] using (lane_cut (w := 1) (x := v) hi)
    rw [hcut, lane_ult hi, lane_extract hi, BitVec.ult_eq_decide, lane_zero] at hz
    rw [BitVec.le_def]
    apply Nat.le_of_not_gt
    intro h'
    rw [decide_eq_true h'] at hz
    contradiction

def rankCheck (n w m x packet : Nat) :=
  bracketsOk n w (tagBits (m+1)) (keys (w+w) (m+1) n packet)
    (payload (w+w) (m+1) n packet) x

def rankValue (n w k m packet : Nat) :=
  cut (k*n) (clip n (tagBits (m+1)) (keys (w+w) (m+1) n packet))

def rankBlock (w k m : Nat) (f q : Col w)
    (s : Span) (hs : Ticket (Col.Sorted m f)) (u : Block w q s)
    (v : Bundle (w+w) (m+1) (pairs w m f) s.len)
    (check : rankCheck s.len w m u.val v.val = true) :
    Block k (Col.rankCol w k m f q) s :=
  ⟨rankValue s.len w k m v.val, by
    intro i hi
    rw [rankValue, lane_cut hi, lane_clip hi, ← BitVec.ofNat_toNat,
      Col.rankCol, ← u.proof i hi]
    have h := bracketsOk_spec hi check
    exact (bracket hs.proof _ _ _ (delivered v hi) h.1 h.2).symm⟩

/-!
A packet delivery used to check ranks also immediately gives the lookup
at those ranks. (Quick check again that keys agree. Keys can have
different widths from rank values; use this when rank width is enough.)
-/

private theorem upperAt {w} (m : Nat) (f : Col w) (r : Nat) :
    cond (r == m) 0 ((Col.get (m+1) (pairs w m f) r).extractLsb' w w)
      = Col.get m f r := by
  rcases Nat.lt_trichotomy r m with h|h|h
  · rw [beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h), Bool.cond_false,
      Col.get, ite_eq_left (by omega), Col.get, ite_eq_left h, pairs, Col.app,
      BitVec.extractLsb'_append_eq_left, upper, Col.cat, ite_eq_left h]
  · subst r; simp [Col.get]
  · rw [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt h), Bool.cond_false,
      Col.get, ite_eq_right (by omega), Col.get, ite_eq_right (by omega)]
    exact BitVec.extractLsb'_zero

def hitValue (n w m packet : Nat) :=
  let d := tagBits (m+1)
  let key := keys (w+w) (m+1) n packet
  let last := Vertical.eq n d key (broadcast n d m)
  let pair := payload (w+w) (m+1) n packet
  mux n w last 0 (Vertical.extract n (w+w) w w pair)

private theorem lastBit {n i : Nat} (hi : i < n) (m x : Nat) :
    let d := tagBits (m+1)
    (lane n 1 (Vertical.eq n d x (broadcast n d m)) i)[0] = ((lane n d x i).toNat == m) := by
  dsimp only
  rw [lane_eq hi, lane_broadcast hi]
  have h := tagBits_ok (m+1)
  rw [Bool.eq_iff_iff]
  simp only [BitVec.getElem_ofBool, beq_iff_eq,
    ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]

def hitBlock (w k m : Nat) (f : Col w) (q : Col k)
    (s : Span) (u : Block k q s) (v : Bundle (w+w) (m+1) (pairs w m f) s.len)
    (check : Nat.beq (clip s.len k u.val)
      (clip s.len (tagBits (m+1)) (keys (w+w) (m+1) s.len v.val)) = true) :
    Block w (Col.lookup w k m f q) s :=
  ⟨hitValue s.len w m v.val, by
    intro i hi
    dsimp only [hitValue, Col.lookup]
    rw [lane_mux hi, lastBit hi, lane_zero, lane_extract hi, delivered v hi, upperAt,
      ← clip_eq_toNat hi check, u.proof i hi]⟩

end OAI.Tactic.SIMD.Backend
