module

public import OAI.Tactic.SIMD.Vertical.Basic

/-!
# Stable lane compression

Compaction to the front (`pext`), its inverse (`pdep`), and forward fill.
Compaction is also called "parallel extract"; inverse is "parallel deposit".
-/

@[expose] public section

namespace OAI.Tactic.SIMD.Vertical

def rank (s : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => rank s i + (s.testBit i).toNat

@[simp] theorem rank_zero (s : Nat) : rank s 0 = 0 := by simp [rank]
theorem rank_succ (s i : Nat) : rank s (i+1) = rank s i + (s.testBit i).toNat := by
  rw [rank]

theorem rank_mono (s : Nat) {i n : Nat} (h : i ≤ n) : rank s i ≤ rank s n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (by rw [rank_succ]; omega)

theorem rank_le (s i : Nat) : rank s i ≤ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [rank_succ]; cases s.testBit i <;> simp <;> omega

theorem rank_lt {s i n : Nat} (hi : i < n) (hs : s.testBit i) :
    rank s i < rank s n := by
  apply Nat.lt_of_lt_of_le _ (rank_mono _ hi)
  simp [rank_succ, hs]

theorem rank_inj {s i j : Nat} (hi : s.testBit i) (hj : s.testBit j)
    (h : rank s i = rank s j) : i = j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := rank_lt h hi; omega
  · exact h
  · have := rank_lt h hj; omega

theorem rank_surj {s n k : Nat} (hk : k < rank s n) :
    ∃ i, i < n ∧ s.testBit i ∧ rank s i = k := by
  induction n with
  | zero => simp at hk
  | succ n ih =>
    by_cases h : k < rank s n
    · obtain ⟨i, hi, hi'⟩ := ih h
      exact ⟨i, by omega, hi'⟩
    · rw [rank_succ] at hk
      cases hs : s.testBit n <;> simp [hs] at hk
      · contradiction
      exact ⟨n, by omega, hs, by omega⟩

/-! ## Forward fill -/

namespace Compact

/-- Incoming carry bits for adding x and (x XOR pass).
On pass positions the carry propagates; elsewhere x sets the outgoing carry. -/
def cin (pass x : Nat) :=
  Nat.xor pass (x.add (Nat.xor x pass))

private theorem testBit_cin {p x i n : Nat} (hi : i < n) :
    (cin p x).testBit i =
      BitVec.carry i (BitVec.ofNat n x) (BitVec.ofNat n (x ^^^ p)) false := by
  have h := BitVec.getLsbD_add hi (BitVec.ofNat n x) (BitVec.ofNat n (x ^^^ p))
  rw [← BitVec.ofNat_add] at h
  simp only [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, Nat.testBit_xor] at h
  change (p ^^^ (x + (x ^^^ p))).testBit i = _
  rw [Nat.testBit_xor, h]
  cases x.testBit i <;> cases p.testBit i <;> simp

theorem cin_succ (p x i : Nat) :
    (cin p x).testBit (i+1) =
      if p.testBit i then (cin p x).testBit i else x.testBit i := by
  rw [testBit_cin (show i+1 < i+2 by omega), BitVec.carry_succ,
      testBit_cin (show i < i+2 by omega)]
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, decide_eq_true (show i < i+2 by omega),
      Nat.testBit_xor]
  generalize BitVec.carry .. = c
  cases x.testBit i <;> cases p.testBit i <;> cases c <;> rfl

end Compact

/-- Forward broadcast each selected row to subsequent rows
(until the next selected). -/
def fill (n w s x : Nat) : Nat :=
  Nat.shiftRight (Compact.cin (splat n w ((mask n).xor s)) x) 1

private theorem fill_bit {n w s x i k : Nat} (hi : i < n) (hk : k < w) :
    (fill n w s x).testBit (k*n+i) =
      if s.testBit i then x.testBit (k*n+i)
      else (Compact.cin (splat n w ((mask n).xor s)) x).testBit (k*n+i) := by
  change (_ >>> 1).testBit _ = _
  rw [Nat.testBit_shiftRight, Nat.add_comm 1, Compact.cin_succ, testBit_splat hi]
  have h : ((mask n).xor s).testBit i = !s.testBit i := by
    change (mask n ^^^ s).testBit i = _
    rw [Nat.testBit_xor, testBit_mask, decide_eq_true hi]; cases s.testBit i <;> rfl
  rw [h, decide_eq_true hk]
  cases s.testBit i <;> rfl

theorem lane_fill {n w s x i : Nat} (hi : i < n) (hs : s.testBit i) :
    lane n w (fill n w s x) i = lane n w x i := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [lane_getLsbD hk, lane_getLsbD hk, fill_bit hi hk, ite_eq_left hs]

theorem lane_fill_next {n w s x i : Nat} (hi : i + 1 < n)
    (hs : s.testBit (i+1) = false) :
    lane n w (fill n w s x) (i + 1) = lane n w (fill n w s x) i := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [lane_getLsbD hk, lane_getLsbD hk, fill_bit hi hk,
      ite_eq_right (by simp [hs])]
  change _ = (_ >>> 1).testBit _
  rw [Nat.testBit_shiftRight, Nat.add_comm 1, Nat.add_assoc]

/-! ## Control generation for stable compaction -/

namespace Compact

/-- XOR of previous 2^p bits (excluding current) at each bit. -/
def xorScan (p x : Nat) : Nat :=
  p.rec (x.shiftLeft 1) fun k y => y.xor (y.shiftLeft (one k))

private theorem xorScan_delta {n x i : Nat} {f : Nat → Bool}
    (hf : ∀ j < n, x.testBit j = (f (j+1) ^^ f j))
    (hi : i ≤ n) (p : Nat) :
    (xorScan p x).testBit i = (f i ^^ f (i - 2^p)) := by
  induction p generalizing i with
  | zero =>
    change (x <<< 1).testBit i = _
    cases i with
    | zero => simp
    | succ i => simp [hf i hi]
  | succ p ih =>
    change (xorScan p x ^^^ ((xorScan p x) <<< one p)).testBit i = _
    rw [one_eq, Nat.testBit_xor, Nat.testBit_shiftLeft,
        ih hi, ih (Nat.le_trans (Nat.sub_le ..) hi), Nat.pow_succ]
    by_cases h : 2^p ≤ i
    · rw [decide_eq_true h, show i-2^p-2^p = i-2^p*2 by omega, Bool.true_and]
      cases f i <;> cases f (i - 2^p) <;> cases f (i-2^p*2) <;> rfl
    · rw [decide_eq_false h, show i - 2^p*2 = i - 2^p by omega]; simp

private theorem xorScan_prefix {n x i : Nat} {f : Nat → Bool}
    (h0 : f 0 = false)
    (hf : ∀ j < n, x.testBit j = (f (j+1) ^^ f j))
    (hi : i ≤ n) :
    (xorScan (depth n) x).testBit i = f i := by
  rw [xorScan_delta hf hi, Nat.sub_eq_zero_of_le (Nat.le_trans hi (le_pow_depth n)), h0]
  simp

def readClock (n t : Nat) : Nat × Nat :=
  (t, cond (t.beq 0) 0 (xorScan (depth n) t))

/-- (positions where the k-th bit of hole count toggles,
current k-th bit at each position). -/
def clock (n s k : Nat) : Nat × Nat :=
  k.rec (readClock n ((mask n).xor (cut n s))) fun _ r =>
    readClock n (r.1.land r.2)

def holePlane (n s k : Nat) : Nat := (clock n s k).2

def holes (s i : Nat) := i - rank s i

private theorem xorScan_zero (p : Nat) : xorScan p 0 = 0 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change xorScan p 0 ^^^ ((xorScan p 0) <<< one p) = _
    simp [ih]

private theorem clock_reads (n s k : Nat) :
    holePlane n s k = xorScan (depth n) (clock n s k).1 := by
  have aux t : (readClock n t).2 = xorScan (depth n) (readClock n t).1 := by
    by_cases h : t = 0
    · subst t; simp [readClock, xorScan_zero]
    have h' : t.beq 0 = false := by simpa [← Bool.not_eq_true] using h
    simp [readClock, h']
  cases k <;> exact aux _

private def TickOK (n s k : Nat) : Prop :=
  ∀ i < n,
  holes s (i+1) / 2^k = holes s i / 2^k + ((clock n s k).1.testBit i).toNat

private theorem TickOK.plane {n s k : Nat} (h : TickOK n s k)
    {i : Nat} (hi : i ≤ n) :
    (holePlane n s k).testBit i = (holes s i).testBit k := by
  rw [clock_reads]
  apply xorScan_prefix (f := fun j => (holes s j).testBit k) (by simp [holes]) _ hi
  intro j hj
  rw [Nat.testBit_eq_decide_div_mod_eq (x := holes s (j+1)),
      Nat.testBit_eq_decide_div_mod_eq (x := holes s j), h j hj]
  cases (clock n s k).1.testBit j <;> simp <;> omega

theorem holes_succ (s i : Nat) :
    holes s (i+1) = holes s i + (!(s.testBit i)).toNat := by
  have := rank_le s i
  unfold holes
  rw [rank_succ]
  cases s.testBit i <;> simp <;> omega

private theorem tickOK (n s k : Nat) : TickOK n s k := by
  induction k with
  | zero =>
    intro i hi
    rw [Nat.pow_zero, Nat.div_one, Nat.div_one, holes_succ]
    change _ = _ + ((mask n ^^^ (cut n s)).testBit i).toNat
    rw [Nat.testBit_xor, testBit_mask, testBit_cut, decide_eq_true hi]
    cases s.testBit i <;> rfl
  | succ k ih =>
    intro i hi
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih i hi]
    change _ = _ + (((clock n s k).1 &&& holePlane n s k).testBit i).toNat
    rw [Nat.testBit_and, ih.plane (Nat.le_of_lt hi),
        Nat.testBit_eq_decide_div_mod_eq (x := holes s i)]
    cases (clock n s k).1.testBit i <;>
      by_cases hh : holes s i / 2^k % 2 = 1 <;> simp [hh] <;> omega

theorem testBit_holePlane {n s k i : Nat} (hi : i ≤ n) :
    (holePlane n s k).testBit i = (holes s i).testBit k :=
  (tickOK n s k).plane hi

def holeCount (n s p : Nat) : Nat :=
  p.rec 0 fun k r =>
    let b := ((holePlane n s k).shiftRight n).land 1
    r.add (b.shiftLeft k)

private theorem holeCount_eq (n s p : Nat) :
    holeCount n s p = holes s n % 2^p := by
  induction p with
  | zero => rw [Nat.pow_zero, Nat.mod_one]; rfl
  | succ p ih =>
    change holeCount n s p + (((holePlane n s p >>> n) &&& 1) <<< p) = _
    rw [ih, Nat.pow_succ, Nat.mod_mul, Nat.shiftLeft_eq, Nat.mul_comm _ (2^p)]
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit,
        testBit_holePlane (Nat.le_refl _), Nat.toNat_testBit]

end Compact

/-- Count of selected among `n` rows. -/
def count (n s : Nat) : Nat :=
  n.sub (Compact.holeCount n s (depth (n.add 1)))

theorem count_eq (n s : Nat) : count n s = rank s n := by
  change n - Compact.holeCount n s (depth (n+1)) = _
  rw [Compact.holeCount_eq, Nat.mod_eq_of_lt]
  · have := rank_le s n; unfold Compact.holes; omega
  · have := le_pow_depth (n+1); unfold Compact.holes; omega

/-! ## Routing

Consider a selected row i. The number of holes before it is H(i).
In order to extract, the row moves towards lower indices by H(i),
processed one bit at a time from low to high. At the stage for
distance d (a power of 2), the row starts at j = i - (H(i) mod d).

Crucial property: H(j), ..., H(j+d) all have the same quotient by d
as H(i), since H can increase by at most one per step, and doesn't
increase at i. Thus the control bit for the move (the d bit of H(i))
can equally be read from H(j) or H(j+d). In particular it can be read
starting from either end of the move, allowing the same scheme for both
extraction and deposit. In the extraction direction, read d places
past the end of the move: this is j if moved and j+d otherwise. If
out of bounds then no move. -/

namespace Compact

private def pos (s i k : Nat) := i - holes s i % 2^k

private theorem pos_le (s i k : Nat) : pos s i k ≤ i := Nat.sub_le ..

private theorem pos_zero (s i : Nat) : pos s i 0 = i := by
  rw [pos, Nat.pow_zero, Nat.mod_one, Nat.sub_zero]

private theorem pos_final {n s i : Nat} (hi : i < n) :
    pos s i (depth n) = rank s i := by
  rw [pos, Nat.mod_eq_of_lt]
  · have := rank_le s i; unfold holes; omega
  · have := le_pow_depth n; unfold holes; omega

private theorem pos_step (s i k : Nat) :
    pos s i k = pos s i (k+1) + if (holes s i).testBit k then 2^k else 0 := by
  have h := Nat.le_trans (Nat.mod_le (holes s i) (2^(k+1))) (Nat.sub_le ..)
  unfold pos
  rw [Nat.pow_succ, Nat.mod_mul, ← Nat.toNat_testBit] at h ⊢
  cases hb : (holes s i).testBit k <;> rw [hb] at h <;> simp at h ⊢ <;> omega

private theorem holes_mono (s : Nat) {i j : Nat} (h : i ≤ j) :
    holes s i ≤ holes s j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [holes_succ]; exact Nat.le_trans ih (Nat.le_add_right ..)

private theorem window {s i k j : Nat} (hs : s.testBit i)
    (lo : pos s i k ≤ j) (up : j ≤ pos s i k + 2^k) :
    (holes s j).testBit k = (holes s i).testBit k := by
  suffices h : holes s j / 2^k = holes s i / 2^k by
    rw [Nat.testBit_eq_decide_div_mod_eq, h, Nat.testBit_eq_decide_div_mod_eq]
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_trans _ (holes_mono s lo)
    have := rank_mono s (pos_le s i k)
    rw [Nat.mul_comm]
    have := Nat.mod_add_div (holes s i) (2^k)
    unfold pos holes at *
    omega
  · apply Nat.lt_of_le_of_lt (holes_mono s up)
    have hi : i < pos s i k + 2^k := by
      have := Nat.mod_lt (holes s i) (Nat.two_pow_pos k)
      unfold pos
      omega
    have := rank_lt hi hs
    have := rank_le s i
    have := Nat.mod_add_div (holes s i) (2^k)
    have := Nat.two_pow_pos k
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    unfold pos holes at *
    omega

def depositStage (n w s k x : Nat) : Nat :=
  let ctrl := holePlane n s k
  mux n w ctrl (x.shiftLeft (one k)) x

def extractStage (n w s k x : Nat) : Nat :=
  let ctrl := (cut n (holePlane n s k)).shiftRight (one k)
  mux n w ctrl (x.shiftRight (one k)) x

private theorem lane_mux' {n w c x y i : Nat} (hi : i < n) :
    lane n w (mux n w c x y) i = if c.testBit i then lane n w x i else lane n w y i := by
  rw [lane_mux hi, lane_one_bit]
  cases c.testBit i <;> simp

private theorem lane_shr (n w x i d : Nat) :
    lane n w (x >>> d) i = lane n w x (i+d) := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [lane_getLsbD hk, lane_getLsbD hk, Nat.testBit_shiftRight, Nat.add_comm d,
      Nat.add_assoc]

private theorem lane_shl (n w x i d : Nat) :
    lane n w (x <<< d) (i+d) = lane n w x i := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [lane_getLsbD hk, lane_getLsbD hk, Nat.testBit_shiftLeft, ← Nat.add_assoc]
  simp

private theorem depositStage_ok {n w s k x i : Nat} (hi : i < n) (hs : s.testBit i) :
    lane n w (depositStage n w s k x) (pos s i k) =
      lane n w x (pos s i (k+1)) := by
  have hj := Nat.lt_of_le_of_lt (pos_le s i k) hi
  rw [depositStage, one_eq, lane_mux' hj, testBit_holePlane (Nat.le_of_lt hj),
      window hs (Nat.le_refl _) (Nat.le_add_right ..), pos_step s i k]
  split
  · exact lane_shl ..
  · rfl

private theorem extractCtrl_ok {n s k i : Nat} (hi : i < n) (hs : s.testBit i) :
    ((cut n (holePlane n s k)) >>> one k).testBit (pos s i (k+1)) =
      (holes s i).testBit k := by
  rw [one_eq, Nat.testBit_shiftRight, testBit_cut]
  have h := pos_step s i k
  by_cases hb : 2^k + pos s i (k+1) < n
  · rw [testBit_holePlane (Nat.le_of_lt hb), decide_eq_true hb, Bool.and_true]
    have := Nat.two_pow_pos k
    apply window hs <;> split at h <;> omega
  · rw [decide_eq_false hb, Bool.and_false]
    have := pos_le s i k
    cases he : (holes s i).testBit k
    · rfl
    · rw [ite_eq_left he] at h; omega

private theorem extractStage_ok {n w s k x i : Nat} (hi : i < n) (hs : s.testBit i) :
    lane n w (extractStage n w s k x) (pos s i (k+1)) =
      lane n w x (pos s i k) := by
  change lane _ _ (mux _ _ (_ >>> _) (_ >>> _) _) _ = _
  rw [lane_mux' (Nat.lt_of_le_of_lt (pos_le ..) hi), extractCtrl_ok hi hs,
      lane_shr, one_eq, pos_step s i k]
  split <;> rfl

def deposit (n w s p : Nat) : Nat → Nat :=
  p.rec (fun x => x) fun k ih x => ih (depositStage n w s k x)

def gather (n w s x p : Nat) : Nat :=
  p.rec x fun k ih => extractStage n w s k ih

private theorem deposit_ok {n w s i : Nat} (hi : i < n) (hs : s.testBit i) (p x : Nat) :
    lane n w (deposit n w s p x) i = lane n w x (pos s i p) := by
  induction p generalizing x with
  | zero => rw [pos_zero]; rfl
  | succ p ih => exact (ih _).trans (depositStage_ok hi hs)

private theorem gather_ok {n w s i : Nat} (hi : i < n) (hs : s.testBit i) (p x : Nat) :
    lane n w (gather n w s x p) (pos s i p) = lane n w x i := by
  induction p with
  | zero => rw [pos_zero]; rfl
  | succ p ih => exact (extractStage_ok hi hs).trans ih

end Compact

/-- Extract: cells with `s` bit set, among `n` rows of packet `x`, in order
up to `m` outputs (don't-care if fewer selected). -/
def pext (n m w s x : Nat) : Nat :=
  resize n m w (Compact.gather n w s x (depth n))

/-- Deposit: place the `m` rows at cells with `s` bit set, in order
up to `n` outputs (don't-care unselected or ran out of input rows). -/
def pdep (n m w s x : Nat) : Nat :=
  Compact.deposit n w s (depth n) (resize m n w x)

theorem lane_pext {n m w s x i : Nat} (hi : i < n)
    (hs : s.testBit i) (hm : rank s i < m) :
    lane m w (pext n m w s x) (rank s i) = lane n w x i := by
  rw [pext, lane_resize hm, ite_eq_left (Nat.lt_of_le_of_lt (rank_le ..) hi),
    ← Compact.pos_final hi, Compact.gather_ok hi hs]

theorem lane_pdep {n m w s x i : Nat} (hi : i < n)
    (hs : s.testBit i) (hm : rank s i < m) :
    lane n w (pdep n m w s x) i = lane m w x (rank s i) := by
  rw [pdep, Compact.deposit_ok hi hs, Compact.pos_final hi,
      lane_resize (Nat.lt_of_le_of_lt (rank_le ..) hi), ite_eq_left hm]

end OAI.Tactic.SIMD.Vertical
