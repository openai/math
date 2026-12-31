module
public import OAI.Tactic.SIMD.Vertical.Doubling
public import OAI.Tactic.SIMD.Vertical.Splat

/-!
# Row slicing and concatenation

For bit-vertical layout, splitting a packed value into row ranges requires
changing the stride between bit planes. One option here is a logarithmic number
of whole-vector shifts/masks.

To widen row count `n → m` (only the first `n` lanes matter): initially
the planes are contiguous. Split into halves of `h` planes each, moving
the second half from offset `h*n` to `h*m`. Now do the same within
each half in parallel, etc. Narrowing does the steps in reverse.

For larger chunks, `SIMD.Vertical.Doubling` uses a divide-and-conquer
algorithm to process more bits at a time.
-/

@[expose] public section
namespace OAI.Tactic.SIMD.Vertical
namespace Rows
namespace Parallel

def choose (z x y : Nat) := Nat.xor x (z.land (x.xor y))

theorem testBit_choose (z x y j : Nat) :
    (choose z x y).testBit j = if z.testBit j then y.testBit j else x.testBit j := by
  change (x ^^^ (z &&& (x ^^^ y))).testBit j = _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor]
  cases z.testBit j <;> cases x.testBit j <;> cases y.testBit j <;> rfl

/-- Given a stripe mask, generate the next mask (half stripe width). -/
def halve (z h : Nat) := z.xor (z.shiftRight h)

/-- Local invariant at a group of length `len` starting at `s`: the stripe
mask is constant `b` on the group and `!b` on the following group. -/
private def Stripe (z s len : Nat) (b : Bool) : Prop :=
  ∀ j, s ≤ j → j < s + len + len →
    z.testBit j = if j < s + len then b else !b

private theorem Stripe.halve_spec {z s h : Nat} {b : Bool} (hz : Stripe z s (h+h) b) :
    Stripe (halve z h) s h false ∧ Stripe (halve z h) (s+h) h true := by
  constructor <;> intro j hj hj'
  · change (z ^^^ (z >>> h)).testBit j = _
    rw [Nat.testBit_xor, Nat.testBit_shiftRight,
      hz _ (by omega) (by omega), hz _ (by omega) (by omega),
      ite_eq_left (by omega)]
    split
    · rw [ite_eq_left (by omega)]
      cases b <;> rfl
    · rw [ite_eq_right (by omega)]
      cases b <;> rfl
  · change (z ^^^ (z >>> h)).testBit j = _
    rw [Nat.testBit_xor, Nat.testBit_shiftRight,
      hz _ (by omega) (by omega), hz _ (by omega) (by omega)]
    rw [ite_eq_right (show ¬ (h+j < s+(h+h)) by omega)]
    rw [← Nat.add_assoc]
    split <;> cases b <;> rfl

private theorem Stripe.bit {z s len : Nat} {b : Bool} (hz : Stripe z s len b)
    {j} (hj : s ≤ j) (hj' : j < s + len) : z.testBit j = b := by
  rw [hz j hj (by omega), ite_eq_left hj']

private theorem stripe_mask (len : Nat) : Stripe (mask len) 0 len true := by
  intro j _ _
  rw [testBit_mask, Nat.zero_add]
  split <;> simp [*]

def wider (m d p : Nat) : Nat → Nat → Nat :=
  p.rec (fun _ x => x) fun q ih z x =>
    let z' := halve z ((one q).mul m)
    ih z' (choose z' x (x.shiftLeft ((one q).mul d)))

def narrower (m d p : Nat) : Nat → Nat → Nat :=
  p.rec (fun _ x => x) fun q ih z x =>
    let z' := halve z ((one q).mul m)
    let y := ih z' x
    let t := (one q).mul d
    choose (z'.shiftRight t) y (y.shiftRight t)

private theorem one_succ_mul (p n : Nat) :
    one (p+1)*n = one p*n + one p*n := by
  rw [one_eq, one_eq, Nat.pow_succ, Nat.mul_two, Nat.add_mul]

private theorem wider_spec {m n d p z s x i k : Nat} {b : Bool} (hd : m = n + d)
    (hz : Stripe z s (one p*m) b) (hi : i < n) (hk : k < one p) :
    (wider m d p z x).testBit (s+k*m+i) = x.testBit (s+k*n+i) := by
  induction p generalizing z s b k x with
  | zero =>
    change k < 1 at hk
    rw [show k = 0 by omega, Nat.zero_mul, Nat.zero_mul]
    rfl
  | succ p ih =>
    rw [one_succ_mul] at hz
    rw [one_eq, Nat.pow_succ, ← one_eq, Nat.mul_two] at hk
    have hl := hz.halve_spec.1
    have hr := hz.halve_spec.2
    have hs : one p*m = one p*n + one p*d := by rw [hd, Nat.mul_add]
    change (wider m d p (halve z (one p*m))
      (choose (halve z (one p*m)) x (x <<< (one p*d)))).testBit _ = _
    by_cases h : k < one p
    · have hb : k*n+i < one p*n := (offset_lt_iff hi).2 h
      rw [ih hl h, testBit_choose, hl.bit (by omega) (by omega)]
      rfl
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      have hl' : l < one p := by omega
      have hb : l*n+i < one p*n := (offset_lt_iff hi).2 hl'
      rw [Nat.add_mul, ← Nat.add_assoc s, ih hr hl', testBit_choose,
        hr.bit (by omega) (by omega), ite_eq_left rfl, Nat.testBit_shiftLeft,
        decide_eq_true (by omega), Bool.true_and, Nat.add_mul]
      congr 1
      omega

private theorem narrower_spec {m n d p z s x i k : Nat} {b : Bool} (hd : m = n + d)
    (hz : Stripe z s (one p*m) b) (hi : i < n) (hk : k < one p) :
    (narrower m d p z x).testBit (s+k*n+i) = x.testBit (s+k*m+i) := by
  induction p generalizing z s b k with
  | zero =>
    change k < 1 at hk
    rw [show k = 0 by omega, Nat.zero_mul, Nat.zero_mul]
    rfl
  | succ p ih =>
    rw [one_succ_mul] at hz
    rw [one_eq, Nat.pow_succ, ← one_eq, Nat.mul_two] at hk
    have hl := hz.halve_spec.1
    have hr := hz.halve_spec.2
    have hs : one p*m = one p*n + one p*d := by rw [hd, Nat.mul_add]
    let y := narrower m d p (halve z (one p*m)) x
    change (choose (halve z (one p*m) >>> (one p*d)) y (y >>> (one p*d))).testBit _ = _
    rw [testBit_choose, Nat.testBit_shiftRight]
    by_cases h : k < one p
    · have hb : k*n+i < one p*n := (offset_lt_iff hi).2 h
      rw [hl.bit (by omega) (by omega)]
      exact ih hl h
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      have hl' : l < one p := by omega
      have hb : l*n+i < one p*n := (offset_lt_iff hi).2 hl'
      have e : one p*d + (s + (one p+l)*n+i) = s+one p*m+l*n+i := by
        rw [Nat.add_mul]; omega
      rw [e, hr.bit (by omega) (by omega), ite_eq_left rfl, Nat.testBit_shiftRight, e,
        Nat.add_mul, ← Nat.add_assoc s]
      exact ih hr hl'

def grow (w m d x : Nat) :=
  wider m d (depth w) (mask ((one (depth w)).mul m)) x

def shrink (w m d x : Nat) :=
  narrower m d (depth w) (mask ((one (depth w)).mul m)) x

theorem testBit_grow {w m n d x k i : Nat} (hd : m = n + d)
    (hk : k < w) (hi : i < n) :
    (grow w m d x).testBit (k*m+i) = x.testBit (k*n+i) := by
  have hk' : k < one (depth w) := by
    rw [one_eq]; exact Nat.lt_of_lt_of_le hk (le_pow_depth w)
  have h := wider_spec (x := x) hd (stripe_mask _) hi hk'
  rw [Nat.zero_add, Nat.zero_add] at h
  exact h

theorem testBit_shrink {w m n d x k i : Nat} (hd : m = n + d)
    (hk : k < w) (hi : i < n) :
    (shrink w m d x).testBit (k*n+i) = x.testBit (k*m+i) := by
  have hk' : k < one (depth w) := by
    rw [one_eq]; exact Nat.lt_of_lt_of_le hk (le_pow_depth w)
  have h := narrower_spec (x := x) hd (stripe_mask _) hi hk'
  rw [Nat.zero_add, Nat.zero_add] at h
  exact h

/-- Take rows `start ... start+n-1` of `m`. -/
def slice (w m start n x : Nat) :=
  cut (w.mul n) (shrink w m (m.sub n) (x.shiftRight start))

theorem lane_slice {w m start n x i : Nat} (hn : start + n ≤ m) (hi : i < n) :
    lane n w (slice w m start n x) i = lane m w x (start+i) := by
  rw [slice]
  change lane n w (cut (w*n) (shrink w m (m-n) (x >>> start))) i = _
  rw [lane_cut hi]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [lane_getLsbD hk, lane_getLsbD hk,
    testBit_shrink (by omega) hk hi, Nat.testBit_shiftRight, Nat.add_left_comm]

/-- Append rows. -/
def join (w m n x y : Nat) :=
  let l := m.add n
  cut (w.mul l) <|
    choose (splat l w (mask m))
      ((grow w l m y).shiftLeft m) (grow w l n x)

theorem lane_join {w m n x y i : Nat} (hi : i < m+n) :
    lane (m+n) w (join w m n x y) i =
    if i < m then lane m w x i else lane n w y (i-m) := by
  change lane (m+n) w (cut (w*(m+n))
    (choose (splat (m+n) w (mask m)) (grow w (m+n) m y <<< m) (grow w (m+n) n x))) i = _
  rw [lane_cut hi]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [lane_getLsbD hk, testBit_choose, testBit_splat hi, testBit_mask,
    decide_eq_true hk, Bool.and_true]
  simp only [decide_eq_true_eq]
  split
  next h => rw [lane_getLsbD hk, testBit_grow rfl hk h]
  next h =>
    rw [lane_getLsbD hk, Nat.testBit_shiftLeft, decide_eq_true (by omega),
      Bool.true_and, show k*(m+n)+i-m = k*(m+n)+(i-m) by omega,
      testBit_grow (Nat.add_comm m n) hk (by omega)]

end Parallel

/-! Choose implementation by size. -/

def recursiveSlice (m : Nat) := Nat.ble 16384 m
def recursiveJoin (rows : Nat) := Nat.ble 8192 rows

/-- Take rows `start ... start+n-1` of `m`. -/
def slice (w m start n x : Nat) :=
  cond (w.beq 0) 0 <|
    cond (recursiveSlice m) (Doubling.slice w m start n x) (Parallel.slice w m start n x)

/-- Append rows. -/
def join (w m n x y : Nat) :=
  cond (w.beq 0) 0 <|
    cond (recursiveJoin (m.add n)) (Doubling.join w m n x y) (Parallel.join w m n x y)

theorem lane_slice {w m start n x i : Nat} (hn : start + n ≤ m) (hi : i < n) :
    lane n w (slice w m start n x) i = lane m w x (start+i) := by
  unfold slice
  cases h : w.beq 0 with
  | true =>
    obtain rfl := Nat.eq_of_beq_eq_true h
    exact BitVec.eq_of_getLsbD_eq fun _ _ => by omega
  | false =>
    cases recursiveSlice m
    · exact Parallel.lane_slice hn hi
    · exact Doubling.lane_slice hn hi

theorem lane_join {w m n x y i : Nat} (hi : i < m+n) :
    lane (m+n) w (join w m n x y) i =
    if i < m then lane m w x i else lane n w y (i-m) := by
  unfold join
  cases h : w.beq 0 with
  | true =>
    obtain rfl := Nat.eq_of_beq_eq_true h
    exact BitVec.eq_of_getLsbD_eq fun _ _ => by omega
  | false =>
    cases recursiveJoin (m.add n)
    · exact Parallel.lane_join hi
    · exact Doubling.lane_join hi

end Rows
end OAI.Tactic.SIMD.Vertical
