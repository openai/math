module
public import OAI.Tactic.RelationalAlgebra.Step

/-!
# A proof step for joins

The binary join plan macro need not enumerate the product to certify
coverage.

* Each left row owns an interval (segment) of output indices. Segments
  run in order. Column `e` of exclusive end offsets. Per-segment
  translation into the sorted right index.
* The translated interval must include every right row matching the
  left key or key band (closed interval). That's checked by bracketing
  the band between right keys (table `v`) **outside** the translated interval.

`Step.joinSegment` proves, given symbolic indices with matching keys,
that there's an output index decoding to these indices (left via rank
on `e`; sorted-right via translation). The hypotheses fit the SIMD
backend: sorted columns, scalar conditions that may be checked over
the individual rows.

These are properties of a particular plan construction, not built into
the meaning of any proof input: the proof compiler emits ordinary
applications of this lemma and other step lemmas.
-/

@[expose] public section
namespace OAI.Tactic.RelationalAlgebra.Step
open SIMD Op

local notation "tt₁" => Op.lit 1 1

variable {w a b c n m q k : Nat}

private theorem read {f : Col w} {i : BitVec a} (hi : i.toNat < n) :
    row w a n f i = f i.toNat := by
  simp [row, Col.get, hi]

private theorem prev_nat (i : BitVec a) (hi : 1 ≤ i.toNat) :
    (sub a i (lit a 1)).toNat = i.toNat - 1 := by
  have h := lit_toNat (Nat.lt_of_le_of_lt hi i.isLt)
  rw [sub, BitVec.toNat_sub_of_le (by rwa [BitVec.le_def, h]), h]

private theorem prev_read {f : Col w} {i : BitVec a} (hi : i.toNat ≤ n) (hp : i.toNat > 0) :
    row w a n f (sub a i (lit a 1)) = f (i.toNat-1) := by
  rw [read, prev_nat _ hp]
  rw [prev_nat _ hp]
  omega

private theorem starts {e : Col w} {i : BitVec a}
    (hn : n < 2^a) (se : Col.Sorted n e) (hi : i.toNat < n) :
    row w a n e (sub a i (lit a 1)) ≤ row w a n e i := by
  cases Nat.eq_zero_or_pos i.toNat with
  | inr hp => rw [read hi, prev_read (Nat.le_of_lt hi) hp]; exact se.mono (by omega) hi
  | inl hz =>
    have h := lit_toNat (w := a) (n := 1) (by omega)
    have hn' : ¬(sub a i (lit a 1)).toNat < n := by
      rw [sub, BitVec.toNat_sub_of_lt (by rw [BitVec.lt_def,h,hz]; decide), h, hz]
      omega
    rw [row, Col.get, ite_eq_right hn', BitVec.le_def]
    simp

-- Bracketing in v gives index inequalities.
private theorem fence {v : Col k} (sv : Col.Sorted m v) {p : Nat}
    (hp : p < m) (lo hi : BitVec w)
    (hlo : lo.toNat ≤ m)
    (hl : lo = lit w 0 ∨ row k w m v (sub w lo (lit w 1)) < v p)
    (hr : ¬hi.toNat < m ∨ v p < row k w m v hi) :
    lo.toNat ≤ p ∧ p < hi.toNat := by
  constructor
  · by_cases lt : p < lo.toNat
    · cases hl with
      | inl h => simp [h, lit]
      | inr h =>
        rw [prev_read hlo (by omega), BitVec.lt_def] at h
        have := BitVec.le_def.mp (sv.mono (i := p) (j := lo.toNat-1) (by omega) (by omega))
        omega
    · omega
  · by_cases le : hi.toNat ≤ p
    · have h := hr.resolve_left (by omega)
      rw [read (by omega), BitVec.lt_def] at h
      have := BitVec.le_def.mp (sv.mono le hp)
      omega
    · omega

private theorem cases_sub (x d : BitVec w) :
    (d.toNat ≤ x.toNat ∧ (x-d).toNat = x.toNat-d.toNat) ∨
    (x.toNat < d.toNat ∧ (x-d).toNat = 2^w-(d.toNat-x.toNat)) := by
  by_cases h : d.toNat ≤ x.toNat
  · exact .inl ⟨h, BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)⟩
  · exact .inr ⟨by omega, BitVec.toNat_sub_of_lt (BitVec.lt_def.mpr (by omega))⟩

private theorem translated' (l r x d : BitVec w)
    (h : (l-d).toNat ≤ (r-d).toNat)
    (hx : l.toNat ≤ x.toNat ∧ x.toNat < r.toNat) :
    (l-d).toNat ≤ (x-d).toNat ∧ (x-d).toNat < (r-d).toNat := by
  have h1 := cases_sub l d
  have h2 := cases_sub r d
  have h3 := cases_sub x d
  have hr := r.isLt; have hd := d.isLt
  omega

private theorem translated (start stop p d : BitVec w)
    (h : start ≤ stop)
    (hp : (start+d).toNat ≤ p.toNat ∧ p.toNat < (stop+d).toNat) :
    start.toNat ≤ (p-d).toNat ∧ (p-d).toNat < stop.toNat := by
  simpa only [BitVec.add_sub_cancel] using translated' _ _ p d
    (by simpa only [BitVec.add_sub_cancel] using BitVec.le_def.mp h :
      ((start+d)-d).toNat ≤ ((stop+d)-d).toNat) hp

-- Decode segment by rank.
private theorem owner {e : Col w} {i : BitVec a}
    (se : Col.Sorted n e) (hi : i.toNat < n) (x : BitVec w)
    (h : (row w a n e (sub a i (lit a 1))).toNat ≤ x.toNat ∧
      x.toNat < (row w a n e i).toNat) :
    rank w a n e (add w x (lit w 1)) = i := by
  rw [read hi] at h
  have := (e i.toNat).isLt
  have inc : (add w x (lit w 1)).toNat = x.toNat + 1 := by
    have h1 := lit_toNat (w := w) (n := 1) (by omega)
    rw [add, BitVec.toNat_add_of_lt (by omega), h1]
  rw [rank, Col.rank_eq se i.toNat (Nat.le_of_lt hi), BitVec.ofNat_toNat]
  · simp
  · intro hp
    rw [prev_read (Nat.le_of_lt hi) hp] at h
    rw [BitVec.lt_def]
    omega
  · intro _
    rw [BitVec.le_def]
    omega

private theorem notIff : ∀ x, Op.not 1 x = tt₁ ↔ ¬ x = tt₁ := by decide

/-- In raw word syntax to plug directly into a symbolic equational proof.
`p` is the sorted right index, `i` the left index, `s` the output index.

* Sizes `n m q` of left/right/output; index bit widths `a b c`.
* Arithmetic width `w` can also represent right and output sizes.
* `e` (length `n`) nondecreasing segment ends.
* `d` translation: add it to segment output indices/offsets to get sorted right ones.
* `v` (length `m`) sorted right keys of width `k`.
-/
theorem joinSegment (n m q a b c w k : Nat)
    (e : Col w) (v : Col k) (i : BitVec a) (p : BitVec b)
    (low high : BitVec k) (d : BitVec w)
    (sizes : decide (n < 2^a ∧ m < 2^b ∧ q < 2^c ∧ m < 2^w ∧ q < 2^w) = true)
    (se : Col.Sorted n e) (sv : Col.Sorted m v)
    (hi : ult a i (lit a n) = tt₁)
    (hp : ult b p (lit b m) = tt₁)
    (hl : Op.not 1 (ult k (row k b m v p) low) = tt₁)
    (hr : Op.not 1 (ult k high (row k b m v p)) = tt₁) :
    let start := row w a n e (sub a i (lit a 1))
    let stop := row w a n e i
    let lo := add w start d
    let hi' := add w stop d
    let s := extract w 0 c (sub w (extract b 0 w p) d)
    let sw := extract c 0 w s
    Op.and 1
        (Op.and 1 (Op.not 1 (ult w (lit w q) stop))
          (Op.not 1 (ult w (lit w m) lo)))
        (Op.and 1 (Op.or 1 (Op.eq w lo (lit w 0))
            (ult k (row k w m v (sub w lo (lit w 1))) low))
          (Op.or 1 (Op.not 1 (ult w hi' (lit w m)))
            (ult k high (row k w m v hi')))) = tt₁ →
    Op.and 1
        (ult c s (lit c q))
        (Op.and 1 (Op.eq a (rank w a n e (add w sw (lit w 1))) i)
          (Op.eq b (extract w 0 b (add w sw d)) p)) = tt₁ := by
  intro start stop lo hi' s sw ok
  obtain ⟨na,mb,qc,mw,qw⟩ := of_decide_eq_true sizes
  rw [below_iff _ na] at hi
  rw [below_iff _ mb] at hp
  rw [notIff, ult_iff, read hp, Nat.not_lt] at hl hr
  simp only [andIff, orIff, notIff, eq_iff, ult_iff,
    lit_toNat qw, lit_toNat mw, Nat.not_lt] at ok
  have hstop : stop.toNat ≤ q := ok.1.1
  have hf := fence sv hp lo hi' ok.1.2
    (ok.2.1.imp_right fun h => BitVec.lt_def.mpr (Nat.lt_of_lt_of_le h hl))
    (ok.2.2.imp Nat.not_lt.mpr fun h => BitVec.lt_def.mpr (Nat.lt_of_le_of_lt hr h))

  let pw := extract b 0 w p
  have pw_nat : pw.toNat = p.toNat := resize_toNat p (Nat.lt_trans hp mw)
  have ht := translated start stop pw d (starts na se hi) (by rw [pw_nat]; exact hf)
  have hslt := Nat.lt_of_lt_of_le ht.2 hstop

  have s_nat : s.toNat = (pw-d).toNat :=
    resize_toNat (pw-d) (Nat.lt_trans hslt qc)
  have sw_eq : sw = pw-d := BitVec.eq_of_toNat_eq
    ((resize_toNat s (by rw [s_nat]; exact (pw-d).isLt)).trans s_nat)

  simp only [andIff, eq_iff, sw_eq, below_iff _ qc, s_nat]
  refine ⟨hslt, owner se hi (pw-d) ht, BitVec.eq_of_toNat_eq ?_⟩
  rw [add, BitVec.sub_add_cancel, resize_toNat _ (by rw [pw_nat]; exact p.isLt), pw_nat]

/-! ## Appending across inequalities

For joins with composite keys (equal prefix, inequalities on suffix).
-/

theorem leZeroLeft (w : Nat) (x : BitVec w) :
    Op.not 1 (ult w x (lit w 0)) = tt₁ := by
  rw [notIff, ult_iff]; simp [lit]

theorem leMaxRight (w : Nat) (x : BitVec w) :
    Op.not 1 (ult w (Op.not w (lit w 0)) x) = tt₁ := by
  rw [notIff, ult_iff]; simp [lit, Op.not]
  exact Nat.le_sub_one_of_lt x.isLt

private theorem toNat_app (x : BitVec a) (y : BitVec b) :
    (app a b x y).toNat = (x.toNat <<< b) + y.toNat := by
  rw [app, BitVec.toNat_append, Nat.shiftLeft_add_eq_or_of_lt y.isLt]

theorem lePrefix (a b : Nat) (k : BitVec a) (x y : BitVec b)
    (h : Op.not 1 (ult b y x) = tt₁) :
    Op.not 1 (ult (a+b) (app a b k y) (app a b k x)) = tt₁ := by
  simpa only [notIff, ult_iff, toNat_app, Nat.add_lt_add_iff_left] using h

theorem leSuffix (a b : Nat) (x y : BitVec a) (l h : BitVec b)
    (hlt : ult a x y = tt₁) :
    Op.not 1 (ult (a+b) (app a b y h) (app a b x l)) = tt₁ := by
  rw [ult_iff] at hlt
  rw [notIff, ult_iff, toNat_app, toNat_app,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have := Nat.mul_le_mul_right (2^b) hlt
  rw [Nat.succ_mul] at this
  omega

/-! ## Slicing into an interval (for grouped filters) -/

/-- Given interval bounds on a global index, recover a bounded local
index in the interval. -/
theorem localIndex (w k start stop len : Nat) (x : BitVec w)
    (sizes : decide (stop < 2^w ∧ len < 2^k ∧ stop = start + len) = true)
    (lo : Op.not 1 (ult w x (lit w start)) = tt₁)
    (hi : ult w x (lit w stop) = tt₁) :
    let i := extract w 0 k (sub w x (lit w start))
    Op.and 1 (ult k i (lit k len))
      (Op.eq w (add w (extract k 0 w i) (lit w start)) x) = tt₁ := by
  obtain ⟨ht,hk,h⟩ := of_decide_eq_true sizes
  have hs : start < 2^w := by omega
  rw [notIff, below_iff _ hs] at lo
  rw [below_iff _ ht] at hi
  have lt : (sub w x (lit w start)).toNat < len := by
    rw [sub, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, lit_toNat hs]; omega), lit_toNat hs]
    omega
  obtain ⟨hl,he⟩ := rebound _ hk lt
  dsimp only
  rw [andIff, eq_iff, he, add, sub, BitVec.sub_add_cancel]
  exact ⟨hl,rfl⟩

/-! ## Rank cuts -/

theorem weakTrans (w : Nat) (x y z : BitVec w)
    (h : Op.not 1 (ult w y x) = tt₁)
    (k : Op.not 1 (ult w z y) = tt₁) :
    Op.not 1 (ult w z x) = tt₁ := by
  simp only [notIff, ult_iff] at *
  omega

theorem thresholdLow (w : Nat) (x : BitVec w) (t : BitVec (w+1))
    (h : Op.not 1 (ult (w+1) (extract w 0 (w+1) x) t) = tt₁) :
    Op.and 1 (ult (w+1) t (lit (w+1) (2^w)))
             (Op.not 1 (ult w x (extract (w+1) 0 w t))) = tt₁ := by
  have wlt : 2^w < 2^(w+1) := by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos w
    omega
  rw [notIff, ult_iff, resize_toNat x (Nat.lt_trans x.isLt wlt)] at h
  have tl : t.toNat < 2^w := Nat.lt_of_le_of_lt (Nat.le_of_not_gt h) x.isLt
  rw [andIff, ult_iff, lit_toNat wlt, notIff, ult_iff, resize_toNat t tl]
  exact ⟨tl,h⟩

end OAI.Tactic.RelationalAlgebra.Step
