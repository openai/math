module

public import OAI.NumberTheory.Transcendence.Exponential.Braid.Mask

/-!
# Masked label route

Deterministic-message verifier for **one pair of digits**. This will put
the requisite read-and-restore tensor into the closure of an inexpensive
family of networks. Four sites are involved:

* O (source of label),
* A (front read of masked label),
* R (reset read of original label),
* T (destination for original label).

A correct assignment gives the same label at O,R,T, and at A the label
plus a mask also known at O,R. The resource bound will price three
wires on O-A-R-T of capacity slightly larger than a digit and one on
O-T slightly smaller than a digit.

Unlike P4, where relative mask size is important, here we handle arbitrary
cyclic masks by splitting the digits for each pair. We send the coarse
blocks (for the second digit rotated using the mask) via detour, and apply
a quadratic-weight trick like in P4 only on the low digits (imbalanced,
so e.g. wiring the difference needs very little overhead). A shift ambiguity
at T is simply absorbed into a slightly wider range on the last wire.

This file is independent of tensor price: we prove the correct assignment
can be isolated as a strict minimum with local weights. In tensor networks
this is a degeneration. Verifier *always* assumes the masks agree; appropriate
in our use with already-shared controller and constrained slot.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Braid

/-- Blocks with sizes `H` (second digit) and `L = t H` (first digit). -/
structure Slip (n : ℕ) where
  t : ℕ
  H : ℕ
  [nz_t : NeZero t]
  [nz_H : NeZero H]
  lo : n ≤ t^2 * H
  hi : t^2 * H ≤ n + H

namespace Slip

attribute [instance] nz_t nz_H

abbrev Digit (n : ℕ) := ZMod n × ZMod n

variable {n : ℕ} (s : Slip n)

def L := s.t * s.H

def span := s.L + 3*s.H

instance : NeZero s.L := by unfold L; infer_instance

instance : NeZero s.span := ⟨by
  unfold span
  have := NeZero.ne s.L
  omega⟩

abbrev Coarse := Fin s.t × Fin (s.t^2)

/-- Alphabet from O to A, also R to A. -/
abbrev Front := s.Coarse × Fin s.span

/-- Alphabet from R to T. -/
abbrev Last := Fin (s.t^2) × Fin (s.t * s.span)

/-- Alphabet from O to T. -/
abbrev Chord := Fin s.H

theorem card_front : Nat.card s.Front = s.t^2 * (s.t * s.span) := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin]
  ring

theorem card_last : Nat.card s.Last = Nat.card s.Front := by
  rw [card_front, Nat.card_prod, Nat.card_fin, Nat.card_fin]

variable [NeZero n]

/-! ### Splitting both digits and handling shifts -/

private def block (x : ZMod n) : Fin s.t :=
  ⟨x.val / s.L, (Nat.div_lt_iff_lt_mul (NeZero.pos s.L)).mpr <| by
    have e : s.t * s.L = s.t^2 * s.H := by unfold L; ring
    exact (x.val_lt.trans_le s.lo).trans_eq e.symm⟩

private def low (x : ZMod n) : Fin s.L :=
  ⟨x.val % s.L, Nat.mod_lt _ (NeZero.pos _)⟩

private theorem block_low (x : ZMod n) :
    (s.L : ZMod n) * (s.block x).val + (s.low x).val = x := by
  rw [← Nat.cast_mul, ← Nat.cast_add]
  change ((↑(s.L * (x.val / s.L) + x.val % s.L)) : ZMod n) = x
  rw [Nat.div_add_mod, ZMod.natCast_zmod_val]

private def key (y : ZMod n) : Fin (s.t^2) :=
  ⟨y.val / s.H, (Nat.div_lt_iff_lt_mul (NeZero.pos s.H)).mpr (y.val_lt.trans_le s.lo)⟩

private def lo₂ (y : ZMod n) : Fin s.H :=
  ⟨y.val % s.H, Nat.mod_lt _ (NeZero.pos _)⟩

private theorem key_lo (y : ZMod n) :
    (s.H : ZMod n) * (s.key y).val + (s.lo₂ y).val = y := by
  rw [← Nat.cast_mul, ← Nat.cast_add]
  exact Eq.trans (congrArg _ (Nat.div_add_mod _ _)) (ZMod.natCast_zmod_val _)

/-- Effective low shift when rotating a key by the second mask digit. -/
private def shift (k : Fin (s.t^2)) (b : ZMod n) : ℕ :=
  (s.lo₂ b).val +
    if s.t^2 ≤ k.val + (s.key b).val then s.t^2 * s.H - n else 0

private theorem shift_lt (k : Fin (s.t^2)) (b : ZMod n) :
    s.shift k b < 2*s.H := by
  have h := s.hi
  unfold shift
  split <;> omega

private theorem shifted (y b : ZMod n) :
    (s.H : ZMod n) * (s.key y + s.key b).val + (s.lo₂ y).val + s.shift (s.key y) b =
      y + b := by
  calc
    _ = (s.H : ZMod n) * (s.key y).val + (s.lo₂ y).val +
        ((s.H : ZMod n) * (s.key b).val + (s.lo₂ b).val) := by
      rw [shift, Fin.val_add_eq_ite]
      split
      · rename_i h
        rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_add, Nat.cast_sub s.lo,
          ZMod.natCast_self, Nat.cast_mul]
        ring
      · rw [Nat.cast_add, Nat.add_zero]
        ring
    _ = _ := by rw [key_lo, key_lo]

variable (x m : Digit n)

private def coarse : s.Coarse :=
  (s.block (x.1 + m.1), s.key x.2 + s.key m.2)

private def i : Fin s.L := s.low (x.1 + m.1)

/-- Sent on chord O-T. -/
@[no_expose]
def v : s.Chord := s.lo₂ x.2

private def b : ℕ := s.shift (s.key x.2) m.2

/-- Base, when shifting the first coordinate back after splitting. -/
private def u : ℕ :=
  ((s.L : ZMod n) * (s.coarse x m).1.val - m.1).val

private theorem masked_first :
    (s.L : ZMod n) * (s.coarse x m).1.val + (s.i x m).val = x.1 + m.1 :=
  s.block_low _

private theorem unrotate :
    (s.u x m : ZMod n) + (s.i x m).val = x.1 := by
  rw [u, ZMod.natCast_zmod_val, sub_add_eq_add_sub, masked_first, add_sub_cancel_right]

/-! ### Messages and local lookup -/

/-- From O to A. -/
@[no_expose]
def oa : s.Front :=
  (s.coarse x m,
    ⟨(s.i x m).val + 3*s.H - ((s.v x).val + s.b x m), by
      exact (Nat.sub_le _ _).trans_lt (Nat.add_lt_add_right (s.i x m).isLt _)⟩)

private theorem oa_eq :
    (s.oa x m).2.val + ((s.v x).val + s.b x m) = (s.i x m).val + 3*s.H := by
  have hb : s.b x m < 2*s.H := s.shift_lt _ _
  have hv : (s.v x).val < s.H := (s.v x).isLt
  exact Nat.sub_add_cancel (by omega)

/-- From R to A. -/
@[no_expose]
def ra : s.Front :=
  (s.coarse x m, ⟨(s.i x m).val, (s.i x m).isLt.trans_le (Nat.le_add_right ..)⟩)

/-- From R to T. -/
@[no_expose]
def rt : s.Last :=
  (s.key x.2, ⟨s.u x m + (s.i x m).val + (s.v x).val, by
    have hu : s.u x m < n := ZMod.val_lt _
    have hv : (s.v x).val < s.H := (s.v x).isLt
    have hl : s.H ≤ s.L := Nat.le_mul_of_pos_left _ (NeZero.pos _)
    have hr : s.t * s.span = s.t^2 * s.H + 3*s.L := by unfold span L; ring
    have := s.lo
    omega⟩)

/-- At A, decode masked label using both messages. -/
@[no_expose]
def read (p q : s.Front) : Digit n :=
  (s.L * (p.1.1.val : ZMod n) + q.2.val,
   s.H * (p.1.2.val : ZMod n) + (q.2.val + (↑(3*s.H : ℕ) : ZMod n) - p.2.val))

/-- At T, decode original label. -/
@[no_expose]
def recover (p : s.Chord) (q : s.Last) : Digit n :=
  ((q.2.val : ZMod n) - p.val, s.H * (q.1.val : ZMod n) + p.val)

theorem read_ok :
    s.read (s.oa x m) (s.ra x m) = x + m := by
  refine Prod.ext (s.masked_first x m) ?_
  change s.H * ((s.key x.2 + s.key m.2).val : ZMod n) +
      ((s.i x m).val + (↑(3*s.H : ℕ) : ZMod n) - (s.oa x m).2.val) = x.2 + m.2
  rw [← Nat.cast_add, ← oa_eq, Nat.cast_add, add_sub_cancel_left, Nat.cast_add,
    ← add_assoc]
  exact s.shifted x.2 m.2

theorem recover_ok : s.recover (s.v x) (s.rt x m) = x := by
  refine Prod.ext ?_ (s.key_lo _)
  change ((↑(s.u x m + (s.i x m).val + (s.v x).val) : ZMod n)) - (s.v x).val = _
  rw [Nat.cast_add, add_sub_cancel_right, Nat.cast_add]
  exact s.unrotate x m

/-! ### Quadratic scores -/

private def atO : ℝ :=
  (↑(s.i x m).val : ℝ)^2 + (↑(s.v x).val : ℝ)^2 + 2 * (s.v x).val * s.u x m

private def atR : ℝ :=
  (↑(s.i x m).val : ℝ)^2 + (↑(s.v x).val : ℝ)^2 - 2 * (s.i x m).val * s.b x m

private def atA (p q : s.Front) : ℝ :=
  -2 * ((p.2.val : ℝ) - 3 * s.H) * q.2.val

private def atT (p : s.Chord) (q : s.Last) : ℝ :=
  -2 * p.val * q.2.val

private theorem key_eq {x y m : Digit n}
    (hc : s.coarse x m = s.coarse y m) : s.key x.2 = s.key y.2 :=
  add_right_cancel (congrArg Prod.snd hc)

private def gap (x y m : Digit n) : ℝ :=
  ((s.i x m).val - ((s.i y m).val : ℝ))^2 +
  ((s.v x).val - ((s.v y).val : ℝ))^2

private theorem scores_add (x y m : Digit n) (hc : s.coarse x m = s.coarse y m) :
    s.atO x m + s.atR y m + s.atA (s.oa x m) (s.ra y m) + s.atT (s.v x) (s.rt y m) =
      s.gap x y m := by
  have hb : s.b y m = s.b x m := by unfold b; rw [s.key_eq hc]
  have hu : s.u x m = s.u y m := by unfold u; rw [hc]
  unfold atO atR atA atT gap
  have he := congrArg (Nat.cast (R := ℝ)) (s.oa_eq x m)
  push_cast at he
  rw [hb, hu, eq_sub_of_add_eq he]
  simp only [ra, rt, Nat.cast_add]
  ring

private theorem gap_pos {x y m : Digit n} (hc : s.coarse x m = s.coarse y m)
    (hne : x ≠ y) : 0 < s.gap x y m := by
  unfold gap
  refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  intro h
  obtain ⟨hi,hv⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h.symm
  have hi' : (s.i x m).val = (s.i y m).val :=
    Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hi))
  have hv' : (s.lo₂ x.2).val = (s.lo₂ y.2).val :=
    Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hv))
  apply hne
  apply Prod.ext
  · apply add_right_cancel (b := m.1)
    rw [← s.masked_first x m, ← s.masked_first y m, hc, hi']
  · rw [← s.key_lo x.2, ← s.key_lo y.2, hv', s.key_eq hc]

open Filter Topology

private def monom (t score : ℝ) : ℂ := Real.exp (-t * score)

private theorem monom_add (t a b : ℝ) : monom t (a+b) = monom t a * monom t b := by
  simp [monom, mul_add, Real.exp_add]

/-- Local factor at O. -/
@[no_expose]
def kernelO (t : ℝ) (x m : Digit n) := monom t (s.atO x m)

/-- Local factor at R. -/
@[no_expose]
def kernelR (t : ℝ) (y m : Digit n) := monom t (s.atR y m)

/-- Local factor at A; includes a check for coarse block agreement. -/
@[no_expose]
def kernelA (t : ℝ) (a : Digit n) (p q : s.Front) :=
  if p.1 = q.1 ∧ a = s.read p q then monom t (s.atA p q) else 0

/-- Local factor at T. -/
@[no_expose]
def kernelT (t : ℝ) (z : Digit n) (p : s.Chord) (q : s.Last) :=
  if z = s.recover p q then monom t (s.atT p q) else 0

private theorem vanish {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => monom t c) atTop (𝓝 0) := by
  simpa only [monom, neg_mul, Complex.ofReal_zero, Function.comp_def, id_eq] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hc)).ofReal

/-- Four-wire protocol realizing the masked shared label in a limit.
O,R,T carry the label, A its masked version. The O,R factors and
all messages may use the mask. The A,T factors need not know it.
No correctness guarantee for two different masks. -/
theorem protocol (x y a z m : Digit n) :
    Tendsto
      (fun t => s.kernelO t x m * s.kernelR t y m *
        s.kernelA t a (s.oa x m) (s.ra y m) *
        s.kernelT t z (s.v x) (s.rt y m))
      atTop (𝓝 (if y = x ∧ a = x + m ∧ z = x then 1 else 0)) := by
  unfold kernelO kernelR kernelA kernelT
  by_cases hy : y = x
  · subst y
    have h : (s.oa x m).1 = (s.ra x m).1 := rfl
    simp only [read_ok, recover_ok, h, true_and]
    by_cases ha : a = x + m
    · by_cases hz : z = x
      · simp only [ha, hz, and_self, ite_true, ← monom_add, s.scores_add _ _ _ rfl]
        simp [gap, monom]
      · simp [hz]
    · simp [ha]
  rw [ite_eq_right (fun h => hy h.1)]
  split_ifs
  · rename_i hc _
    have h : s.coarse x m = s.coarse y m := hc.1
    simp only [← monom_add, s.scores_add _ _ _ h]
    exact vanish (s.gap_pos h (Ne.symm hy))
  all_goals simp

/-! ### Wire capacities in nats -/

theorem chord_bound (ht : 2 ≤ s.t) :
    logCard s.Chord ≤ Real.log n - 2 * Real.log s.t + 1 / (s.t : ℝ) := by
  have ht' : (2 : ℝ) ≤ s.t := by exact_mod_cast ht
  have htp : (0 : ℝ) < s.t := by linarith
  have hH : (0 : ℝ) < s.H := Nat.cast_pos.mpr (NeZero.pos _)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have hhi : (s.t : ℝ)^2 * s.H ≤ n + (s.H : ℝ) := by exact_mod_cast s.hi
  have hsmall : (s.H : ℝ) * s.t ≤ n := by
    have h : (s.t : ℝ) + 1 ≤ (s.t : ℝ)^2 := by nlinarith only [ht']
    linarith only [mul_le_mul_of_nonneg_right h hH.le, hhi]
  have ht2 := pow_pos htp 2
  have key := Real.log_le_sub_one_of_pos (div_pos (mul_pos ht2 hH) hn)
  rw [Real.log_div (mul_pos ht2 hH).ne' hn.ne', Real.log_mul ht2.ne' hH.ne',
    Real.log_pow] at key
  have h' : (s.t : ℝ)^2 * s.H / n - 1 ≤ 1 / s.t := by
    rw [div_sub_one hn.ne', div_le_div_iff₀ hn htp]
    linarith only [mul_le_mul_of_nonneg_right hhi htp.le, hsmall]
  rw [logCard_fin]
  push_cast at key
  linarith only [key, h']

theorem front_bound (ht : 2 ≤ s.t) :
    logCard s.Front ≤ Real.log n + 2 * Real.log s.t + 4 / (s.t : ℝ) := by
  have htp : (0 : ℝ) < s.t := Nat.cast_pos.mpr (NeZero.pos _)
  have hH : (0 : ℝ) < s.H := Nat.cast_pos.mpr (NeZero.pos _)
  have h : 0 < (s.t : ℝ) + 3 := by positivity
  have key := Real.log_le_sub_one_of_pos (div_pos h htp)
  rw [Real.log_div h.ne' htp.ne', div_sub_one htp.ne', add_sub_cancel_left] at key
  have chord := s.chord_bound ht
  rw [logCard_fin] at chord
  have eq : (Nat.card s.Front : ℝ) = (s.t : ℝ)^3 * (s.t + 3) * s.H := by
    rw [card_front, span, L]
    push_cast
    ring
  rw [logCard, eq, Real.log_mul (by positivity) hH.ne',
    Real.log_mul (by positivity) h.ne', Real.log_pow]
  push_cast
  linarith only [key, chord, show (1 : ℝ)/s.t + 3/s.t = 4/s.t by ring]

omit [NeZero n] in
theorem logCard_last : logCard s.Last = logCard s.Front := by
  rw [logCard, card_last, logCard]

/-- Block choice for large alphabet. -/
theorem exists_slip (N : ℝ) (hN : 2 ≤ N)
    (big : 8 * Real.log N ≤ Real.log n) :
    ∃ s : Slip n, 2 ≤ s.t ∧ N ≤ s.t ∧ Real.log s.t ≤ 2 * Real.log N := by
  have hp : 0 < N := by linarith
  let t := ⌈N⌉₊
  have hNt : N ≤ t := Nat.le_ceil _
  have ht : (0 : ℝ) < t := hp.trans_le hNt
  have hlog := Real.log_le_log ht (show (t : ℝ) ≤ N^2 by
    exact (Nat.ceil_lt_add_one hp.le).le.trans (by nlinarith only [hN]))
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have tle : (t : ℝ)^4 ≤ n := by
    rw [← Real.log_le_log_iff (pow_pos ht _) hn, Real.log_pow]
    push_cast
    linarith only [big, hlog]
  have tle' : t^2 * t^2 ≤ n := by
    rw [← pow_add]
    exact_mod_cast tle
  have ht' : 0 < t := by exact_mod_cast ht
  let s : Slip n := {
    t
    H := n / (t^2) + 1
    nz_t := ⟨ht'.ne'⟩
    lo := (Nat.lt_mul_div_succ n (pow_pos ht' 2)).le
    hi := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.mul_div_le ..)
        (Nat.le.step ((Nat.le_div_iff_mul_le (pow_pos ht' 2)).mpr tle'))
  }
  exact ⟨s, show 2 ≤ t by exact_mod_cast hN.trans hNt, hNt, hlog⟩

end Slip

end OAI.NumberTheory.Transcendence.Exponential.Braid
