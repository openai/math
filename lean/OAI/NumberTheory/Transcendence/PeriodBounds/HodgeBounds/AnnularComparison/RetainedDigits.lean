module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Ideal
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Bins
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.MatrixGates

/-!
# RetainedCoordinates

*Arithmetic estimates* and *p-adic Schanuel*. Combinatorics of discarding low digits; image-coset
laws and independence of readings. Statements and basic definitions.

Uses Chop (ShearCalibration), StateSpace.Word, and DigitWindows.Panel on the action of
integral matrices on column labels. Credits also the papers
and project.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedCoordinates

open Equiv Real DigitWindows Bins
open scoped Alphabet

variable [Digit] {I : Type} (K : Region)

/-- Upper digits at threshold. -/
def high (c : ℤ) (x : Columns I K) : Columns I (K.high c) :=
  (K.chop I c x).2

/-- Threshold for discarding h low digits. -/
def atDigit (h : ℕ) : ℤ := K.lo + h

abbrev rest (h : ℕ) : Region := K.high (atDigit K h)

/-- All retained digits. -/
abbrev keep (h : ℕ) : Columns I K → Columns I (rest K h) :=
  high K (atDigit K h)

/-- Retained of the upper digits. -/
abbrev keepHigh (h : ℕ) (c : ℤ) (x : Columns I K) :=
  high (rest K h) c (keep K h x)

/-- Actual low digits count. -/
abbrev nLow (c : ℤ) : ℕ := (K.low c).len

omit [Digit] in
lemma nLow_atDigit (h : ℕ) : nLow K (atDigit K h) = min K.len h := by
  simp only [nLow, atDigit, Region.len, Region.low_lo, Region.low_hi]
  omega

lemma chop_low (c : ℤ) (x : Columns I K) (i) :
    ((K.chop I c x).1 i).val = (x i).val % Digit.val ^ nLow K c :=
  DigitRing.low_val _ _

lemma high_val (c : ℤ) (x : Columns I K) (i) :
    (high K c x i).val = (x i).val / Digit.val ^ nLow K c :=
  DigitRing.cut_top_val (K.cut c).1.le _

lemma keep_val (h : ℕ) (x : Columns I K) (i) :
    (keep K h x i).val = (x i).val / Digit.val ^ (min K.len h) := by
  rw [keep, high_val, nLow_atDigit]

omit [Digit] in
lemma nLow_rest (h : ℕ) (c : ℤ) :
    nLow (rest K h) c = nLow K c - min K.len h := by
  simp only [nLow, rest, atDigit, Region.len, Region.low_lo, Region.low_hi,
    Region.high_lo, Region.high_hi]
  omega

lemma keepHigh_val (h : ℕ) (c : ℤ) (x : Columns I K) (i) :
    (keepHigh K h c x i).val =
      (high K c x i).val / Digit.val ^ (min K.len h - nLow K c) := by
  rw [keepHigh, high_val, keep_val, high_val, nLow_rest, Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul, ← pow_add, ← pow_add]
  congr 2
  omega

lemma refines (h : ℕ) (c : ℤ) :
    Refines (high K c) (keepHigh (I := I) K h c) :=
  fun _ _ e => funext fun i =>
    ZMod.val_injective _ (by rw [keepHigh_val, keepHigh_val, e])

section Tolls
variable [Finite I]

lemma fair_high (c : ℤ) : Fair (high (I := I) K c) :=
  fair_snd.comp (fair_equiv (K.chop I c))

lemma fair_keep (h : ℕ) : Fair (keep (I := I) K h) := fair_high ..

lemma fair_keepHigh (h : ℕ) (c : ℤ) : Fair (keepHigh (I := I) K h c) :=
  (fair_high ..).comp (fair_keep ..)

/-- Maximum width potentially discarded. -/
def toll (d h : ℕ) : ℝ := d * (h * log Digit.val)

lemma toll_nonneg (d h : ℕ) : 0 ≤ toll d h :=
  mul_nonneg (Nat.cast_nonneg _) <| mul_nonneg (Nat.cast_nonneg _)
    (log_nonneg (by exact_mod_cast Digit.prime.one_lt.le))

lemma toll_keep (h : ℕ) :
    width (Columns I K) - width (Columns I (rest K h)) ≤ toll (Nat.card I) h := by
  rw [K.width_chop I (atDigit K h), add_sub_cancel_right, Region.width_columns,
    ← nLow, nLow_atDigit, toll, ← mul_assoc (Nat.card I : ℝ) h]
  have : 0 ≤ log Digit.val := log_nonneg (by exact_mod_cast Digit.prime.one_lt.le)
  gcongr
  exact min_le_right ..

lemma toll_high (h : ℕ) (c : ℤ) :
    width (Columns I (K.high c)) - width (Columns I ((rest K h).high c)) ≤
      toll (Nat.card I) h := by
  refine le_trans ?_ (toll_keep K h)
  rw [K.width_chop I c, (rest K h).width_chop I c]
  suffices width (Columns I ((rest K h).low c)) ≤ width (Columns I (K.low c)) by
    linarith only [this]
  rw [Region.width_columns, Region.width_columns, ← nLow, nLow_rest]
  have : 0 ≤ log Digit.val := log_nonneg (by exact_mod_cast Digit.prime.one_lt.le)
  gcongr
  exact Nat.sub_le ..

end Tolls

variable [Fintype I] {X Y A : Type}

def Covers (M : Matrix I I ℤ) (h : ℕ) : Prop :=
  ∀ x, (Digit.val ^ h) • x ∈ (stamp K M).range

def level [DecidableEq I] (M : Matrix I I ℤ) : ℕ :=
  padicValNat Digit.val M.det.natAbs

/-- Law of the new column at old external label y.
The main column is uniform. Either sign will give this law. -/
def shiftLaw (M : Matrix I I ℤ) (y : Columns I K) :=
  (unif (Columns I K)).map (fun x => y - stamp K M x)

structure OffcutLaw (M : Matrix I I ℤ) (h : ℕ) (y : Columns I K) : Prop where
  onCoset : ∃ r : ℝ, 0 < r ∧
    (∀ z, z - y ∈ (stamp K M).range → (shiftLaw K M y).weight z = r) ∧
    (∀ z, z - y ∉ (stamp K M).range → (shiftLaw K M y).weight z = 0)
  weighsHigh (z w) (same : (K.chop I (atDigit K h) z).1 = (K.chop I (atDigit K h) w).1) :
    (shiftLaw K M y).weight z = (shiftLaw K M y).weight w
  uniformHigh : (shiftLaw K M y).map (keep K h) = unif _

/-- All retained digits in the old external label. -/
def kept (e : Y ≃ Columns I K) (h : ℕ) (xy : X × Y) :=
  keep K h (e xy.2)

structure Independent [Alphabet X] [Alphabet Y]
    (e : Y ≃ Columns I K) (h : ℕ) (σ : Perm (X × Y)) : Prop where
  fwd : Fair (fun xy => (kept K e h xy, kept K e h (σ xy)))
  bwd : Fair (fun xy => (kept K e h xy, kept K e h (σ.symm xy)))

structure Facts (K : Region) (I : Type) [Fintype I] : Prop where
  image [DecidableEq I] (M : Matrix I I ℤ) (hne : M.det ≠ 0)
      (h : ℕ) (hh : level M ≤ h) :
    Covers K M h
  double (M : Matrix I I ℤ) (h : ℕ) :
    Covers K M h → Covers K (dbl M) h
  level_bound [DecidableEq I] (M : Matrix I I ℤ) (hne : M.det ≠ 0) :
    level M ≤ M.det.natAbs
  laws (M : Matrix I I ℤ) (h : ℕ) (hh : Covers K M h) (y) :
    OffcutLaw K M h y
  shifted {X Y A : Type} [Alphabet X]
    {m : X ≃ Columns I K × A} {e : Y ≃ Columns I K}
    {σ : Perm (X × Y)} {M : Matrix I I ℤ}
    (h : IsShear K m e σ M) (y : Y) :
    (unif X).map (fun x => e (σ (x,y)).2) = shiftLaw K M (e y) ∧
    (unif X).map (fun x => e (σ.symm (x,y)).2) = shiftLaw K M (e y)
  independent {X Y A : Type} [Alphabet X] [Alphabet Y]
    {m : X ≃ Columns I K × A} {e : Y ≃ Columns I K}
    {σ : Perm (X × Y)} {M : Matrix I I ℤ}
    (hc : CrossCold K m e σ M)
    {h : ℕ} (hh : Covers K M h) :
    Independent K e h σ

/-- Uniform offcuts claims (including a coset and digit-law statement
for actual shears). -/
def Theorem : Prop := ∀ [Digit] (K : Region) (I : Type) [Fintype I], Facts K I

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedCoordinates
