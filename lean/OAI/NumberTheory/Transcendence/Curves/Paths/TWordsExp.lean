module

public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsBasis
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Algebra.Algebra.Rat
import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp

/-!
# Antipode and exponential/logarithm

The antipode used here is the one with letters *primitive*: signed reversal
of words. The exp function applies to series with augmentation zero, log
to those with augmentation one. We extend each to all series by adjusting
the constant term first.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α β R S : Type*} {b c : Bound} {m n : ℕ}
variable [CommRing R] [CommRing S]

/-! ## Antipode -/

/-- Signed reversal. -/
def antipode : Series R α b →ₗ[R] Series R α b where
  toFun f := of (fun l => (-1)^l.length * f l.reverse)
  map_add' _ _ := by ext _ hl; simp [hl, mul_add]
  map_smul' _ _ := by ext _ hl; simp [hl, mul_left_comm]

@[simp] theorem antipode_apply (f : Series R α b) (l : List α) :
    antipode f l = (-1)^l.length * f l.reverse := by
  by_cases hl : b.Allows l.length
  · exact of_apply (fun l => (-1)^l.length * f l.reverse) hl
  · rw [apply_long _ hl, apply_long _ (by simpa), mul_zero]

@[simp] theorem aug_antipode (f : Series R α b) :
    aug (antipode f) = aug f := by simp [aug_apply]

@[simp] theorem antipode_one : antipode (1 : Series R α b) = 1 := by
  ext l; cases l <;> simp

@[simp] theorem antipode_const (r : R) :
    antipode (const r : Series R α b) = const r := by
  ext l; cases l <;> simp [const_apply]

@[simp] theorem antipode_antipode (f : Series R α b) :
    antipode (antipode f) = f := by
  ext; simp [← mul_assoc, ← mul_pow]

@[simp] theorem antipode_W (l : List α) :
    antipode (W l : Series R α b) = ((-1 : R)^l.length) • W l.reverse := by
  classical
  ext q hq
  by_cases h : l = q.reverse
  · subst l; simp [hq]
  · have : l.reverse ≠ q := by rintro rfl; simp at h
    simp [h, this]

@[simp] theorem antipode_X (a : α) :
    antipode (X a : Series R α b) = - X a := by simp [X]

omit [CommRing R] in
theorem sum_splits_reverse [AddCommMonoid R] (l : List α)
    (f : List α × List α → R) :
    ∑ p ∈ splits l.reverse, f p = ∑ p ∈ splits l, f (p.2.reverse, p.1.reverse) := by
  symm
  let g : List α × List α → List α × List α := fun p => (p.2.reverse, p.1.reverse)
  refine Finset.sum_nbij' g g ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp; simp [g, ← List.reverse_append, mem_splits.mp hp]
  · intro p hp; simp [g, ← List.reverse_append, mem_splits.mp hp]
  · simp [g]
  · simp [g]

@[simp] theorem antipode_mul (f g : Series R α b) :
    antipode (f*g) = antipode g * antipode f := by
  ext l hl
  have hr : b.Allows l.reverse.length := by simpa
  rw [antipode_apply, mul_apply _ _ hr, mul_apply _ _ hl, sum_splits_reverse, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [antipode_apply, antipode_apply, ← split_lengths hp, pow_add]
  dsimp
  ac_rfl

@[simp] theorem antipode_pow (f : Series R α b) (n : ℕ) :
    antipode (f^n) = antipode f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, antipode_mul, ih, pow_succ']

@[simp] theorem trunc_antipode (h : c ≤ b) (f : Series R α b) :
    trunc h (antipode f) = antipode (trunc h f) := by
  ext _ hl; simp [hl]

@[simp] theorem map_antipode (φ : R →+* S) (f : Series R α b) :
    map φ (antipode f) = antipode (map φ f) := by ext; simp

/-! ## Single-variable series in a series -/

/-- Drop the constant term. -/
def pos : Series R α b →ₗ[R] Series R α b :=
  LinearMap.id - (Algebra.linearMap R (Series R α b)).comp aug.toLinearMap

theorem pos_eq (f : Series R α b) : pos f = f - const (aug f) := rfl

@[simp] theorem aug_pos (f : Series R α b) : aug (pos f) = 0 := by
  simp [aug_apply, pos_eq]

@[simp] theorem pos_of_aug_zero {f : Series R α b} (hf : aug f = 0) : pos f = f := by
  simp [pos_eq, hf]

theorem pos_of_aug_one {f : Series R α b} (hf : aug f = 1) : pos f = f - 1 := by
  simp [pos_eq, hf]

@[simp] theorem pos_one : pos (1 : Series R α b) = 0 := by simp [pos_eq]

@[simp] theorem trunc_pos (h : c ≤ b) (f : Series R α b) :
    trunc h (pos f) = pos (trunc h f) := by simp [pos_eq]

@[simp] theorem map_pos (φ : R →+* S) (f : Series R α b) :
    map φ (pos f) = pos (map φ f) := by simp [pos_eq]

@[simp] theorem subst_pos [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) :
    subst x hx (pos f) = pos (subst x hx f) := by simp [pos_eq]

@[simp] theorem antipode_pos (f : Series R α b) :
    antipode (pos f) = pos (antipode f) := by simp [pos_eq]

/-- Apply a single-variable power series to the positive-length part. -/
def univariate (a : ℕ → R) (f : Series R α b) : Series R α b :=
  of (fun l => (∑ i ∈ Finset.range (l.length+1), a i • (pos f)^i : Series R α b) l)

theorem univariate_apply (a : ℕ → R) (f : Series R α b) (l : List α) :
    univariate a f l =
      (∑ i ∈ Finset.range (l.length+1), a i • (pos f)^i : Series R α b) l := by
  by_cases hl : b.Allows l.length
  · rw [univariate, of_apply _ hl]
  · rw [apply_long _ hl, apply_long _ hl]

theorem univariate_fin (a : ℕ → R) (f : TWords R α n) :
    univariate a f = ∑ i ∈ Finset.range (n+1), a i • (pos f)^i := by
  ext l hl
  rw [univariate_apply, sum_apply, sum_apply]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl)) fun i _ hi => ?_
  exact (orderGE_pow (aug_pos f) i).smul (a i) l (by simpa [Nat.lt_succ_iff] using hi)

@[simp] theorem aug_univariate (a : ℕ → R) (f : Series R α b) :
    aug (univariate a f) = a 0 := by simp [aug_apply, univariate_apply]

@[simp] theorem trunc_univariate (h : c ≤ b) (a : ℕ → R) (f : Series R α b) :
    trunc h (univariate a f) = univariate a (trunc h f) := by
  ext l hl
  rw [trunc_apply _ _ hl, univariate_apply, univariate_apply, ← trunc_apply h _ hl]
  simp only [map_sum, map_smul, map_pow, trunc_pos]

theorem map_univariate (φ : R →+* S) (a : ℕ → R) (f : Series R α b) :
    map φ (univariate a f) = univariate (fun i => φ (a i)) (map φ f) := by
  apply trunc_ext
  intro n h
  simp [univariate_fin, map_smul_coeff]

@[simp] theorem antipode_univariate (a : ℕ → R) (f : Series R α b) :
    antipode (univariate a f) = univariate a (antipode f) := by
  apply trunc_ext
  intro n h
  simp [univariate_fin]

@[simp] theorem subst_univariate [Finite α] (x : α → Series R β b)
    (hx : ∀ i, aug (x i) = 0) (a : ℕ → R) (f : Series R α b) :
    subst x hx (univariate a f) = univariate a (subst x hx f) := by
  apply trunc_ext
  intro n h
  simp [trunc_subst, univariate_fin]

theorem commute_univariate {f g : Series R α b} (h : Commute f g) (a : ℕ → R) :
    Commute f (univariate a g) := by
  change f * univariate a g = univariate a g * f
  refine trunc_ext fun n hn => ?_
  rewrite [map_mul, map_mul, trunc_univariate, univariate_fin]
  have hp : Commute (trunc hn f) (pos (trunc hn g)) :=
    (h.map (trunc hn)).sub_right (Algebra.commutes (aug (trunc hn g)) _).symm
  change Commute (trunc hn f) (∑ i ∈ Finset.range (n+1), a i • (pos (trunc hn g))^i)
  exact Commute.sum_right _ _ _ (fun i _ => (hp.pow_right i).smul_right (a i))

/-! ## Exponential and logarithm -/

variable [Algebra ℚ R] [Algebra ℚ S]

def exp (f : Series R α b) : Series R α b :=
  univariate (fun i => algebraMap ℚ R (i.factorial : ℚ)⁻¹) f

def log (f : Series R α b) : Series R α b :=
  univariate (fun i => algebraMap ℚ R ((-1 : ℚ)^(i+1) / i)) f

@[simp] theorem aug_exp (f : Series R α b) : aug (exp f) = 1 := by simp [exp]

@[simp] theorem aug_log (f : Series R α b) : aug (log f) = 0 := by simp [log]

@[simp] theorem trunc_exp (h : c ≤ b) (f : Series R α b) :
    trunc h (exp f) = exp (trunc h f) := trunc_univariate ..

@[simp] theorem subst_exp [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) : subst x hx (exp f) = exp (subst x hx f) := subst_univariate ..

@[simp] theorem antipode_exp (f : Series R α b) :
    antipode (exp f) = exp (antipode f) := antipode_univariate ..

theorem commute_exp {f g : Series R α b} (h : Commute f g) :
    Commute f (exp g) := commute_univariate h _

@[simp] theorem map_exp (φ : R →+* S) (f : Series R α b) :
    map φ (exp f) = exp (map φ f) := by
  simp [exp, map_univariate, RingHom.map_rat_algebraMap]

@[simp] theorem trunc_log (h : c ≤ b) (f : Series R α b) :
    trunc h (log f) = log (trunc h f) := trunc_univariate ..

@[simp] theorem subst_log [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) : subst x hx (log f) = log (subst x hx f) := subst_univariate ..

@[simp] theorem antipode_log (f : Series R α b) :
    antipode (log f) = log (antipode f) := antipode_univariate ..

theorem commute_log {f g : Series R α b} (h : Commute f g) :
    Commute f (log g) := commute_univariate h _

@[simp] theorem map_log (φ : R →+* S) (f : Series R α b) :
    map φ (log f) = log (map φ f) := by
  simp [log, map_univariate, RingHom.map_rat_algebraMap]

theorem exp_fin (f : TWords R α n) :
    exp f = ∑ i ∈ Finset.range (n+1), (i.factorial : ℚ)⁻¹ • (pos f)^i := by
  simp [exp, univariate_fin]

theorem log_fin (f : TWords R α n) :
    log f = ∑ i ∈ Finset.range (n+1), ((-1 : ℚ)^(i+1)/i) • (pos f)^i := by
  simp [log, univariate_fin]

omit [Algebra ℚ R] in
theorem nilpotent_pos (f : TWords R α n) : IsNilpotent (pos f) :=
  ⟨_, pow_eq_zero (aug_pos f)⟩

theorem exp_eq_nilpotent_exp_pos (f : TWords R α n) :
    exp f = IsNilpotent.exp (pos f) := by
  rw [exp_fin, IsNilpotent.exp_eq_sum (pow_eq_zero (aug_pos f))]

theorem exp_eq_nilpotent_exp {f : TWords R α n} (hf : aug f = 0) :
    exp f = IsNilpotent.exp f := by rw [exp_eq_nilpotent_exp_pos, pos_of_aug_zero hf]

open Groups.NilSeries

private theorem log_eq_nil_pos (f : TWords R α n) :
    log f = logOnePlus (pos f) := by
  rw [log_fin, logOnePlus_eq_sum (pow_eq_zero (aug_pos f))]

theorem log_exp_eq (f : Series R α b) : log (exp f) = pos f := by
  refine trunc_ext fun n h => ?_
  rw [trunc_log, trunc_exp, trunc_pos, log_eq_nil_pos, pos_of_aug_one (aug_exp _),
      exp_eq_nilpotent_exp_pos, logOnePlus_exp_sub_one (nilpotent_pos _)]

theorem exp_log_eq (f : Series R α b) : exp (log f) = pos f + 1 := by
  refine trunc_ext fun n h => ?_
  rw [trunc_exp, trunc_log, map_add, trunc_pos, map_one, exp_eq_nilpotent_exp (aug_log _),
      log_eq_nil_pos, exp_logOnePlus (nilpotent_pos _)]

@[simp] theorem log_exp {f : Series R α b} (hf : aug f = 0) :
    log (exp f) = f := (log_exp_eq _).trans (pos_of_aug_zero hf)

@[simp] theorem exp_log {f : Series R α b} (hf : aug f = 1) :
    exp (log f) = f := by rw [exp_log_eq, pos_of_aug_one hf, sub_add_cancel]

@[simp] theorem exp_zero : exp (0 : Series R α b) = 1 := by
  refine trunc_ext fun _ _ => ?_
  rw [trunc_exp, map_zero, map_one, exp_eq_nilpotent_exp (map_zero _), IsNilpotent.exp_zero]

@[simp] theorem log_one : log (1 : Series R α b) = 0 := by
  rw [← exp_zero, log_exp (map_zero _)]

omit [Algebra ℚ R] in
theorem commute_pos {f g : Series R α b} (h : Commute f g) :
    Commute f (pos g) := h.sub_right (Algebra.commutes (aug g) _).symm

theorem exp_add {f g : Series R α b} (h : Commute f g) :
    exp (f+g) = exp f * exp g := by
  refine trunc_ext fun n hn => ?_
  rewrite [map_mul, trunc_exp, trunc_exp, trunc_exp, map_add,
      exp_eq_nilpotent_exp_pos, exp_eq_nilpotent_exp_pos,
      exp_eq_nilpotent_exp_pos, map_add]
  exact IsNilpotent.exp_add_of_commute
    (commute_pos (commute_pos (h.symm.map (trunc hn))).symm)
    (nilpotent_pos _) (nilpotent_pos _)

@[simp] theorem inverse_exp (f : Series R α b) :
    Ring.inverse (exp f) = exp (-f) := by
  refine left_inv_eq_right_inv
    (Ring.inverse_mul_cancel _ (isUnit_of_aug_one (aug_exp f))) ?_
  rw [← exp_add (Commute.refl f).neg_right, add_neg_cancel, exp_zero]

theorem log_mul {f g : Series R α b} (hf : aug f = 1) (hg : aug g = 1)
    (h : Commute f g) :
    log (f*g) = log f + log g := by
  have hc := commute_log (commute_log h.symm).symm
  have he := exp_add hc
  rw [exp_log hf, exp_log hg] at he
  rw [← he, log_exp (by simp)]

@[simp] theorem log_inverse {f : Series R α b} (hf : aug f = 1) :
    log (Ring.inverse f) = -log f := by
  conv_lhs => rw [← exp_log hf, inverse_exp, log_exp (by simp)]

theorem exp_nsmul (n : ℕ) (f : Series R α b) :
    exp (n • f) = exp f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, exp_add ((Commute.refl f).smul_left _), ih, pow_succ]

theorem log_pow {f : Series R α b} (hf : aug f = 1) (n : ℕ) :
    log (f^n) = n • log f := by
  conv_lhs => rw [← exp_log hf, ← exp_nsmul, log_exp (by simp)]

@[simp] theorem exp_apply_singleton (f : Series R α b) (i : α) :
    exp f [i] = f [i] := by
  rw [exp, univariate_apply]
  simp [Finset.sum_range_succ, pos_eq]

@[simp] theorem log_apply_singleton (f : Series R α b) (i : α) :
    log f [i] = f [i] := by
  rw [log, univariate_apply]
  simp [Finset.sum_range_succ, pos_eq]

omit [Algebra ℚ R] in
theorem X_pow (i : α) (n : ℕ) :
    (X i : Series R α b)^n = W (List.replicate n i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ih, List.replicate_succ, W_cons]

omit [Algebra ℚ R] in
theorem univariate_smul_X_apply [DecidableEq α]
    (a : ℕ → R) (r : R) (i : α) (l : List α) :
    univariate a (r • X i : Series R α b) l =
      if List.replicate l.length i = l ∧ b.Allows l.length then
        a l.length * r^l.length
      else 0 := by
  rw [univariate_apply, pos_of_aug_zero (by simp), sum_apply,
      Finset.sum_eq_single_of_mem l.length (by simp)]
  · simp [smul_pow, X_pow]
  · intro j _ hj
    have : List.replicate j i ≠ l := by rintro rfl; simp at hj
    simp [smul_pow, X_pow, this]

omit [Algebra ℚ R] in
theorem univariate_intertwine {f g u : Series R α b}
    (h : u * f = g * u) (ha : aug f = aug g) (a : ℕ → R) :
    u * univariate a f = univariate a g * u := by
  have hp : SemiconjBy u (pos f) (pos g) := by
    rw [pos_eq, pos_eq, ha]
    exact SemiconjBy.sub_right h (Algebra.commutes (aug g) u).symm
  refine trunc_ext fun n hn => ?_
  rewrite [map_mul, map_mul, trunc_univariate, trunc_univariate,
      univariate_fin, univariate_fin, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← trunc_pos, ← trunc_pos,
      ((hp.map (trunc hn)).pow_right i).eq]

theorem exp_intertwine {f g u : Series R α b}
    (h : u * f = g * u) (ha : aug f = aug g) :
    u * exp f = exp g * u := univariate_intertwine h ha _

theorem log_intertwine {f g u : Series R α b}
    (h : u * f = g * u) (ha : aug f = aug g) :
    u * log f = log g * u := univariate_intertwine h ha _

end OAI.NumberTheory.Transcendence.Curves.Series
