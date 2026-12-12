module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympBasic

/-!
# Log comparison rules

Support lemmas for automatically chaining estimates modulo various logarithmic
error classes (`Cut`). The tactic is developed in separate files. Here we give

* Horn-style rules to derive inequalities between logs; e.g. from
  `x ≪[C] y` and `NZ x`, derive `NZ y` and a weak inequality modulo C.
  The rules can branch, notably at addition (use the larger summand).
* Lemmas to certify a contradiction by LP (positive linear combination of
  inequalities, including at least one strict inequality, summing to zero).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.PriceProof

open Filter Real

/-! ## Internal fact types -/

abbrev NN (x : Fam ℝ) : Prop := Ev (0 ≤ x)

abbrev NZ (x : Fam ℝ) : Prop := Ev (x ≠ 0)

/-- Weak inequality x ≤ 0 modulo C. -/
def Weak (C : Cut) (x : Fam ℝ) : Prop := C.OK x

/-- Strict inequality x < 0 modulo C. -/
def Strict (C : Cut) (x : Fam ℝ) : Prop := ¬ C.OK (-x)

/-- Equality x = 0 modulo bounded errors. -/
def Bdd (x : Fam ℝ) : Prop := Weak base x ∧ Weak base (-x)

private theorem bdd_zero {x : Fam ℝ} (h : Ev (x = 0)) : Bdd x :=
  ⟨base.of_nonpos (h.mono fun _ hi => hi.le),
    base.of_nonpos (h.mono fun _ hi => neg_nonpos.mpr hi.ge)⟩

private theorem bdd_sub {x y : Fam ℝ} (h : Ev (x = y)) : Bdd (x-y) :=
  bdd_zero (h.mono fun _ hi => sub_eq_zero.mpr hi)

/-! ## Comparison -/

section
variable (C : Cut) (x y : Fam ℝ)

theorem priceRule (h : x ≪[C] y) : NZ x → NZ y ∧ Weak C (log x - log y) :=
  h

theorem savingRule (h : x ≪≪[C] y) :
    NZ y ∧ (NZ x → Strict C (log x - log y)) :=
  ⟨h.ne, fun hx he => h.not_ok hx (Cut.congr (always (neg_sub ..)) he)⟩

theorem notPriceRule (h : ¬ x ≪[C] y) : y ≪≪[C] x :=
  h

theorem notSavingRule (h : ¬ x ≪≪[C] y) : y ≪[C] x :=
  not_saving.mp h

theorem comparableRule (h : x ≍[C] y) :
    x ≪[C] y ∧ y ≪[C] x :=
  h

theorem notComparableRule (h : ¬ x ≍[C] y) :
    y ≪≪[C] x ∨ x ≪≪[C] y :=
  not_and_or.mp h

theorem largeRule (h : Large x) :
    NN x ∧ NZ x ∧ Strict (subpower x) (-log x) ∧ Weak (power x) (log x) :=
  ⟨h.ge 0, (h.gt 0).mono fun _ hi => hi.ne',
    fun he => h.not_ok_log (Cut.congr (always (neg_neg _)) he),
    power_ok_log _⟩

theorem notLargeRule (h : ¬Large x) :
    NN x → x ≪[base] 1 := by
  intro hx
  by_contra hn
  apply h
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [hx, saving_base.mp (show 1 ≪≪[base] x from hn) (max c 1)
    (lt_max_of_lt_right one_pos)] with i hi hi'
  rw [abs_one, mul_one, abs_of_nonneg hi] at hi'
  exact (le_max_left ..).trans hi'.le

theorem gapRule (h : Gap x y) :
    Large x ∧ Large y ∧ power x ≤ subpower y :=
  ⟨h.left, h.right, h.le⟩

end

/-! ## Eventual comparisons -/

section
variable (x y : Fam ℝ)

theorem leRule (h : Ev (x ≤ y)) :
    NN x → NN y ∧ x ≪[base] y :=
  fun hx => ⟨(hx.and h).mono fun _ hi => hi.1.trans hi.2, price_of_nonneg hx h⟩

theorem ltRule (h : Ev (x < y)) :
    NN x → (NN y ∧ x ≪[base] y) ∧ NZ y :=
  fun hx => ⟨leRule _ _ (h.mono fun _ hi => hi.le) hx,
    (hx.and h).mono fun _ hi => (hi.1.trans_lt hi.2).ne'⟩

theorem notLeRule (h : ¬Ev (x ≤ y)) : Ev (y < x) :=
  (ev_not.mpr h).mono fun _ hi => lt_of_not_ge hi

theorem notLtRule (h : ¬Ev (x < y)) : Ev (y ≤ x) :=
  (ev_not.mpr h).mono fun _ hi => le_of_not_gt hi

theorem notEqRule (h : ¬Ev (x = y)) : Ev (x ≠ y) :=
  ev_not.mpr h

theorem notNeRule (h : ¬Ev (x ≠ y)) : Ev (x = y) :=
  not_not.mp (mt ev_not.mpr h)

theorem nzRule (h : Ev (x ≠ 0)) : NZ x := h

theorem eqRule (h : Ev (x = y)) :
    (NN x → NN y) ∧ (NN y → NN x) ∧
    (NZ x → NZ y) ∧ (NZ y → NZ x) ∧
    Bdd (log x - log y) :=
  ⟨fun hx => (h.and hx).mono fun _ hi => hi.2.trans hi.1.le,
    fun hy => (h.and hy).mono fun _ hi => hi.2.trans hi.1.ge,
    fun hx => (h.and hx).mono fun _ hi => hi.1.symm.trans_ne hi.2,
    fun hy => (h.and hy).mono fun _ hi => hi.1.trans_ne hi.2,
    bdd_sub (h.mono fun _ hi => congrArg _ hi)⟩

end

section

theorem notNotRule (p : Prop) (h : ¬¬p) : p := not_not.mp h

theorem liftRule (p : Prop) (h : p) : Ev p := (ev_const _).mpr h

theorem evNotRule (p : Fam Prop) (h : Ev (¬p)) : ¬Ev p :=
  ev_not.mp h

theorem notEvNotRule (p : Fam Prop) (h : ¬Ev (¬p)) : Ev p :=
  not_not.mp (mt ev_not.mpr h)

theorem evAndRule (p q : Fam Prop) (h : Ev (p ∧ q)) : Ev p ∧ Ev q :=
  ev_and.mp h

theorem notEvAndRule (p q : Fam Prop) (h : ¬Ev (p ∧ q)) : ¬(Ev p ∧ Ev q) :=
  mt ev_and.mpr h

theorem notAndRule (p q : Prop) (h : ¬(p ∧ q)) : ¬p ∨ ¬q :=
  not_and_or.mp h

end

/-! ## Constants, cast -/

theorem constRule (x : ℝ) : Bdd (log x) :=
  ⟨base.const _, base.const _⟩

theorem zeroRule :
    NN 0 ∧ (NZ 0 → False) :=
  ⟨always le_rfl, fun h => ev_not.mp h (always rfl)⟩

theorem oneRule :
    NN 1 ∧ NZ 1 :=
  ⟨always zero_le_one, always one_ne_zero⟩

theorem numRule (x : ℝ) (k : ℕ) (h : x = (k.succ : ℝ)) :
    NN x ∧ NZ x := by
  have h' : 0 < x := h ▸ Nat.cast_pos.mpr (Nat.succ_pos k)
  exact ⟨always h'.le, always h'.ne'⟩

theorem castRule (n : Fam ℕ) : NN ↑n :=
  always (Nat.cast_nonneg _)

theorem castNumRule (n k : ℕ) (h : n = k.succ) : NZ ↑n :=
  (numRule _ k (congrArg (Nat.cast : ℕ → ℝ) h)).2

/-! ## Unary operations -/

section
variable (x : Fam ℝ)

theorem absRule :
    NN |x| ∧
    (NZ x → NZ |x|) ∧ (NZ |x| → NZ x) ∧
    Bdd (log |x| - log x) :=
  ⟨always (abs_nonneg _),
    fun h => h.mono fun _ hi => abs_ne_zero.mpr hi,
    fun h => h.mono fun _ hi => abs_ne_zero.mp hi,
    bdd_sub (always (log_abs _))⟩

theorem normRule : Ev (‖x‖ = |x|) :=
  always (Real.norm_eq_abs _)

theorem negRule :
    (NZ x → NZ (-x)) ∧ (NZ (-x) → NZ x) ∧
    Bdd (log (-x) - log x) :=
  ⟨fun h => h.mono fun _ hi => neg_ne_zero.mpr hi,
    fun h => h.mono fun _ hi => neg_ne_zero.mp hi,
    bdd_sub (always (log_neg_eq_log _))⟩

theorem invRule :
    (NN x → NN x⁻¹) ∧ (NN x⁻¹ → NN x) ∧
    (NZ x → NZ x⁻¹) ∧ (NZ x⁻¹ → NZ x) ∧
    Bdd (log x⁻¹ - (-log x)) :=
  ⟨fun h => h.mono fun _ hi => inv_nonneg.mpr hi,
    fun h => h.mono fun _ hi => inv_nonneg.mp hi,
    fun h => h.mono fun _ hi => inv_ne_zero hi,
    fun h => h.mono fun _ hi => (inv_eq_zero.not).mp hi,
    bdd_sub (always (log_inv _))⟩

theorem sqrtRule :
    NN √x ∧
    (NN x → NZ x → NZ √x) ∧ (NZ √x → NN x ∧ NZ x) ∧
    (NN x → Bdd (2*log √x - log x)) := by
  refine ⟨always (sqrt_nonneg _),
    fun hx hn => (hx.and hn).mono fun _ hi => (sqrt_ne_zero hi.1).mpr hi.2, ?_, ?_⟩
  · intro h
    have h' : Ev (0 < x) := h.mono fun _ hi => lt_of_not_ge (mt sqrt_eq_zero_of_nonpos hi)
    exact ⟨h'.mono fun _ hi => hi.le, h'.mono fun _ hi => hi.ne'⟩
  · intro h
    apply bdd_sub
    filter_upwards [h] with i hi
    rw [log_sqrt hi]; ring

theorem expRule : NN (exp x) ∧ NZ (exp x) :=
  ⟨always (exp_pos _).le, always (exp_pos _).ne'⟩

end

/-! ## Multiplication and powers -/

section
variable (x y : Fam ℝ)

theorem mulRule :
    (NN x → NN y → NN (x*y)) ∧
    (NZ x → NZ y → NZ (x*y)) ∧
    (NZ (x*y) → NZ x ∧ NZ y ∧ Bdd (log (x*y) - (log x + log y))) :=
  ⟨fun hx hy => (hx.and hy).mono fun _ hi => mul_nonneg hi.1 hi.2,
    fun hx hy => (hx.and hy).mono fun _ hi => mul_ne_zero hi.1 hi.2,
    fun h =>
      have hx : NZ x := h.mono fun _ hi => left_ne_zero_of_mul hi
      have hy : NZ y := h.mono fun _ hi => right_ne_zero_of_mul hi
      ⟨hx, hy, bdd_sub ((hx.and hy).mono fun _ hi => log_mul hi.1 hi.2)⟩⟩

theorem divRule :
    (NN x → NN y → NN (x/y)) ∧
    (NZ x → NZ y → NZ (x/y)) ∧
    (NZ (x/y) → NZ x ∧ NZ y ∧ Bdd (log (x/y) - (log x - log y))) :=
  ⟨fun hx hy => (hx.and hy).mono fun _ hi => div_nonneg hi.1 hi.2,
    fun hx hy => (hx.and hy).mono fun _ hi => div_ne_zero hi.1 hi.2,
    fun h =>
      have hx : NZ x := h.mono fun _ hi => (div_ne_zero_iff.mp hi).1
      have hy : NZ y := h.mono fun _ hi => (div_ne_zero_iff.mp hi).2
      ⟨hx, hy, bdd_sub ((hx.and hy).mono fun _ hi => log_div hi.1 hi.2)⟩⟩

theorem powRule (n : Fam ℕ) :
    (NN x → NN (x^n)) ∧ (NZ x → NZ (x^n)) ∧
    (NZ ↑n → NZ (x^n) → NZ x) ∧
    Bdd (log (x^n) - n * log x) :=
  ⟨fun h => h.mono fun _ hi => pow_nonneg hi _,
    fun h => h.mono fun _ hi => pow_ne_zero _ hi,
    fun hn hx => (hn.and hx).mono fun _ hi =>
      (pow_ne_zero_iff (Nat.cast_ne_zero.mp hi.1)).mp hi.2,
    bdd_sub (always (log_pow ..))⟩

theorem evenPowRule (n k : ℕ) (h : n = k+k) : NN (x^n) :=
  always ((show Even n from ⟨k, h⟩).pow_nonneg _)

private theorem log_rpow_nn {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    log (a^b) = b * log a := by
  rcases eq_or_lt_of_le ha with rfl|ha
  · by_cases hb : b = 0
    · simp [hb]
    · rw [zero_rpow hb, log_zero, mul_zero]
  · exact log_rpow ha b

theorem rpowRule :
    (NZ y → NZ (x^y) → NZ x) ∧
    (NN x → NN (x^y) ∧ (NZ x → NZ (x^y)) ∧ Bdd (log (x^y) - y * log x)) := by
  constructor
  · intro hy h
    filter_upwards [hy, h] with i hi hj he
    rw [he, zero_rpow hi] at hj
    exact hj rfl
  · intro hx
    exact ⟨hx.mono fun _ hi => rpow_nonneg hi _,
      fun h => (hx.and h).mono fun _ hi =>
        (rpow_pos_of_pos (hi.1.lt_of_ne hi.2.symm) _).ne',
      bdd_sub (hx.mono fun _ hi => log_rpow_nn hi _)⟩

theorem rpowDivRule (a b : Fam ℝ) :
    NN x → NZ b → Bdd (b * log (x^(a/b)) - a * log x) := by
  intro hx hb
  apply bdd_sub
  filter_upwards [hx, hb] with i hi hj
  rw [log_rpow_nn hi, ← mul_assoc, mul_div_cancel₀ _ hj]

end

/-! ## Nonsmooth operations -/

section
variable (x y : Fam ℝ)

theorem addRule :
    NN x → NN y →
    NN (x+y) ∧ x ≪[base] x+y ∧ y ≪[base] x+y :=
  fun hx hy =>
    ⟨(hx.and hy).mono fun _ hi => add_nonneg hi.1 hi.2,
      price_of_nonneg hx (hy.mono fun _ hi => le_add_of_nonneg_right hi),
      price_of_nonneg hy (hx.mono fun _ hi => le_add_of_nonneg_left hi)⟩

private theorem triangle (z : Fam ℝ) (h : Ev (|z| ≤ |x| + |y|)) :
    z ≪[base] x ∨ z ≪[base] y := by
  rcases ev_or.mp (always (le_total |y| |x|)) with h'|h'
  · exact .inl (price_base.mpr ⟨2, zero_lt_two, (h.and h').mono fun _ hi =>
      hi.1.trans (by rw [two_mul]; exact add_le_add le_rfl hi.2)⟩)
  · exact .inr (price_base.mpr ⟨2, zero_lt_two, (h.and h').mono fun _ hi =>
      hi.1.trans (by rw [two_mul]; exact add_le_add hi.2 le_rfl)⟩)

theorem triangleAddRule (_h : NZ (x+y)) :
    x+y ≪[base] x ∨ x+y ≪[base] y :=
  triangle _ _ _ (always (abs_add_le ..))

theorem triangleSubRule (_h : NZ (x-y)) :
    x-y ≪[base] x ∨ x-y ≪[base] y :=
  triangle _ _ _ (always (abs_sub ..))

theorem maxRule :
    Ev (x ≤ max x y) ∧ Ev (y ≤ max x y) ∧
    (Ev (max x y = x) ∨ Ev (max x y = y)) :=
  ⟨always (le_max_left ..), always (le_max_right ..),
    ev_or.mp (always (max_choice ..))⟩

theorem minRule :
    (NN x → NN y → NN (min x y)) ∧
    Ev (min x y ≤ x) ∧ Ev (min x y ≤ y) ∧
    (Ev (min x y = x) ∨ Ev (min x y = y)) :=
  ⟨fun hx hy => (hx.and hy).mono fun _ hi => le_min hi.1 hi.2,
    always (min_le_left ..), always (min_le_right ..),
    ev_or.mp (always (min_choice ..))⟩

end

/-! ## LP certificates -/

def plus (x y : Fam ℝ) : Fam ℝ := x+y

def scale (a : ℝ) (x : Fam ℝ) : Fam ℝ := a*x

def minus (x : Fam ℝ) : Fam ℝ := -x

theorem cutRefl (C : Cut) : C ≤ C := le_rfl

theorem cutTrans (A B C : Cut) : A ≤ B → B ≤ C → A ≤ C := le_trans

theorem weaken (C D : Cut) (x : Fam ℝ) (le : C ≤ D)
    (h : Weak C x) : Weak D x :=
  le _ h

theorem weakOfStrict (C D : Cut) (x : Fam ℝ)
    (h : Strict C x) : Weak D x :=
  D.of_nonpos ((Cut.not_ok_pos h).mono fun _ hi => neg_nonneg.mp hi.le)

theorem weakOfBdd (C : Cut) (x : Fam ℝ)
    (h : Bdd x) : Weak C x :=
  weaken _ _ _ (base_le C) h.1

theorem weakNegOfBdd (C : Cut) (x : Fam ℝ)
    (h : Bdd x) : Weak C (minus x) :=
  weaken _ _ _ (base_le C) h.2

theorem plusWeak (C : Cut) (x y : Fam ℝ)
    (hx : Weak C x) (hy : Weak C y) : Weak C (plus x y) :=
  C.add hx hy

theorem plusStrict (C : Cut) (x y : Fam ℝ)
    (hx : Strict C x) (hy : Weak C y) : Strict C (plus x y) :=
  fun h => hx (Cut.congr (always (by intro; dsimp [plus]; abel)) (C.add h hy))

theorem scaleWeak (C : Cut) (a : ℝ) (x : Fam ℝ)
    (ha : 0 ≤ a) (hx : Weak C x) : Weak C (scale a x) :=
  Cut.mul_nonneg ha hx

theorem scaleStrict (C : Cut) (a : ℝ) (x : Fam ℝ)
    (ha : 0 < a) (hx : Strict C x) : Strict C (scale a x) := by
  intro h
  apply hx
  apply Cut.congr _ (Cut.mul_nonneg (inv_pos.mpr ha).le h)
  apply always
  intro
  dsimp [scale]
  rw [mul_neg, inv_mul_cancel_left₀ ha.ne']

def coefficient (k : ℕ) : ℝ := (k.succ : ℝ)

theorem coefficientPos (k : ℕ) : 0 < coefficient k :=
  Nat.cast_pos.mpr (Nat.succ_pos k)

theorem nonnegOfPos (x : ℝ) : 0 < x → 0 ≤ x :=
  le_of_lt

theorem diffNonneg (x y : ℝ) : x ≤ y → 0 ≤ y-x :=
  sub_nonneg.mpr

theorem diffPos (x y : ℝ) : x < y → 0 < y-x :=
  sub_pos.mpr

open Lean.Grind.CommRing

/-- Close when a strict row normalizes to zero, using Lean grind's
proof-by-reflection ring normalizer. -/
theorem impossible (C : Cut) (ctx : Fam (Context ℝ)) (e : Expr)
    (hz : e.toPoly_k = .num 0)
    (h : Strict C (e.denote ctx)) : False := by
  have z : e.toPoly = .num 0 := (Expr.toPoly_k_eq_toPoly _).symm.trans hz
  apply h
  apply Cut.congr _ (C.const 0)
  apply always
  intro
  change 0 = -e.denote ctx
  rw [← e.denote_toPoly, z]
  change (0 : ℝ) = -(Int.cast 0)
  simp

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.PriceProof
