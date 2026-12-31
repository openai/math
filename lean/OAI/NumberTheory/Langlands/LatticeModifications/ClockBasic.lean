module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockDefs

/-!
# Shifts of clocks and reference volumes

Elementary clock identities. All shifts are additive (log-time).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {Leg : Type}

namespace Fold

variable (f : Fold Leg) (k : Leg → ℤ) (p : ℕ)

@[simp] lemma order_addTurns : (f.addTurns k).order = f.order := rfl

@[simp] lemma turn_addTurns : (f.addTurns k).turn = f.turn + k := rfl

@[simp] lemma addTurns_zero : f.addTurns 0 = f := by
  apply Fold.ext
  · rw [turn_addTurns, add_zero]
  · rfl

lemma lag_addTurns :
    (f.addTurns k).lag p = f.lag p + fun i ↦ (k i : ℝ) * Real.log p := by
  funext i
  simp only [lag, turn_addTurns, Pi.add_apply, Int.cast_add, add_mul]

lemma lag_eq_zero (h : f.turn = 0) : f.lag p = 0 := by
  funext i
  simp only [lag, h, Pi.zero_apply, Int.cast_zero, zero_mul]

lemma Wall.symm {f g : Fold Leg} (h : f.Wall g) : g.Wall f := by
  obtain ⟨h, l, i, j, r, hf, hg, hn⟩ := h
  exact ⟨h.symm, l, j, i, r, hg, hf, by rw [← h]; exact Ne.symm hn⟩

end Fold

namespace ClockData

variable (c : ClockData Leg) (p : ℕ) (f : Fold Leg)
variable (t : c.Color) (r s : Leg → ℝ)

section Extend

@[simp] lemma extend_inl {G : Type*} [Zero G] (a : Leg → G) (i : Leg) :
    c.extend a (.inl i) = a i := rfl

@[simp] lemma extend_inr {G : Type*} [Zero G] (a : Leg → G) (i : c.Aux) :
    c.extend a (.inr i) = 0 := rfl

@[simp] lemma extend_zero {G : Type*} [Zero G] :
    c.extend (0 : Leg → G) = 0 := by
  funext i; cases i <;> rfl

lemma extend_add {G : Type*} [AddZeroClass G] (a b : Leg → G) :
    c.extend (a + b) = c.extend a + c.extend b := by
  funext i
  cases i
  · rfl
  · simp only [extend_inr, Pi.add_apply, add_zero]

lemma extend_neg {G : Type*} [AddGroup G] (a : Leg → G) :
    c.extend (-a) = -c.extend a := by
  funext i
  cases i
  · rfl
  · simp only [extend_inr, Pi.neg_apply, neg_zero]

lemma extend_lag (i : c.Panel) :
    c.extend (f.lag p) i = ((c.extend f.turn i : ℤ) : ℝ) * Real.log p := by
  cases i
  · rfl
  · simp only [extend_inr, Int.cast_zero, zero_mul]

end Extend

lemma shift_apply (j : c.Jump) :
    c.shift r t j = t j + c.extend r j.1 := rfl

@[simp] lemma time_shift (i : c.Panel) (j) :
    c.time (c.shift r t) i j = c.time t i j + c.extend r i := rfl

@[simp] lemma shift_zero : c.shift 0 t = t := by
  funext j
  rw [shift_apply, extend_zero, Pi.zero_apply, add_zero]

lemma shift_shift : c.shift s (c.shift r t) = c.shift (r + s) t := by
  funext j
  simp only [shift_apply, extend_add, Pi.add_apply, add_assoc]

lemma shift_comm : c.shift r (c.shift s t) = c.shift s (c.shift r t) := by
  rw [shift_shift, shift_shift, add_comm]

@[simp] lemma shift_neg_shift : c.shift (-r) (c.shift r t) = t := by
  rw [shift_shift, add_neg_cancel, shift_zero]

@[simp] lemma shift_shift_neg : c.shift r (c.shift (-r) t) = t := by
  rw [shift_shift, neg_add_cancel, shift_zero]

lemma fold_apply (j : c.Jump) :
    c.fold p f t j = t j - c.extend (f.lag p) j.1 := by
  rw [fold, shift_apply, extend_neg, Pi.neg_apply, sub_eq_add_neg]

@[simp] lemma time_fold (i : c.Panel) (j) :
    c.time (c.fold p f t) i j = c.time t i j - c.extend (f.lag p) i :=
  c.fold_apply p f t ⟨i, j⟩

@[simp] lemma shift_fold : c.shift (f.lag p) (c.fold p f t) = t :=
  c.shift_shift_neg _ _

@[simp] lemma fold_shift : c.fold p f (c.shift (f.lag p) t) = t :=
  c.shift_neg_shift _ _

lemma fold_shift_eq_shift :
    c.fold p f (c.shift r t) = c.shift (r - f.lag p) t :=
  (c.shift_shift _ _ _).trans (by rw [sub_eq_add_neg])

lemma fold_shift_comm :
    c.fold p f (c.shift r t) = c.shift r (c.fold p f t) :=
  c.shift_comm _ _ _

lemma fold_of_turn_zero (h : f.turn = 0) :
    c.fold p f t = t := by rw [fold, f.lag_eq_zero p h, neg_zero, shift_zero]

lemma fold_addTurns_shift (k : Leg → ℤ) :
    c.fold p (f.addTurns k) (c.shift (fun i ↦ (k i : ℝ) * Real.log p) t) = c.fold p f t := by
  rw [fold_shift_eq_shift, Fold.lag_addTurns, fold]
  congr 1
  abel

lemma len_pos (j : c.Jump) : 0 < c.len t j := Real.exp_pos _

lemma len_shift (j : c.Jump) :
    c.len (c.shift r t) j = c.len t j * Real.exp (c.extend r j.1) :=
  Real.exp_add _ _

lemma speed_pos (i : c.Panel) : 0 < c.speed t i := inv_pos.2 (c.len_pos t _)

lemma speed_shift (i : c.Panel) :
    c.speed (c.shift r t) i = c.speed t i / Real.exp (c.extend r i) := by
  simp only [speed, len_shift, mul_inv, onset, div_eq_mul_inv]

variable {p}

lemma exp_lag (hp : 0 < p) (i : c.Panel) :
    Real.exp (c.extend (f.lag p) i) = (p : ℝ) ^ (c.extend f.turn i) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [extend_lag, ← Real.log_zpow, Real.exp_log (zpow_pos hp' _)]

lemma len_fold (hp : 0 < p) (j : c.Jump) :
    c.len (c.fold p f t) j = c.len t j / (p : ℝ) ^ (c.extend f.turn j.1) := by
  rw [fold, len_shift, extend_neg, Pi.neg_apply, Real.exp_neg, c.exp_lag f hp, div_eq_mul_inv]

lemma speed_fold (hp : 0 < p) :
    c.speed (c.fold p f t) = c.foldSpeed p f (c.speed t) := by
  funext i
  rw [fold, speed_shift, extend_neg, Pi.neg_apply, Real.exp_neg, c.exp_lag f hp, div_inv_eq_mul]
  rfl

section Polar
variable {C : Type*} [Fintype C] (cols : C → c.Color)

lemma polar_apply (x : C → ℝ) (j : c.Jump) :
    c.polar cols x j = ∑ a, x a * c.len (cols a) j := rfl

lemma polar_shift (x : C → ℝ) (j : c.Jump) :
    c.polar (fun a ↦ c.shift r (cols a)) x j =
      c.polar cols x j * Real.exp (c.extend r j.1) := by
  simp only [polar_apply, len_shift, Finset.sum_mul, mul_assoc]

lemma polar_fold (hp : 0 < p) (x : C → ℝ) (j : c.Jump) :
    c.polar (fun a ↦ c.fold p f (cols a)) x j =
      c.polar cols x j / (p : ℝ) ^ (c.extend f.turn j.1) := by
  simp only [polar_apply, len_fold (p := p) _ _ _ hp, div_eq_mul_inv,
    Finset.sum_mul, mul_assoc]

end Polar

section Volume

variable [Fintype Leg]

lemma vol_pos : 0 < c.vol r := by
  exact Finset.prod_pos fun _ _ ↦ pow_pos (Real.exp_pos _) _

@[simp] lemma vol_zero : c.vol 0 = 1 := by
  simp only [vol, Pi.zero_apply, Real.exp_zero, one_pow, Finset.prod_const_one]

lemma vol_add : c.vol (r + s) = c.vol r * c.vol s := by
  simp only [vol, Pi.add_apply, Real.exp_add, mul_pow, Finset.prod_mul_distrib]

lemma vol_sub : c.vol (r - s) = c.vol r / c.vol s := by
  apply (eq_div_iff (c.vol_pos s).ne').2
  rw [← vol_add, sub_add_cancel]

lemma vol_exp_sum :
    c.vol r = Real.exp (∑ i : Leg, (c.dim (.inl i) : ℝ) * r i) := by
  simp only [Real.exp_sum, Real.exp_nat_mul, vol]

lemma vol_prod_panel :
    c.vol r = ∏ i : c.Panel, Real.exp (c.extend r i) ^ c.dim i := by
  simp only [vol, Fintype.prod_sum_type, extend_inl, extend_inr, Real.exp_zero, one_pow,
    Finset.prod_const_one, mul_one]

lemma kappa_pos {w : c.Panel → ℝ} (hw : ∀ i, 0 < w i) : 0 < c.kappa r w :=
  div_pos (Finset.prod_pos fun i _ ↦ pow_pos (inv_pos.2 (hw i)) _)
    (mul_pos (Nat.cast_pos.mpr c.totalDim.factorial_pos) (c.vol_pos _))

lemma kappa_add (w : c.Panel → ℝ) :
    c.kappa (r + s) w = c.kappa r w / c.vol s := by
  simp only [kappa, vol_add, div_eq_mul_inv, mul_inv, mul_assoc]

lemma kappa_shift (w : c.Panel → ℝ) :
    c.kappa (r + s) (fun i ↦ w i / Real.exp (c.extend s i)) = c.kappa r w := by
  rw [kappa, kappa]
  simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow, Finset.prod_mul_distrib,
    ← c.vol_prod_panel s, c.vol_add]
  have := c.vol_pos s
  field_simp

lemma kappa_fold (hp : 0 < p) (w : c.Panel → ℝ) :
    c.kappa (r - f.lag p) (c.foldSpeed p f w) = c.kappa r w := by
  have : c.foldSpeed p f w = fun i ↦ w i / Real.exp (c.extend (-f.lag p) i) := by
    funext i
    rw [foldSpeed, extend_neg, Pi.neg_apply, Real.exp_neg, c.exp_lag f hp, div_inv_eq_mul]
  rw [this, sub_eq_add_neg, kappa_shift]

end Volume

variable {c f r t}

lemma RatLen.speed (h : c.RatLen t) (i : c.Panel) :
    ∃ q : ℚ, (q : ℝ) = c.speed t i := by
  obtain ⟨q, hq⟩ := h (c.onset i)
  exact ⟨q⁻¹, by rw [Rat.cast_inv, hq, ClockData.speed]⟩

lemma RatLen.shift (h : c.RatLen t) (hr : ∀ i, ∃ q : ℚ, (q : ℝ) = Real.exp (r i)) :
    c.RatLen (c.shift r t) := by
  have hr' (i : c.Panel) : ∃ q : ℚ, (q : ℝ) = Real.exp (c.extend r i) := by
    cases i with
    | inl i => exact hr i
    | inr i => exact ⟨1, by rw [Rat.cast_one, extend_inr, Real.exp_zero]⟩
  intro j
  obtain ⟨q, hq⟩ := h j
  obtain ⟨q', hq'⟩ := hr' j.1
  exact ⟨q * q', by rw [Rat.cast_mul, hq, hq', len_shift]⟩

lemma RatLen.shift_lag (h : c.RatLen t) (hp : 0 < p) (f : Fold Leg) :
    c.RatLen (c.shift (f.lag p) t) := by
  apply h.shift
  intro i
  exact ⟨(p : ℚ) ^ (f.turn i), by
    rw [Rat.cast_zpow, Rat.cast_natCast]
    exact (c.exp_lag f hp (.inl i)).symm⟩

lemma RatLen.fold (h : c.RatLen t) (hp : 0 < p) (f : Fold Leg) :
    c.RatLen (c.fold p f t) := by
  intro j
  obtain ⟨q, hq⟩ := h j
  exact ⟨q / (p : ℚ) ^ (c.extend f.turn j.1), by
    rw [Rat.cast_div, hq, Rat.cast_zpow, Rat.cast_natCast, c.len_fold f t hp]⟩

lemma Basic.shift (h : c.Basic t) (r : Leg → ℝ) : c.Basic (c.shift r t) where
  mono i := by
    intro j k hjk
    simp only [time_shift]
    exact add_lt_add_left (h.mono i hjk) _
  band_lt i j k := by rw [time_shift, time_shift, add_sub_add_right_eq_sub]; exact h.band_lt i j k
  aux i := by rw [time_shift, time_shift, add_sub_add_right_eq_sub]; exact h.aux i

@[simp] lemma basic_shift_iff : c.Basic (c.shift r t) ↔ c.Basic t := by
  constructor
  · intro h; simpa only [shift_neg_shift] using h.shift (-r)
  · exact fun h ↦ h.shift _

@[simp] lemma basic_fold_iff : c.Basic (c.fold p f t) ↔ c.Basic t :=
  basic_shift_iff

lemma Chamber.basic (h : c.Chamber p f t) : c.Basic t :=
  basic_fold_iff.1 h.strict.basic

lemma Before.shift {i i'} (h : c.Before t i i') (hr : r i ≤ r i') :
    c.Before (c.shift r t) i i' := by
  intro j k
  exact add_lt_add_of_lt_of_le (h j k) hr

lemma Strict.shift {l} (h : c.Strict l t) (hr : l.Pairwise fun i i' ↦ r i ≤ r i') :
    c.Strict l (c.shift r t) :=
  ⟨h.basic.shift _, (h.pairwise.and hr).imp (fun h' ↦ h'.1.shift h'.2)⟩

lemma Spread.mono {a b : ℝ} (h : c.Spread a t) (hab : a ≤ b) : c.Spread b t :=
  fun _ _ _ _ ↦ (h _ _ _ _).trans_le hab

lemma Chamber.native (h : c.Chamber p f t) (hp : 0 < p) :
    c.Native p f.order (c.foldSpeed p f (c.speed t)) := by
  rw [← c.speed_fold f t hp]
  set u := c.fold p f t
  refine ⟨c.speed_pos _, h.strict.pairwise.imp ?_, ?_⟩
  · intro i i' hb
    rw [speed, speed, len, len, ← Real.exp_neg, ← Real.exp_neg, Real.exp_lt_exp, neg_lt_neg_iff]
    exact hb _ _
  · intro i i'
    have hs :
        u (c.onset (.inl i)) - u (c.onset (.inl i')) < Real.log p := h.spread i _ i' _
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    rw [speed, speed, len, len, ← Real.exp_neg, ← Real.exp_neg,
      ← Real.exp_log hp', ← Real.exp_add, Real.exp_lt_exp]
    linarith

end ClockData

end OAI.NumberTheory.Langlands.LatticeModifications
