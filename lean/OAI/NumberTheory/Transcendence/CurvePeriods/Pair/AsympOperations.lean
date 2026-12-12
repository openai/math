module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympBasic

/-!
# Operations on asymptotic estimates

Operations on estimates involving `Price` / `Saving` / `Comparable`. Includes
lemmas for summing growing families of estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra

open Filter Finset
open scoped Topology

variable {C D : Cut} {x y z x' y' : Fam ℝ}

/-! ## Transitivity -/

theorem Price.trans_saving (h : x ≪[C] y) (h' : y ≪≪[C] z) : x ≪≪[C] z :=
  fun hn => h' (hn.trans h)

theorem Saving.trans_price (h : x ≪≪[C] y) (h' : y ≪[C] z) : x ≪≪[C] z :=
  fun hn => h (h'.trans hn)

theorem Saving.trans (h : x ≪≪[C] y) (h' : y ≪≪[C] z) : x ≪≪[C] z :=
  h.price.trans_saving h'

theorem Comparable.refl (x : Fam ℝ) : x ≍[C] x :=
  ⟨.refl _, .refl _⟩

theorem Comparable.symm (h : x ≍[C] y) : y ≍[C] x := ⟨h.2,h.1⟩

theorem Comparable.trans (h : x ≍[C] y) (h' : y ≍[C] z) : x ≍[C] z :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem Comparable.mono (h : x ≍[C] y) (h' : C ≤ D) : x ≍[D] y :=
  ⟨h.1.mono h',h.2.mono h'⟩

theorem Price.of_base (h : x ≪[base] y) : x ≪[C] y :=
  h.mono (base_le C)

theorem Saving.base (h : x ≪≪[C] y) : x ≪≪[base] y :=
  h.mono (base_le C)

theorem Price.ne (h : x ≪[C] y) (hx : Ev (x ≠ 0)) : Ev (y ≠ 0) :=
  (h hx).1

-- For `calc`.
scoped instance : Trans (Price C) (Price C) (Price C) := ⟨Price.trans⟩
scoped instance : Trans (Price C) (Saving C) (Saving C) := ⟨Price.trans_saving⟩
scoped instance : Trans (Saving C) (Price C) (Saving C) := ⟨Saving.trans_price⟩
scoped instance : Trans (Saving C) (Saving C) (Saving C) := ⟨Saving.trans⟩
scoped instance : Trans (Comparable C) (Price C) (Price C) := ⟨fun h => Price.trans h.1⟩
scoped instance : Trans (Price C) (Comparable C) (Price C) := ⟨fun h h' => h.trans h'.1⟩
scoped instance : Trans (Comparable C) (Saving C) (Saving C) := ⟨fun h => Price.trans_saving h.1⟩
scoped instance : Trans (Saving C) (Comparable C) (Saving C) := ⟨fun h h' => h.trans_price h'.1⟩
scoped instance : Trans (Comparable C) (Comparable C) (Comparable C) := ⟨Comparable.trans⟩

/-! ## Congruence -/

theorem Comparable.of_abs_eq (h : Ev (|x| = |y|)) : x ≍[C] y :=
  ⟨price_of_abs_le (h.mono fun _ => le_of_eq), price_of_abs_le (h.mono fun _ => ge_of_eq)⟩

theorem Comparable.of_eq (h : Ev (x = y)) : x ≍[C] y :=
  .of_abs_eq (h.mono fun _ => congrArg _)

theorem Price.of_eq (h : Ev (x = y)) : x ≪[C] y :=
  (Comparable.of_eq h).1

theorem Price.of_le (hx : Ev (0 ≤ x)) (h : Ev (x ≤ y)) : x ≪[C] y := price_of_nonneg hx h

theorem Price.of_abs_le (h : Ev (|x| ≤ y)) : x ≪[C] y :=
  price_of_abs_le (h.mono fun _ hi => hi.trans (le_abs_self _))

theorem Price.congr_left (h : x ≪[C] y) (e : Ev (x = x')) : x' ≪[C] y :=
  (Comparable.of_eq e).2.trans h

theorem Price.congr_right (h : x ≪[C] y) (e : Ev (y = y')) : x ≪[C] y' :=
  h.trans (.of_eq e)

theorem Price.congr (h : x ≪[C] y) (e : Ev (x = x')) (e' : Ev (y = y')) : x' ≪[C] y' :=
  (h.congr_left e).congr_right e'

theorem Saving.congr_left (h : x ≪≪[C] y) (e : Ev (x = x')) : x' ≪≪[C] y :=
  (Comparable.of_eq e).2.trans_saving h

theorem Saving.congr_right (h : x ≪≪[C] y) (e : Ev (y = y')) : x ≪≪[C] y' :=
  h.trans_price (.of_eq e)

theorem Saving.congr (h : x ≪≪[C] y) (e : Ev (x = x')) (e' : Ev (y = y')) : x' ≪≪[C] y' :=
  (h.congr_left e).congr_right e'

theorem comparable_abs (x : Fam ℝ) : |x| ≍[C] x :=
  .of_abs_eq (always (abs_abs _))

theorem comparable_neg (x : Fam ℝ) : -x ≍[C] x :=
  .of_abs_eq (always (abs_neg _))

theorem Price.neg (h : x ≪[C] y) : -x ≪[C] y :=
  (comparable_neg x).1.trans h

theorem Price.abs (h : x ≪[C] y) : |x| ≪[C] y :=
  (comparable_abs x).1.trans h

theorem Saving.neg (h : x ≪≪[C] y) : -x ≪≪[C] y :=
  (comparable_neg x).1.trans_saving h

theorem Saving.abs (h : x ≪≪[C] y) : |x| ≪≪[C] y :=
  (comparable_abs x).1.trans_saving h

theorem price_abs_left : |x| ≪[C] y ↔ x ≪[C] y := by simp [Price]
theorem price_abs_right : x ≪[C] |y| ↔ x ≪[C] y := by simp [Price]
theorem saving_abs_left : |x| ≪≪[C] y ↔ x ≪≪[C] y := by simp [Saving, Price]
theorem saving_abs_right : x ≪≪[C] |y| ↔ x ≪≪[C] y := by simp [Saving, Price]

theorem Price.zero : 0 ≪[C] x :=
  price_zero (always rfl)

theorem saving_zero (hx : Ev (x = 0)) (hy : Ev (y ≠ 0)) : x ≪≪[C] y :=
  fun hn => ev_not.mp (hn.ne hy) hx

theorem Saving.zero (hx : Ev (x ≠ 0)) : 0 ≪≪[C] x :=
  saving_zero (always rfl) hx

theorem price_const (a : ℝ) {b : ℝ} (hb : b ≠ 0) : a ≪[C] b :=
  fun _ => ⟨always hb, C.const _⟩

theorem Price.const (a : ℝ) : a ≪[C] 1 := price_const a one_ne_zero

/-! ## Addition -/

theorem price_two_cases {a : ℝ} (ha : 0 < a)
    (h : Ev (|x| ≤ a * |y| ∨ |x| ≤ a * |z|)) :
    x ≪[C] y ∨ x ≪[C] z :=
  (ev_or.mp h).imp (fun h => (price_base.mpr ⟨_,ha,h⟩).of_base)
    (fun h => (price_base.mpr ⟨_,ha,h⟩).of_base)

theorem price_add_cases (C : Cut) (x y : Fam ℝ) :
    x + y ≪[C] x ∨ x + y ≪[C] y := by
  refine price_two_cases zero_lt_two (always ?_)
  intro i
  rcases le_total |x| |y| with h|h
  · right; linarith [abs_add_le x y]
  · left; linarith [abs_add_le x y]

theorem Price.add (h : x ≪[C] z) (h' : y ≪[C] z) : x + y ≪[C] z :=
  (price_add_cases C x y).elim (·.trans h) (·.trans h')

theorem Saving.add (h : x ≪≪[C] z) (h' : y ≪≪[C] z) : x + y ≪≪[C] z :=
  (price_add_cases C x y).elim (·.trans_saving h) (·.trans_saving h')

theorem Price.sub (h : x ≪[C] z) (h' : y ≪[C] z) : x - y ≪[C] z := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Saving.sub (h : x ≪≪[C] z) (h' : y ≪≪[C] z) : x - y ≪≪[C] z := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Saving.add_comparable (h : x ≪≪[C] y) : x + y ≍[C] y := by
  refine ⟨h.price.add (.refl _), ?_⟩
  by_contra hn
  have h' : x + y ≪≪[C] y := hn
  exact (h'.sub h).congr_left (always (add_sub_cancel_left ..)) (.refl _)

/-! ## Multiplication -/

theorem ev_mul_ne_zero : Ev (x*y ≠ 0) ↔ Ev (x ≠ 0) ∧ Ev (y ≠ 0) := by
  rw [← ev_and]; simp

theorem Price.mul (h : x ≪[C] y) (h' : x' ≪[C] y') : x*x' ≪[C] y*y' := by
  intro hxx
  obtain ⟨hx,hx'⟩ := ev_mul_ne_zero.mp hxx
  obtain ⟨hy,h₁⟩ := h hx
  obtain ⟨hy',h₂⟩ := h' hx'
  refine ⟨ev_mul_ne_zero.mpr ⟨hy,hy'⟩, Cut.congr ?_ (C.add h₁ h₂)⟩
  filter_upwards [hx, hx', hy, hy'] with i hx hx' hy hy'
  rw [Real.log_mul hx hx', Real.log_mul hy hy']
  abel

theorem Comparable.mul (h : x ≍[C] y) (h' : x' ≍[C] y') : x*x' ≍[C] y*y' :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem Price.const_mul (h : x ≪[C] y) (a : ℝ) : a*x ≪[C] y := by
  simpa only [one_mul] using (Price.const a).mul h

theorem price_mul_iff_right (hz : Ev (z ≠ 0)) : x*z ≪[C] y*z ↔ x ≪[C] y := by
  refine ⟨fun h => ?_, fun h => h.mul (.refl _)⟩
  have cancel (w : Fam ℝ) : Ev (w*z*z⁻¹ = w) :=
    hz.mono fun _ hi => mul_inv_cancel_right₀ hi _
  exact (h.mul (.refl z⁻¹)).congr (cancel _) (cancel _)

theorem price_mul_iff_left (hz : Ev (z ≠ 0)) : z*x ≪[C] z*y ↔ x ≪[C] y := by
  simpa only [mul_comm] using price_mul_iff_right (x := x) (y := y) (C := C) hz

theorem saving_mul_iff_right (hz : Ev (z ≠ 0)) : x*z ≪≪[C] y*z ↔ x ≪≪[C] y :=
  (price_mul_iff_right hz).not

theorem saving_mul_iff_left (hz : Ev (z ≠ 0)) : z*x ≪≪[C] z*y ↔ x ≪≪[C] y :=
  (price_mul_iff_left hz).not

theorem Saving.mul_price (h : x ≪≪[C] y) (h' : x' ≪[C] y') (hy' : Ev (y' ≠ 0)) :
    x*x' ≪≪[C] y*y' := calc
  x*x' ≪[C] x*y' := Price.mul (.refl _) h'
  _ ≪≪[C] y*y' := (saving_mul_iff_right hy').mpr h

theorem Price.mul_saving (h : x ≪[C] y) (h' : x' ≪≪[C] y') (hy : Ev (y ≠ 0)) :
    x*x' ≪≪[C] y*y' := calc
  x*x' ≪[C] y*x' := h.mul (.refl _)
  _ ≪≪[C] y*y' := (saving_mul_iff_left hy).mpr h'

theorem Saving.mul (h : x ≪≪[C] y) (h' : x' ≪≪[C] y') : x*x' ≪≪[C] y*y' :=
  h.mul_price h'.price h'.ne

theorem Saving.const_mul (h : x ≪≪[C] y) (a : ℝ) : a*x ≪≪[C] y := by
  simpa only [one_mul] using (Price.const a).mul_saving h (always one_ne_zero)

theorem Price.mul_bound (h : x ≪[C] 1) (h' : y ≪[C] 1) : x*y ≪[C] 1 := by
  simpa using h.mul h'

theorem Saving.mul_price_bound (h : x ≪≪[C] y) (h' : x' ≪[C] 1) : x*x' ≪≪[C] y := by
  simpa using h.mul_price h' (always one_ne_zero)

theorem Price.mul_saving_bound (h : x ≪[C] 1) (h' : x' ≪≪[C] y) : x*x' ≪≪[C] y := by
  simpa using h.mul_saving h' (always one_ne_zero)

/-! ## Power, division -/

theorem Price.pow (h : x ≪[C] y) (n : ℕ) : x^n ≪[C] y^n := by
  induction n with
  | zero => simpa using Price.refl (C := C) 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Comparable.pow (h : x ≍[C] y) (n : ℕ) : x^n ≍[C] y^n :=
  ⟨h.1.pow n,h.2.pow n⟩

theorem Saving.pow (h : x ≪≪[C] y) {n : ℕ} (hn : 0 < n) : x^n ≪≪[C] y^n := by
  cases n with
  | zero => cases hn
  | succ n =>
    simpa only [pow_succ] using (h.price.pow n).mul_saving h
      (h.ne.mono fun _ => pow_ne_zero n)

theorem price_pow_iff {n : ℕ} (hn : 0 < n) : x^n ≪[C] y^n ↔ x ≪[C] y :=
  ⟨fun h => by_contra fun h' => Saving.pow h' hn h, fun h => h.pow n⟩

theorem saving_pow_iff {n : ℕ} (hn : 0 < n) : x^n ≪≪[C] y^n ↔ x ≪≪[C] y :=
  (price_pow_iff hn).not

theorem Price.pow_bound (h : x ≪[C] 1) (n : ℕ) : x^n ≪[C] 1 := by
  simpa using h.pow n

theorem Price.inv (h : x ≪[C] y) (hx : Ev (x ≠ 0)) : y⁻¹ ≪[C] x⁻¹ := by
  intro _
  refine ⟨hx.mono fun _ => inv_ne_zero, ?_⟩
  simpa [neg_add_eq_sub] using (h hx).2

theorem Comparable.inv (h : x ≍[C] y) : x⁻¹ ≍[C] y⁻¹ := by
  by_cases hx : Ev (x ≠ 0)
  · exact ⟨h.2.inv (h.1.ne hx),h.1.inv hx⟩
  have hy := mt h.2.ne hx
  apply Comparable.of_eq
  filter_upwards [ev_not.mpr hx, ev_not.mpr hy] with i hx hy
  rw [not_not.mp hx, not_not.mp hy]

theorem Saving.inv (h : x ≪≪[C] y) (hx : Ev (x ≠ 0)) : y⁻¹ ≪≪[C] x⁻¹ := by
  intro h'
  apply h
  simpa using h'.inv (hx.mono fun _ => inv_ne_zero)

theorem Price.div (h : x ≪[C] y) (h' : y' ≪[C] x') (hy' : Ev (y' ≠ 0)) :
    x/x' ≪[C] y/y' := by
  simpa [div_eq_mul_inv] using h.mul (h'.inv hy')

theorem Comparable.div (h : x ≍[C] y) (h' : x' ≍[C] y') :
    x/x' ≍[C] y/y' := by
  simpa [div_eq_mul_inv] using h.mul h'.inv

theorem price_div_iff (hz : Ev (z ≠ 0)) : x/z ≪[C] y ↔ x ≪[C] y*z := by
  rw [← price_mul_iff_right hz]
  have h : x/z*z ≍[C] x :=
    .of_eq (hz.mono fun _ => div_mul_cancel₀ _)
  exact ⟨h.2.trans,h.1.trans⟩

theorem price_div_right_iff (hz : Ev (z ≠ 0)) : x ≪[C] y/z ↔ x*z ≪[C] y := by
  rw [← price_mul_iff_right hz]
  have h : y/z*z ≍[C] y :=
    .of_eq (hz.mono fun _ => div_mul_cancel₀ _)
  exact ⟨(·.trans h.1),(·.trans h.2)⟩

theorem saving_div_iff (hz : Ev (z ≠ 0)) : x/z ≪≪[C] y ↔ x ≪≪[C] y*z :=
  (price_div_right_iff hz).not

theorem saving_div_right_iff (hz : Ev (z ≠ 0)) : x ≪≪[C] y/z ↔ x*z ≪≪[C] y :=
  (price_div_iff hz).not

theorem Price.ratio (h : x ≪[C] y) : x / y ≪[C] 1 := by
  by_cases hy : Ev (y ≠ 0)
  · exact (price_div_iff hy).mpr (by simpa)
  · apply price_zero
    filter_upwards [ev_not.mpr hy] with i hi
    rw [not_not.mp hi, div_zero]

theorem Saving.ratio (h : x ≪≪[C] y) : x / y ≪≪[C] 1 :=
  (saving_div_iff h.ne).mpr (by simpa)

variable {α : Type*}

/-! ## Fixed-index sums and products -/

theorem Price.sum {s : Finset α} {f : Fam (α → ℝ)}
    (h : ∀ a ∈ s, f a ≪[C] x) : (∑ a ∈ s, f a) ≪[C] x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | insert _ _ ha ih =>
    simp only [sum_insert ha]
    exact .add (h _ (mem_insert_self ..)) (ih fun _ hb => h _ (mem_insert_of_mem hb))

theorem Saving.sum {s : Finset α} {f : Fam (α → ℝ)}
    (h : ∀ a ∈ s, f a ≪≪[C] x) (hx : Ev (x ≠ 0)) :
    (∑ a ∈ s, f a) ≪≪[C] x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero hx
  | insert _ _ ha ih =>
    simp only [sum_insert ha]
    exact .add (h _ (mem_insert_self ..)) (ih fun _ hb => h _ (mem_insert_of_mem hb))

theorem Price.prod {s : Finset α} {f g : Fam (α → ℝ)}
    (h : ∀ a ∈ s, f a ≪[C] g a) : (∏ a ∈ s, f a) ≪[C] ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .refl _
  | insert _ _ ha ih =>
    simp only [prod_insert ha]
    exact .mul (h _ (mem_insert_self ..)) (ih fun _ hb => h _ (mem_insert_of_mem hb))

theorem Price.prod_bound {s : Finset α} {f : Fam (α → ℝ)}
    (h : ∀ a ∈ s, f a ≪[C] 1) : (∏ a ∈ s, f a) ≪[C] 1 := by
  simpa using Price.prod h

theorem Comparable.prod {s : Finset α} {f g : Fam (α → ℝ)}
    (h : ∀ a ∈ s, f a ≍[C] g a) : (∏ a ∈ s, f a) ≍[C] ∏ a ∈ s, g a :=
  ⟨.prod fun a ha => (h a ha).1, .prod fun a ha => (h a ha).2⟩

/-! ## Variable-index sums -/

theorem ev_max {s : Fam (Finset α)} (hs : Ev s.Nonempty)
    {β : Type*} [LinearOrder β] (f : Fam (α → β)) :
    ∃ a : Fam α, Ev (a ∈ s) ∧ Ev (∀ b ∈ s, f b ≤ f a) := by
  simp only [← ev_and]
  refine (ev_exists (p := fun a => a ∈ s ∧ ∀ b ∈ s, f b ≤ f a)).mp ?_
  filter_upwards [hs] with i hi
  exact exists_max_image _ _ hi

variable {s : Fam (Finset α)} {f g : Fam (α → ℝ)}

private theorem uniform_ratio (P : Fam ℝ → Prop) (h0 : P 0)
    (h : ∀ a : Fam α, Ev (a ∈ s) →
      Ev (f a ≠ 0 → g a ≠ 0) ∧ P |f a / g a|) :
    ∃ r : Fam ℝ, P r ∧ Ev (0 ≤ r) ∧ Ev (∀ a ∈ s, |f a| ≤ r*|g a|) := by
  by_cases hs : Ev s.Nonempty
  · obtain ⟨a,ha,hm⟩ := ev_max hs (fun a => |f a / g a|)
    refine ⟨_,(h a ha).2, always (abs_nonneg _), ev_forall.mpr fun b => ev_imp.mpr fun hb => ?_⟩
    filter_upwards [hb, hm, (h b hb).1] with i hi hii hz
    by_cases hf : f b = 0
    · rw [hf,abs_zero]; positivity
    · apply (div_le_iff₀ (abs_pos.mpr (hz hf))).mp
      rw [← abs_div]
      exact hii _ hi
  · refine ⟨_,h0, always le_rfl, ?_⟩
    filter_upwards [ev_not.mpr hs] with i hi
    exact fun a ha => (hi ⟨a,ha⟩).elim

theorem price_uniform_ratio (h : ∀ a : Fam α, Ev (a ∈ s) → f a ≪[C] g a) :
    ∃ r : Fam ℝ, (r ≪[C] 1) ∧ Ev (0 ≤ r) ∧ Ev (∀ a ∈ s, |f a| ≤ r*|g a|) :=
  uniform_ratio (fun r : Fam ℝ => r ≪[C] 1) Price.zero fun a ha =>
    ⟨ev_imp.mpr (h a ha).ne, (h a ha).ratio.abs⟩

theorem saving_uniform_ratio (h : ∀ a : Fam α, Ev (a ∈ s) → f a ≪≪[C] g a) :
    ∃ r : Fam ℝ, (r ≪≪[C] 1) ∧ Ev (0 ≤ r) ∧ Ev (∀ a ∈ s, |f a| ≤ r*|g a|) :=
  uniform_ratio (fun r : Fam ℝ => r ≪≪[C] 1) (Saving.zero (always one_ne_zero)) fun a ha =>
    ⟨ev_imp.mpr (h a ha).price.ne, (h a ha).ratio.abs⟩

/-- Estimate even a growing sum term-by-term. -/
theorem Price.sum_variable_abs (h : ∀ a : Fam α, Ev (a ∈ s) → f a ≪[C] g a) :
    (∑ a ∈ s, f a) ≪[C] ∑ a ∈ s, |g a| := by
  obtain ⟨r, hr, -, hb⟩ := price_uniform_ratio h
  apply Price.trans _ (show r * ∑ a ∈ s, |g a| ≪[C] ∑ a ∈ s, |g a| from
    (hr.mul (.refl _)).congr_right (always (one_mul _)))
  apply Price.of_abs_le
  filter_upwards [hb] with i hi
  rw [mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum hi)

theorem Price.sum_variable (h : ∀ a : Fam α, Ev (a ∈ s) → f a ≪[C] g a)
    (hg : Ev (∀ a ∈ s, 0 ≤ g a)) :
    (∑ a ∈ s, f a) ≪[C] ∑ a ∈ s, g a :=
  (sum_variable_abs h).congr_right (hg.mono fun _ hi =>
    sum_congr rfl fun a ha => abs_of_nonneg (hi a ha))

theorem Price.sum_card (h : ∀ a : Fam α, Ev (a ∈ s) → f a ≪[C] x) :
    (∑ a ∈ s, f a) ≪[C] (#s : ℝ) * x := by
  apply price_abs_right.mp
  simpa [abs_mul] using sum_variable_abs (g := fun _ => x) h

theorem Saving.sum_variable_of_price
    (h : ∀ a : Fam α, Ev (a ∈ s) → f a ≪≪[C] g a)
    (hg : (∑ a ∈ s, |g a|) ≪[C] x) (hx : Ev (x ≠ 0)) :
    (∑ a ∈ s, f a) ≪≪[C] x := by
  obtain ⟨r, hr, -, hb⟩ := saving_uniform_ratio h
  refine Price.trans_saving ?_
    ((hr.mul_price hg hx).congr_right (always (one_mul _)))
  apply Price.of_abs_le
  filter_upwards [hb] with i hi
  rw [mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum hi)

theorem Saving.sum_variable_abs (h : ∀ a : Fam α, Ev (a ∈ s) → f a ≪≪[C] g a)
    (hs : Ev s.Nonempty) :
    (∑ a ∈ s, f a) ≪≪[C] ∑ a ∈ s, |g a| := by
  refine sum_variable_of_price h (.refl _) ?_
  obtain ⟨a,ha⟩ := ev_exists.mp hs
  filter_upwards [ha,(h a ha).ne] with i hi hi'
  exact (sum_pos' (fun _ _ => abs_nonneg _) ⟨_,hi,abs_pos.mpr hi'⟩).ne'

theorem Saving.sum_variable (h : ∀ a : Fam α, Ev (a ∈ s) → f a ≪≪[C] g a)
    (hs : Ev s.Nonempty) (hg : Ev (∀ a ∈ s, 0 ≤ g a)) :
    (∑ a ∈ s, f a) ≪≪[C] ∑ a ∈ s, g a :=
  (sum_variable_abs h hs).congr_right (hg.mono fun _ hi =>
    sum_congr rfl fun a ha => abs_of_nonneg (hi a ha))

theorem Saving.sum_card (h : ∀ a : Fam α, Ev (a ∈ s) → f a ≪≪[C] x)
    (hs : Ev s.Nonempty) :
    (∑ a ∈ s, f a) ≪≪[C] (#s : ℝ) * x := by
  apply saving_abs_right.mp
  simpa [abs_mul] using sum_variable_abs (g := fun _ => x) h hs

theorem Saving.sum_card_of_price (h : ∀ a : Fam α, Ev (a ∈ s) → f a ≪≪[C] x)
    (hs : (#s : ℝ) * x ≪[C] y) (hy : Ev (y ≠ 0)) :
    (∑ a ∈ s, f a) ≪≪[C] y :=
  sum_variable_of_price (g := fun _ => x) h (by simpa [abs_mul] using hs.abs) hy

/-! ## Norms -/

section

variable {E : Type*} [SeminormedAddCommGroup E] {u v : Fam E} {F : Fam (α → E)}

theorem Price.of_norm_le (h : Ev (‖u‖ ≤ x)) : ‖u‖ ≪[C] x :=
  .of_le (always (norm_nonneg _)) h

theorem Price.norm_add (hu : ‖u‖ ≪[C] x) (hv : ‖v‖ ≪[C] x) :
    ‖u+v‖ ≪[C] x :=
  .trans (.of_norm_le (always (norm_add_le ..))) (hu.add hv)

theorem Saving.norm_add (hu : ‖u‖ ≪≪[C] x) (hv : ‖v‖ ≪≪[C] x) :
    ‖u+v‖ ≪≪[C] x :=
  Price.trans_saving (.of_norm_le (always (norm_add_le ..))) (hu.add hv)

theorem Price.norm_sum (h : (∑ a ∈ s, ‖F a‖) ≪[C] x) :
    ‖∑ a ∈ s, F a‖ ≪[C] x :=
  .trans (.of_norm_le (always (norm_sum_le ..))) h

theorem Saving.norm_sum (h : (∑ a ∈ s, ‖F a‖) ≪≪[C] x) :
    ‖∑ a ∈ s, F a‖ ≪≪[C] x :=
  Price.trans_saving (.of_norm_le (always (norm_sum_le ..))) h

/-! ## Big-O and little-o -/

open Asymptotics

theorem price_norm_base : ‖u‖ ≪[base] x ↔ (@u) =O[steps] (@x) :=
  price_base_iff_isBigO.trans isBigO_norm_left

theorem Price.isBigO (h : x ≪[base] y) : (@x) =O[steps] (@y) :=
  price_base_iff_isBigO.mp h

theorem Price.isBigO_of_norm (h : ‖u‖ ≪[base] x) : (@u) =O[steps] (@x) :=
  price_norm_base.mp h

theorem Price.of_isBigO (h : (@x) =O[steps] (@y)) : x ≪[C] y :=
  (price_base_iff_isBigO.mpr h).of_base

theorem Price.norm_of_isBigO (h : (@u) =O[steps] (@x)) : ‖u‖ ≪[C] x :=
  (price_norm_base.mpr h).of_base

theorem saving_base_iff_isLittleO (hy : Ev (y ≠ 0)) :
    x ≪≪[base] y ↔ (@x) =o[steps] (@y) := by
  rw [isLittleO_iff_tendsto' (hy.mono fun _ hi h => (hi h).elim), ← saving_one_iff,
    saving_div_iff hy]
  simp

theorem saving_norm_base (hx : Ev (x ≠ 0)) :
    ‖u‖ ≪≪[base] x ↔ (@u) =o[steps] (@x) :=
  (saving_base_iff_isLittleO hx).trans isLittleO_norm_left

theorem Saving.isLittleO (h : x ≪≪[C] y) : (@x) =o[steps] (@y) :=
  (saving_base_iff_isLittleO h.ne).mp h.base

theorem Saving.isLittleO_of_norm (h : ‖u‖ ≪≪[C] x) : (@u) =o[steps] (@x) :=
  (saving_norm_base h.ne).mp h.base

theorem saving_norm_one_iff : ‖u‖ ≪≪[base] 1 ↔ Tendsto (@u) steps (𝓝 0) :=
  saving_one_iff.trans tendsto_zero_iff_norm_tendsto_zero.symm

theorem Saving.tendsto (h : x ≪≪[C] 1) : Tendsto (@x) steps (𝓝 0) :=
  saving_one_iff.mp h.base

theorem Saving.tendsto_of_norm (h : ‖u‖ ≪≪[C] 1) : Tendsto (@u) steps (𝓝 0) :=
  saving_norm_one_iff.mp h.base

theorem Price.of_tendsto {a : ℝ} (h : Tendsto (@x) steps (𝓝 a)) : x ≪[C] 1 :=
  .of_isBigO (h.isBigO_one ℝ)

theorem Price.norm_of_tendsto {a : E} (h : Tendsto (@u) steps (𝓝 a)) : ‖u‖ ≪[C] 1 :=
  .of_tendsto h.norm

theorem Price.bound (h : x ≪[base] y) : ∃ c : ℝ, 0 < c ∧ Ev (|x| ≤ c*|y|) :=
  price_base.mp h

theorem Price.exists_tendsto_of_norm [ProperSpace E] (h : ‖u‖ ≪[base] 1) :
    ∃ a, Tendsto (@u) steps (𝓝 a) := by
  obtain ⟨c,-,hc⟩ := h.bound
  have hu : Ev (u ∈ Metric.closedBall 0 c) := by
    filter_upwards [hc] with i hi
    simpa using hi
  obtain ⟨a,-,ha⟩ := (isCompact_closedBall (0 : E) c).ultrafilter_le_nhds' (steps.map (@u)) hu
  exact ⟨a,ha⟩

theorem Price.exists_tendsto (h : x ≪[base] 1) : ∃ a, Tendsto (@x) steps (𝓝 a) :=
  Price.exists_tendsto_of_norm h.abs


end
end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra
