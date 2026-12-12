module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Order.Monoid.ToMulBot

/-!
# Logarithmic valuations

A wrapper for Mathlib valuations with values in a linearly ordered additive group
adjoined a **bottom** element. Larger values mean larger norms.

* Use `v x : WithBot Γ` in estimates with possibly-zero elements.
* For nonzero elements prefer `v.value x : Γ` (zero if `v x = ⊥`).
* `[v.Faithful]`: kernel zero.
* `[v.Trivial k]`: trivial on coefficient field.
* `v.map` postcomposes with an ordered hom.
* `v.comap` precomposes with a ring hom.
* `v.toValuation` gives access to Mathlib's multiplicative API.
-/

@[expose] public section

namespace OAI.RingTheory

open WithZero

noncomputable section

variable {A B C k Γ Δ Ω : Type*}
  [CommRing A] [CommRing B] [CommRing C] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  [AddCommGroup Ω] [LinearOrder Ω] [IsOrderedAddMonoid Ω]

/-- A valuation written additively like a logarithm of the absolute value. -/
structure LogValuation (A Γ : Type*) [CommRing A] [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] where
  toFun : A → WithBot Γ
  map_zero' : toFun 0 = ⊥
  map_one' : toFun 1 = 0
  map_mul' : ∀ x y, toFun (x * y) = toFun x + toFun y
  map_add' : ∀ x y, toFun (x + y) ≤ max (toFun x) (toFun y)

namespace LogValuation

instance : FunLike (LogValuation A Γ) A (WithBot Γ) where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

variable (v : LogValuation A Γ) {x y : A} {g : Γ} {b : WithBot Γ}

@[ext]
theorem ext {v w : LogValuation A Γ} : (∀ x, v x = w x) → v = w := DFunLike.ext _ _

@[simp] theorem toFun_eq_coe : v.toFun = v := rfl
@[simp] theorem coe_mk (f : A → WithBot Γ) (h i j l) :
    ⇑(mk f h i j l) = f := rfl

instance : PartialOrder (LogValuation A Γ) := .lift (⇑) DFunLike.coe_injective

theorem le_def {v w : LogValuation A Γ} : v ≤ w ↔ ∀ x, v x ≤ w x := Iff.rfl

@[simp] protected theorem map_zero : v 0 = ⊥ := v.map_zero'
@[simp] protected theorem map_one : v 1 = 0 := v.map_one'
@[simp] protected theorem map_mul (x y) : v (x * y) = v x + v y := v.map_mul' x y
protected theorem map_add (x y) : v (x + y) ≤ max (v x) (v y) := v.map_add' x y

/-- Trivial kernel. -/
class Faithful : Prop where
  eq_bot_iff' {x : A} : v x = ⊥ ↔ x = 0

/-- Unit norm on nonzero base scalars. -/
class Trivial (k : Type*) [Field k] [Algebra k A] : Prop where
  eq_zero' (c : k) : c ≠ 0 → v (algebraMap k A c) = 0

/-- Value in the ordered group, zero for kernel elements. -/
def value (x : A) : Γ := (v x).unbotD 0

/-- Write the valuation multiplicatively to leverage Mathlib's `Valuation` API. -/
def toValuation : Valuation A Γᵐ⁰ where
  toFun := v
  map_one' := v.map_one
  map_zero' := v.map_zero
  map_mul' := v.map_mul
  map_add_le_max' := v.map_add

def ofValuation (w : Valuation A Γᵐ⁰) : LogValuation A Γ where
  toFun := w
  map_zero' := w.map_zero
  map_one' := w.map_one
  map_mul' := w.map_mul
  map_add' := w.map_add

@[simp] theorem of_toValuation : ofValuation v.toValuation = v := rfl
@[simp] theorem to_ofValuation (w : Valuation A Γᵐ⁰) : (ofValuation w).toValuation = w := rfl

/-- Precompose with ring homomorphism. -/
def comap (f : B →+* A) : LogValuation B Γ where
  toFun := fun x => v (f x)
  map_zero' := by rw [map_zero, v.map_zero]
  map_one' := by rw [map_one, v.map_one]
  map_mul' x y := by rw [map_mul, v.map_mul]
  map_add' x y := by rw [map_add]; exact v.map_add _ _

@[simp] theorem comap_apply (f : B →+* A) (x : B) : (v.comap f) x = v (f x) := rfl

/-- Change log-value group functorially; includes coarsening. -/
def map (f : Γ →+o Δ) : LogValuation A Δ where
  toFun := fun x => WithBot.map f (v x)
  map_zero' := by rw [v.map_zero, WithBot.map_bot]
  map_one' := by rw [v.map_one, WithBot.map_zero, map_zero, WithBot.coe_zero]
  map_mul' x y := by rw [v.map_mul, WithBot.map_add]
  map_add' x y := by
    have h := (OrderHomClass.monotone f).withBot_map
    exact (h (v.map_add x y)).trans_eq (h.map_max)

@[simp] theorem map_apply (f : Γ →+o Δ) (x : A) : v.map f x = WithBot.map f (v x) := rfl

/-! ## Basic rules -/

@[simp] theorem eq_bot_iff [v.Faithful] : v x = ⊥ ↔ x = 0 := Faithful.eq_bot_iff'

theorem ne_bot_iff [v.Faithful] : v x ≠ ⊥ ↔ x ≠ 0 := v.eq_bot_iff.not

theorem ne_bot [v.Faithful] (h : x ≠ 0) : v x ≠ ⊥ := v.ne_bot_iff.mpr h

/-- Elements of log value zero are nonzero, even when the valuation has a kernel. -/
theorem ne_zero_of_apply_eq_zero (h : v x = 0) : x ≠ 0 := by
  rintro rfl
  exact WithBot.coe_ne_bot (h.symm.trans v.map_zero)

theorem ne_bot_of_isUnit (h : IsUnit x) : v x ≠ ⊥ :=
  (h.map v.toValuation).ne_zero

instance (w : LogValuation k Γ) : w.Faithful where
  eq_bot_iff' := w.toValuation.zero_iff

@[simp] protected theorem map_neg (x : A) : v (-x) = v x := v.toValuation.map_neg _

protected theorem map_sub (x y : A) : v (x - y) ≤ max (v x) (v y) :=
  v.toValuation.map_sub _ _

theorem map_sub_swap (x y : A) : v (x - y) = v (y - x) := v.toValuation.map_sub_swap _ _

theorem map_add_le (hx : v x ≤ b) (hy : v y ≤ b) : v (x + y) ≤ b :=
  v.toValuation.map_add_le hx hy

theorem map_add_lt (hx : v x < b) (hy : v y < b) : v (x + y) < b :=
  v.toValuation.map_add_lt hx hy

theorem map_sub_le (hx : v x ≤ b) (hy : v y ≤ b) : v (x - y) ≤ b :=
  v.toValuation.map_sub_le hx hy

theorem map_sub_lt (hx : v x < b) (hy : v y < b) : v (x - y) < b :=
  v.toValuation.map_sub_lt hx hy

theorem map_add_eq_of_lt_right (h : v x < v y) : v (x + y) = v y :=
  v.toValuation.map_add_eq_of_lt_right h

theorem map_add_eq_of_lt_left (h : v y < v x) : v (x + y) = v x :=
  v.toValuation.map_add_eq_of_lt_left h

theorem map_sub_eq_of_lt_right (h : v x < v y) : v (x - y) = v y :=
  v.toValuation.map_sub_eq_of_lt_right h

theorem map_sub_eq_of_lt_left (h : v y < v x) : v (x - y) = v x :=
  v.toValuation.map_sub_eq_of_lt_left h

theorem map_add_of_distinct_val (h : v x ≠ v y) : v (x + y) = max (v x) (v y) :=
  v.toValuation.map_add_of_distinct_val h

theorem map_eq_of_sub_lt (h : v (y - x) < v x) : v y = v x :=
  v.toValuation.map_eq_of_sub_lt h

@[simp] protected theorem map_pow (x : A) (n : ℕ) : v (x ^ n) = n • v x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, succ_nsmul, v.map_mul, ih]

section
variable {ι : Type*} {s : Finset ι} {f : ι → A}

theorem map_sum_le (h : ∀ i ∈ s, v (f i) ≤ b) : v (∑ i ∈ s, f i) ≤ b :=
  v.toValuation.map_sum_le h

theorem map_sum_lt (hb : b ≠ ⊥) (h : ∀ i ∈ s, v (f i) < b) : v (∑ i ∈ s, f i) < b :=
  v.toValuation.map_sum_lt hb h

theorem map_sum_eq_of_lt {j : ι} (hj : j ∈ s) (h : ∀ i ∈ s, i ≠ j → v (f i) < v (f j)) :
    v (∑ i ∈ s, f i) = v (f j) := by
  classical
  refine v.toValuation.map_sum_eq_of_lt hj fun i hi => ?_
  obtain ⟨hi, hj⟩ := Finset.mem_sdiff.mp hi
  exact h i hi (by simpa using hj)

protected theorem map_prod (f : ι → A) (s : Finset ι) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on <;> simp [*]

end

/-! ## Group-valued interface -/

/-- Rewrite a nonzero input's value as an expression in the ordered group.
Use `v.eq_value` when `v` has faithful values and a nonzero proof is available. -/
theorem eq_value_of_ne_bot (h : v x ≠ ⊥) : v x = v.value x := by
  unfold value
  generalize v x = y at *
  cases y <;> simp_all

theorem eq_value [v.Faithful] (h : x ≠ 0) : v x = v.value x :=
  v.eq_value_of_ne_bot (v.ne_bot h)

theorem le_value (x : A) : v x ≤ v.value x := by
  by_cases h : v x = ⊥
  · rw [h]; exact bot_le
  exact (v.eq_value_of_ne_bot h).le

theorem value_eq (h : v x = g) : v.value x = g := by
  unfold value
  rw [h]
  exact WithBot.unbotD_coe _ _

@[simp] theorem value_zero : v.value 0 = 0 := by simp [value]
@[simp] theorem value_one : v.value 1 = 0 := v.value_eq v.map_one
@[simp] theorem value_neg (x : A) : v.value (-x) = v.value x := by simp [value]

theorem value_mul_of_ne_bot (hx : v x ≠ ⊥) (hy : v y ≠ ⊥) :
    v.value (x * y) = v.value x + v.value y :=
  v.value_eq (by rw [v.map_mul, v.eq_value_of_ne_bot hx, v.eq_value_of_ne_bot hy,
                      WithBot.coe_add])

theorem value_mul [v.Faithful] (hx : x ≠ 0) (hy : y ≠ 0) :
    v.value (x * y) = v.value x + v.value y :=
  v.value_mul_of_ne_bot (v.ne_bot hx) (v.ne_bot hy)

theorem value_eq_log (x : A) : v.value x = (v.toValuation x).log := rfl

@[simp] theorem value_pow (x : A) (n : ℕ) : v.value (x ^ n) = n • v.value x := by
  rw [v.value_eq_log, v.value_eq_log, map_pow, WithZero.log_pow]

section
variable (w : LogValuation k Γ) {a c : k}

@[simp] theorem value_inv (a : k) : w.value (a⁻¹) = -w.value a := by
  rw [w.value_eq_log, w.value_eq_log, map_inv₀, WithZero.log_inv]

theorem value_div (ha : a ≠ 0) (hc : c ≠ 0) : w.value (a / c) = w.value a - w.value c := by
  rw [div_eq_mul_inv, w.value_mul ha (inv_ne_zero hc), value_inv, sub_eq_add_neg]

@[simp] theorem value_zpow (a : k) (n : ℤ) : w.value (a ^ n) = n • w.value a := by
  rw [w.value_eq_log, w.value_eq_log, map_zpow₀, WithZero.log_zpow]

protected theorem map_inv (ha : a ≠ 0) : w (a⁻¹) = ↑(-w.value a) := by
  rw [w.eq_value (inv_ne_zero ha), value_inv]

protected theorem map_div (a : k) (hc : c ≠ 0) :
    w (a / c) = w a + ↑(-w.value c) := by
  rw [div_eq_mul_inv, w.map_mul, w.map_inv hc]

end

/-! ## Scalar field, functoriality, and order -/

section
variable [Algebra k A] [v.Trivial k]

protected theorem trivial {c : k} (hc : c ≠ 0) : v (algebraMap k A c) = 0 :=
  Trivial.eq_zero' _ hc

theorem trivial_le (c : k) : v (algebraMap k A c) ≤ 0 := by
  by_cases hc : c = 0
  · simp [hc]
  rw [v.trivial hc]

@[simp] theorem value_algebraMap (c : k) : v.value (algebraMap k A c) = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  exact v.value_eq (v.trivial hc)

protected theorem map_smul {c : k} (hc : c ≠ 0) (x : A) : v (c • x) = v x := by
  rw [Algebra.smul_def, v.map_mul, v.trivial hc, zero_add]

protected theorem map_smul_le (c : k) (x : A) : v (c • x) ≤ v x := by
  by_cases hc : c = 0
  · simp [hc]
  rw [v.map_smul hc]

end

@[simp] theorem comap_id : v.comap (.id A) = v := rfl

theorem comap_comap (f : B →+* A) (g : C →+* B) :
    (v.comap f).comap g = v.comap (f.comp g) := rfl

@[simp] theorem comap_value (f : B →+* A) (x : B) : (v.comap f).value x = v.value (f x) := rfl

theorem faithful_comap [v.Faithful] (f : B →+* A) (hf : Function.Injective f) :
    (v.comap f).Faithful where
  eq_bot_iff' := v.eq_bot_iff.trans (map_eq_zero_iff f hf)

theorem trivial_comap (k : Type*) [Field k] [Algebra k A] [Algebra k B] [v.Trivial k]
    (f : B →+* A) (hf : ∀ c, f (algebraMap k B c) = algebraMap k A c) :
    (v.comap f).Trivial k where
  eq_zero' c hc := by rw [comap_apply, hf, v.trivial hc]

instance [Algebra k A] [Algebra k B] [Algebra B A] [IsScalarTower k B A] [v.Trivial k] :
    (v.comap (algebraMap B A)).Trivial k :=
  v.trivial_comap k _ (fun c => (IsScalarTower.algebraMap_apply k B A c).symm)

theorem comap_mono (f : B →+* A) : Monotone (fun v : LogValuation A Γ => v.comap f) :=
  fun _ _ h x => h (f x)

@[simp] theorem map_id : v.map (.id Γ) = v := by
  ext x
  simp

theorem map_map (f : Γ →+o Δ) (g : Δ →+o Ω) :
    (v.map f).map g = v.map (g.comp f) := by
  ext x
  exact WithBot.map_map _ _ _

@[simp] theorem map_value (f : Γ →+o Δ) (x : A) : (v.map f).value x = f (v.value x) := by
  simp only [value, map_apply]
  cases v x <;> simp

instance [v.Faithful] (f : Γ →+o Δ) : (v.map f).Faithful where
  eq_bot_iff' := WithBot.map_eq_bot_iff.trans v.eq_bot_iff

instance [Algebra k A] [v.Trivial k] (f : Γ →+o Δ) : (v.map f).Trivial k where
  eq_zero' c hc := by simp [v.trivial hc]

theorem map_mono (f : Γ →+o Δ) : Monotone (fun v : LogValuation A Γ => v.map f) :=
  fun _ _ h x => (OrderHomClass.monotone f).withBot_map (h x)

theorem map_comap (f : Γ →+o Δ) (g : B →+* A) :
    (v.map f).comap g = (v.comap g).map f := rfl

theorem value_le_of_le {v w : LogValuation A Γ} (h : v ≤ w) (hx : v x ≠ ⊥) :
    v.value x ≤ w.value x :=
  WithBot.coe_le_coe.mp ((v.eq_value_of_ne_bot hx).symm.le.trans ((h x).trans (w.le_value x)))

theorem faithful_of_le {v w : LogValuation A Γ} [v.Faithful] (h : v ≤ w) : w.Faithful where
  eq_bot_iff' := ⟨fun hx => v.eq_bot_iff.mp (bot_unique ((h _).trans hx.le)), by
    rintro rfl; exact w.map_zero⟩

end LogValuation

end

namespace LogValuation

/-! ### Comparison of finite values

For faithful valuations, inequalities between finite values yield inequalities
in the ordered group with bottom, even when both inputs are zero.
-/

variable {A Γ k : Type*} [CommRing A] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Lift a log valuation along an embedding of value groups. -/
theorem exists_of_mem_range {Δ : Type*} [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
    {f : Γ →+o Δ} (hf : StrictMono f) (w : LogValuation A Δ)
    (h : ∀ x, w.value x ∈ Set.range f) :
    ∃ v : LogValuation A Γ, v.map f = w := by
  have hm := hf.withBot_map
  have H (x : A) : ∃ a, WithBot.map f a = w x := by
    by_cases hx : w x = ⊥
    · exact ⟨⊥, hx.symm⟩
    obtain ⟨a, ha⟩ := h x
    exact ⟨a, by rw [WithBot.map_coe, ha, ← w.eq_value_of_ne_bot hx]⟩
  choose u hu using H
  refine ⟨⟨u, ?_, ?_, ?_, ?_⟩, ext (fun x => hu x)⟩
  · apply hm.injective
    rw [hu, w.map_zero, WithBot.map_bot]
  · apply hm.injective
    rw [hu, w.map_one, WithBot.map_zero, map_zero, WithBot.coe_zero]
  · intro x y
    apply hm.injective
    rw [hu, w.map_mul, WithBot.map_add, hu, hu]
  · intro x y
    apply hm.le_iff_le.mp
    rw [hu, hm.monotone.map_max, hu, hu]
    exact w.map_add x y

theorem value_eq_of_eq {B : Type*} [CommRing B] {v : LogValuation A Γ} {w : LogValuation B Γ}
    {x : A} {y : B} (h : v x = w y) : v.value x = w.value y :=
  congrArg (WithBot.unbotD 0) h

variable (v w : LogValuation A Γ) {x : A} {c : Γ}

theorem value_prod_of_ne_bot {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, v (f i) ≠ ⊥) :
    v.value (∏ i ∈ s, f i) = ∑ i ∈ s, v.value (f i) :=
  v.value_eq (by
    rw [v.map_prod, WithBot.coe_sum]
    exact Finset.sum_congr rfl fun i hi => v.eq_value_of_ne_bot (h i hi))

theorem value_smul [Algebra k A] [v.Trivial k] {c : k} (hc : c ≠ 0) (x : A) :
    v.value (c • x) = v.value x :=
  value_eq_of_eq (v.map_smul hc x)

theorem value_nonpos_iff : v.value x ≤ 0 ↔ v x ≤ 0 := by
  unfold value
  cases v x <;> simp

theorem value_pos_iff : 0 < v.value x ↔ 0 < v x := by
  rw [← not_le, value_nonpos_iff, not_le]

variable [v.Faithful] [w.Faithful]

theorem value_prod {ι : Type*} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, f i ≠ 0) :
    v.value (∏ i ∈ s, f i) = ∑ i ∈ s, v.value (f i) :=
  v.value_prod_of_ne_bot fun _ hi => v.ne_bot (h _ hi)

theorem value_le_value_add_iff (hc : 0 ≤ c) :
    v.value x ≤ w.value x + c ↔ v x ≤ w x + ↑c := by
  by_cases hx : x = 0
  · simp [hx, hc]
  rw [v.eq_value hx, w.eq_value hx, ← WithBot.coe_add, WithBot.coe_le_coe]

theorem value_le_value_iff (x : A) : v.value x ≤ w.value x ↔ v x ≤ w x := by
  simpa using v.value_le_value_add_iff w (x := x) le_rfl

theorem value_lt_value_iff (x : A) : v.value x < w.value x ↔ v x < w x := by
  rw [← not_le, value_le_value_iff, not_le]

theorem value_eq_value_iff (x : A) : v.value x = w.value x ↔ v x = w x := by
  rw [le_antisymm_iff, value_le_value_iff, value_le_value_iff, ← le_antisymm_iff]

end LogValuation

end OAI.RingTheory
