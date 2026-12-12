module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotics in the pair counting arguments

To organize proofs with many layers of uniformity we work with sequences
along a fixed free ultrafilter. A typical use: to prove that `f(N)`
is log-power-saving (`|f(N)| ≤ (log N)^{-c}` eventually for some c > 0),
it suffices to prove this along the ultrafilter, for every sequence of
scales N tending to ∞ (and with c allowed to depend on the sequence).

## Implicit indexing convention

Sequences are indexed by `Step`, i.e. a natural number in a type class.
Thus we can keep notation light and stick with pointwise operations.

* `x : Fam α` means `x : [Step] → α`.
* `Ev p` (p : Fam Prop) means p holds eventually along the ultrafilter.
* Example: for `x y : Fam ℝ`, `Ev (x + y ≤ 1)` elaborates to
  `Ev (fun [i : Step] => @x i + @y i ≤ 1)`.

Always specify parameter types (e.g. a quantifier over sequences of reals should
be `∀ x : Fam ℝ`, not `∀ x`). Avoid nesting step scopes; don't write expressions
relying on which Step instance elaboration selects in case of multiple instances.

## Comparison

`x ≪[C] y` is big-O with multiplicative losses from a cut C on log magnitudes.
See `Price` and `Saving`. The principal example is C = `subpower s`, for a
scale s tending to infinity (`Large s`). This gives a total preorder capturing
the intuitive meaning of `|x| ≤ s^o(1) |y|`.

We give the general lemmas for comparison here; a subsequent tactic automates many
comparison steps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra

open Filter

/-- An index for a sequence. -/
class Step where
  index : ℕ

/-- A sequence with implicit indexing. -/
abbrev Fam (α : Sort*) := [Step] → α

/-- The ultrafilter we will use. -/
def steps : Ultrafilter Step :=
  Ultrafilter.map Step.mk (hyperfilter ℕ)

theorem tendsto_index : Tendsto (@Step.index) steps atTop := by
  rw [steps, Ultrafilter.coe_map, tendsto_map'_iff]
  exact tendsto_id.mono_left (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)

/-- Eventually, for the chosen free ultrafilter. -/
abbrev Ev (p : Fam Prop) : Prop := ∀ᶠ i in steps, @p i

@[simp]
theorem ev_const (P : Prop) : Ev P ↔ P := eventually_const

theorem always {p : Fam Prop} (h : ∀ [Step], p) : Ev p :=
  .of_forall (@h)

theorem ev_not {p : Fam Prop} : Ev (¬p) ↔ ¬Ev p := Ultrafilter.eventually_not

theorem ev_or {p q : Fam Prop} : Ev (p ∨ q) ↔ Ev p ∨ Ev q := Ultrafilter.eventually_or

theorem ev_and {p q : Fam Prop} : Ev (p ∧ q) ↔ Ev p ∧ Ev q := eventually_and

theorem ev_imp {p q : Fam Prop} : Ev (p → q) ↔ (Ev p → Ev q) := Ultrafilter.eventually_imp

variable {α : Type*}

theorem ev_exists {p : Fam (α → Prop)} :
    Ev (∃ a : α, p a) ↔ ∃ a : Fam α, Ev (p a) := by
  constructor
  · intro h
    obtain ⟨_, a₀, _⟩ := h.exists
    classical
    let a : Fam α := if h : ∃ a, p a then h.choose else a₀
    refine ⟨a, ?_⟩
    filter_upwards [h] with i hi
    simp only [a, dite_eq_left hi]
    exact hi.choose_spec
  · rintro ⟨a, h⟩
    filter_upwards [h] with i hi
    exact ⟨a, hi⟩

theorem ev_forall {p : Fam (α → Prop)} :
    Ev (∀ a : α, p a) ↔ ∀ a : Fam α, Ev (p a) := by
  rw [← not_iff_not, ← ev_not, not_forall]
  simp only [not_forall, ev_exists, ev_not]

theorem ev_forall_static {p : Fam (α → Prop)} [Finite α] :
    Ev (∀ a : α, p a) ↔ ∀ a : α, Ev (p a) :=
  eventually_all

theorem ev_constant [Finite α] (a : Fam α) : ∃ a₀ : α, Ev (a = a₀) := by
  by_contra! h
  have h' : Ev (∀ a₀ : α, a ≠ a₀) :=
    ev_forall_static.mpr h
  obtain ⟨_, hi⟩ := h'.exists
  exact hi _ rfl

/-- Diagonal selection: make an index tend to infinity while retaining a property
which holds for each fixed index. -/
theorem overspill {p : Fam (ℕ → Prop)} (h : ∀ m : ℕ, Ev (p m)) :
    ∃ m : Fam ℕ, Tendsto (@m) steps atTop ∧ Ev (p m) := by
  classical
  let m : Fam ℕ := Nat.findGreatest p Step.index
  refine ⟨@m, tendsto_atTop.2 fun k => ?_, ?_⟩
  · filter_upwards [tendsto_index.eventually (eventually_ge_atTop k), h k] with i hi hp
    exact Nat.le_findGreatest hi hp
  · filter_upwards [h 0] with i hi
    exact Nat.findGreatest_spec (Nat.zero_le _) hi

theorem saturate_countable {p : Fam (ℕ → α → Prop)}
    (h : ∀ m : ℕ, Ev (∃ x, ∀ n ≤ m, p n x)) :
    ∃ x : Fam α, ∀ n : ℕ, Ev (p n x) := by
  obtain ⟨m, hm, hm'⟩ := overspill h
  obtain ⟨x, hx⟩ := ev_exists.mp hm'
  exact ⟨x, fun n => by
    filter_upwards [hx, hm.eventually (eventually_ge_atTop n)] with i hi hni
    exact hi n hni⟩

/-- To prove something holds eventually, suffice test against all sequences
along the ultrafilter (provided the given filter is countably generated). -/
theorem eventually_of_sequences {p : α → Prop} {l : Filter α} [l.IsCountablyGenerated]
    (h : ∀ x : Fam α, Tendsto (@x) steps l → Ev (p x)) :
    ∀ᶠ x in l, p x := by
  by_contra hf
  obtain ⟨x, hx, hnot⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hf)
  obtain ⟨_, hi⟩ := (h (x Step.index) (hx.comp tendsto_index)).exists
  exact hnot _ hi

theorem tendsto_of_sequences {β : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {f : α → β} {k : Filter β}
    (h : ∀ x : Fam α, Tendsto (@x) steps l → Tendsto (f ∘ @x) steps k) :
    Tendsto f l k := by
  intro s hs
  change ∀ᶠ x in l, f x ∈ s
  exact eventually_of_sequences fun x hx => h x hx hs

/-! ## Logarithmic error classes -/

/-- A cut on log-magnitudes prescribing the losses we can afford. -/
structure Cut where
  OK : Fam ℝ → Prop
  const : ∀ c : ℝ, OK c
  mono : ∀ {x y : Fam ℝ}, Ev (x ≤ y) → OK y → OK x
  add : ∀ {x y : Fam ℝ}, OK x → OK y → OK (x + y)

variable {C D : Cut} {x y z : Fam ℝ}

instance : Preorder Cut where
  le A B := ∀ x : Fam ℝ, A.OK x → B.OK x
  le_refl _ _ h := h
  le_trans _ _ _ h h' x hx := h' x (h x hx)

theorem Cut.of_le (h : C ≤ D) (hx : C.OK x) : D.OK x := h _ hx

theorem Cut.of_nonpos (C : Cut) (h : Ev (x ≤ 0)) : C.OK x :=
  C.mono h (C.const 0)

theorem Cut.congr (h : Ev (x = y)) (hx : C.OK x) : C.OK y :=
  C.mono (h.mono fun _ hi => hi.ge) hx

theorem Cut.mul_nat (hx : C.OK x) (n : ℕ) : C.OK ((n:ℝ)*x) := by
  induction n with
  | zero =>
    exact Cut.congr (always (by simp)) (C.const 0)
  | succ n ih =>
    exact Cut.congr (always (by simp [add_mul])) (C.add ih hx)

theorem Cut.mul_nonneg {c : ℝ} (hc : 0 ≤ c) (hx : C.OK x) : C.OK (c*x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt c
  rcases ev_or.mp (always (le_total x 0)) with h|h
  · exact C.of_nonpos (h.mono fun _ hi => mul_nonpos_of_nonneg_of_nonpos hc hi)
  exact C.mono (h.mono fun _ hi => mul_le_mul_of_nonneg_right hn.le hi) (Cut.mul_nat hx n)

theorem Cut.not_ok_pos (h : ¬C.OK x) : Ev (0 < x) :=
  by_contra fun hn => h (C.of_nonpos (by simpa using ev_not.mpr hn))

/-- The finest cut we use allows losses bounded independently of n. -/
def base : Cut where
  OK x := ∃ c : ℝ, Ev (x ≤ c)
  const c := ⟨c, always le_rfl⟩
  mono h hy := by
    obtain ⟨c, hc⟩ := hy
    exact ⟨c, h.mp (hc.mono fun _ hi h => h.trans hi)⟩
  add hx hy := by
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c+d, (hc.and hd).mono fun _ h => add_le_add h.1 h.2⟩

theorem base_le (C : Cut) : base ≤ C := by
  rintro x ⟨c, h⟩
  exact C.mono h (C.const c)

/-- A scale grows large, i.e. tends to infinity (along the ultrafilter). -/
def Large (s : Fam ℝ) : Prop := Tendsto (@s) steps atTop

variable {s t : Fam ℝ}

theorem Large.ge (hs : Large s) (c : ℝ) : Ev (c ≤ s) :=
  tendsto_atTop.1 hs c

theorem Large.gt (hs : Large s) (c : ℝ) : Ev (c < s) :=
  (hs.ge (c+1)).mono fun _ hi => (lt_add_one c).trans_le hi

theorem Large.log (hs : Large s) : Large (Real.log s) :=
  Real.tendsto_log_atTop.comp hs

theorem Large.scale_const (hs : Large s) {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    Ev (c ≤ ε*s) :=
  (hs.ge (c/ε)).mono fun _ hi => (div_le_iff₀' hε).mp hi

/-- Allow subpower losses in a growing scale. -/
def subpower (s : Fam ℝ) : Cut where
  OK x := Large s → ∀ ε : ℝ, 0 < ε → Ev (x ≤ ε*Real.log s)
  const c hs ε hε := hs.log.scale_const hε c
  mono h hy hs ε hε := (h.and (hy hs ε hε)).mono fun _ hi => hi.1.trans hi.2
  add hx hy hs ε hε := by
    have h := half_pos hε
    filter_upwards [hx hs _ h, hy hs _ h] with i hi hj
    exact (add_le_add hi hj).trans (by rw [← add_mul, add_halves])

/-- Allow polynomial losses in a growing scale. -/
def power (s : Fam ℝ) : Cut where
  OK x := Large s → ∃ c : ℝ, 0 < c ∧ Ev (x ≤ c*Real.log s)
  const c hs := ⟨1, one_pos, hs.log.scale_const one_pos c⟩
  mono h hy hs := by
    obtain ⟨c, hc, h'⟩ := hy hs
    exact ⟨c, hc, (h.and h').mono fun _ hi => hi.1.trans hi.2⟩
  add hx hy hs := by
    obtain ⟨c, hc, h⟩ := hx hs
    obtain ⟨d, hd, h'⟩ := hy hs
    refine ⟨c+d, add_pos hc hd, ?_⟩
    filter_upwards [h, h'] with i hi hj
    simpa [add_mul] using add_le_add hi hj

theorem subpower_le_power (s : Fam ℝ) : subpower s ≤ power s := by
  intro x hx hs
  exact ⟨1, one_pos, hx hs 1 one_pos⟩

theorem power_ok_log (s : Fam ℝ) : (power s).OK (Real.log s) :=
  fun _ => ⟨1, one_pos, always (by simp)⟩

theorem Large.not_ok_log (hs : Large s) : ¬ (subpower s).OK (Real.log s) := by
  intro h
  obtain ⟨_, hi, hj⟩ := ((h hs (1/2) (by norm_num)).and (hs.log.gt 0)).exists
  linarith

theorem Large.power_le (hs : Large s) (h : C.OK (Real.log s)) : power s ≤ C := by
  intro x hx
  obtain ⟨c, hc, h'⟩ := hx hs
  exact C.mono h' (Cut.mul_nonneg hc.le h)

theorem le_subpower (h : ¬ C.OK (Real.log s)) : C ≤ subpower s := by
  intro x hx _ ε hε
  by_contra! h'
  apply h
  apply C.mono _ (Cut.mul_nonneg (inv_pos.mpr hε).le hx)
  filter_upwards [h'] with i hi
  exact (le_inv_mul_iff₀ hε).mpr hi.le

/-- Two scales with a superpolynomial gap between them. -/
structure Gap (s t : Fam ℝ) : Prop where
  left : Large s
  right : Large t
  le : power s ≤ subpower t

theorem Gap.trans {u : Fam ℝ} (h : Gap s t) (h' : Gap t u) : Gap s u :=
  ⟨h.left, h'.right, h.le.trans ((subpower_le_power t).trans h'.le)⟩

theorem Large.gap_log (hs : Large s) : Gap (Real.log s) s := by
  refine ⟨hs.log, hs, hs.log.power_le ?_⟩
  intro _ ε hε
  filter_upwards [Tendsto.eventually hs.log (Real.isLittleO_log_id_atTop.bound hε),
    hs.log.ge 0] with i hi hj
  rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_of_nonneg hj] at hi
  exact le_trans (le_abs_self _) hi

/-! ## Asymptotic comparison up to a cut -/

/-- `x ≪[C] y` compares absolute values, à la big-O with multiplicative losses
from the cut `C`. For instance:
* C = base: |x| ≤ constant |y|
* C = subpower s: |x| ≤ s^o(1) |y|, for s growing
* C = power s: |x| ≤ s^O(1) |y|.

It holds trivially if x vanishes along the ultrafilter. -/
def Price (C : Cut) (x y : Fam ℝ) : Prop :=
  Ev (x ≠ 0) → Ev (y ≠ 0) ∧ C.OK (Real.log x - Real.log y)

scoped notation:50 x:51 " ≪[" C "] " y:51 => Price C x y

/-- `x ≪≪[C] y` means some saving beyond the losses allowed.
Thus e.g. for C = subpower s, |x| ≤ s^{-Ω(1)} |y|. It also
requires y to be nonzero along the ultrafilter. -/
def Saving (C : Cut) (x y : Fam ℝ) : Prop :=
  ¬ y ≪[C] x

def Comparable (C : Cut) (x y : Fam ℝ) : Prop :=
  x ≪[C] y ∧ y ≪[C] x

scoped notation:50 x:51 " ≪≪[" C "] " y:51 => Saving C x y
scoped notation:50 x:51 " ≍[" C "] " y:51 => Comparable C x y

theorem Price.mono (h : x ≪[C] y) (h' : C ≤ D) : x ≪[D] y :=
  fun hx => ⟨(h hx).1, h' _ (h hx).2⟩

theorem Price.trans (h : x ≪[C] y) (h' : y ≪[C] z) : x ≪[C] z := by
  intro hx
  obtain ⟨hy, hxy⟩ := h hx
  obtain ⟨hz, hyz⟩ := h' hy
  exact ⟨hz, Cut.congr (always (sub_add_sub_cancel ..)) (C.add hxy hyz)⟩

theorem price_zero (hx : Ev (x = 0)) : x ≪[C] y :=
  fun hx' => (ev_not.mp hx' hx).elim

theorem price_of_nonneg (h : Ev (0 ≤ x)) (h' : Ev (x ≤ y)) : x ≪[C] y := by
  intro hx
  have hxpos : Ev (0 < x) := (h.and hx).mono fun _ hi => hi.1.lt_of_ne (Ne.symm hi.2)
  exact ⟨(hxpos.and h').mono fun _ hi => (hi.1.trans_le hi.2).ne',
    C.of_nonpos ((hxpos.and h').mono fun _ hi =>
      sub_nonpos.mpr (Real.log_le_log hi.1 hi.2))⟩

theorem price_of_abs_le (h : Ev (|x| ≤ |y|)) : x ≪[C] y := by
  simpa only [Price, abs_ne_zero, Real.log_abs] using
    price_of_nonneg (C := C) (always (abs_nonneg _)) h

theorem Price.refl (x : Fam ℝ) : x ≪[C] x :=
  price_of_abs_le (always le_rfl)

theorem price_total (C : Cut) (x y : Fam ℝ) : x ≪[C] y ∨ y ≪[C] x :=
  (ev_or.mp (always (le_total |x| |y|))).imp price_of_abs_le price_of_abs_le

theorem not_saving : ¬ x ≪≪[C] y ↔ y ≪[C] x := not_not

theorem Saving.price (h : x ≪≪[C] y) : x ≪[C] y :=
  (price_total C x y).resolve_right h

theorem Saving.mono (h : x ≪≪[D] y) (h' : C ≤ D) : x ≪≪[C] y :=
  fun he => h (he.mono h')

theorem Saving.lt (h : x ≪≪[C] y) : Ev (|x| < |y|) := by
  by_contra! hn
  exact h (price_of_abs_le hn)

theorem Saving.ne (h : x ≪≪[C] y) : Ev (y ≠ 0) :=
  h.lt.mono fun _ hi => abs_pos.mp ((abs_nonneg _).trans_lt hi)

theorem Saving.not_ok (h : x ≪≪[C] y) (hx : Ev (x ≠ 0)) :
    ¬C.OK (Real.log y - Real.log x) :=
  fun he => h fun _ => ⟨hx, he⟩

/-! ## Unpacking into pointwise estimates -/

private theorem ev_le_exp (e : Fam ℝ) :
    Ev (|x| ≤ Real.exp e * |y|) ↔
      (Ev (x ≠ 0) → Ev (y ≠ 0) ∧ Ev (Real.log x - Real.log y ≤ e)) := by
  rw [← ev_and, ← ev_imp]
  apply eventually_congr
  apply always
  by_cases hx : x = 0
  · simp [hx]; positivity
  by_cases hy : y = 0
  · simp [hy, hx]
  rw [← div_le_iff₀ (abs_pos.mpr hy),
    ← Real.log_le_iff_le_exp (div_pos (abs_pos.mpr hx) (abs_pos.mpr hy)),
    Real.log_div (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hy)]
  simp [hx, hy]

theorem price_iff_exp :
    x ≪[C] y ↔ ∃ e : Fam ℝ, C.OK e ∧ Ev (|x| ≤ Real.exp e * |y|) := by
  simp only [ev_le_exp]
  constructor
  · intro h
    by_cases hx : Ev (x ≠ 0)
    · exact ⟨_, (h hx).2, fun _ => ⟨(h hx).1, always le_rfl⟩⟩
    · exact ⟨0, C.const 0, fun h => (hx h).elim⟩
  · rintro ⟨e, he, h⟩ hx
    exact ⟨(h hx).1, C.mono (h hx).2 he⟩

theorem saving_iff_exp :
    x ≪≪[C] y ↔ ∀ e : Fam ℝ, C.OK e → Ev (Real.exp e * |x| < |y|) := by
  rw [Saving, price_iff_exp]
  simp [Ev, not_exists]

theorem price_base :
    x ≪[base] y ↔ ∃ c : ℝ, 0 < c ∧ Ev (|x| ≤ c * |y|) := by
  rw [price_iff_exp]
  constructor
  · rintro ⟨e, ⟨c, hc⟩, h⟩
    refine ⟨Real.exp c, Real.exp_pos _, ?_⟩
    filter_upwards [hc, h] with i hi hi'
    exact hi'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hi) (abs_nonneg _))
  · rintro ⟨c, hc, h⟩
    refine ⟨_, base.const (Real.log c), ?_⟩
    simpa only [Real.exp_log hc]

theorem saving_base :
    x ≪≪[base] y ↔ ∀ c : ℝ, 0 < c → Ev (c * |x| < |y|) := by
  rw [Saving, price_base]
  simp [Ev]

open scoped Topology

theorem price_base_iff_isBigO : x ≪[base] y ↔ (@x) =O[steps] (@y) := by
  simpa only [price_base, Ev, Real.norm_eq_abs] using
    (Asymptotics.isBigO_iff' (f := @x) (g := @y) (l := steps)).symm

theorem saving_one_iff : x ≪≪[base] 1 ↔ Tendsto (@x) steps (𝓝 0) := by
  rw [saving_base, Metric.tendsto_nhds]
  simp only [Real.dist_eq, sub_zero, abs_one]
  constructor
  · intro h ε hε
    filter_upwards [h ε⁻¹ (inv_pos.mpr hε)] with i hi
    simpa only [mul_one] using (inv_mul_lt_iff₀ hε).mp hi
  · intro h c hc
    filter_upwards [h (1/c) (by positivity)] with i hi
    exact (lt_div_iff₀' hc).mp hi

private theorem ev_le_pow (hs : Large s) (ε : Fam ℝ) :
    Ev (|x| ≤ s ^ ε * |y|) ↔
      (Ev (x ≠ 0) → Ev (y ≠ 0) ∧ Ev (Real.log x - Real.log y ≤ ε * Real.log s)) := by
  rw [← ev_le_exp]
  apply eventually_congr
  filter_upwards [hs.gt 0] with i hi
  rw [Real.rpow_def_of_pos hi, mul_comm (Real.log _) ε]

theorem price_subpower (hs : Large s) :
    x ≪[subpower s] y ↔ ∀ ε : ℝ, 0 < ε → Ev (|x| ≤ s ^ ε * |y|) := by
  simp only [ev_le_pow hs]
  constructor
  · exact fun h ε hε hx => ⟨(h hx).1, (h hx).2 hs ε hε⟩
  · exact fun h hx => ⟨(h 1 one_pos hx).1, fun _ ε hε => (h ε hε hx).2⟩

theorem saving_subpower (hs : Large s) :
    x ≪≪[subpower s] y ↔ ∃ ε : ℝ, 0 < ε ∧ Ev (s ^ ε * |x| < |y|) := by
  rw [Saving, price_subpower hs]
  simp [Ev]

theorem price_power (hs : Large s) :
    x ≪[power s] y ↔ ∃ c : ℝ, 0 < c ∧ Ev (|x| ≤ s ^ c * |y|) := by
  simp only [ev_le_pow hs]
  constructor
  · intro h
    by_cases hx : Ev (x ≠ 0)
    · obtain ⟨c, hc, he⟩ := (h hx).2 hs
      exact ⟨c, hc, fun _ => ⟨(h hx).1, he⟩⟩
    · exact ⟨1, one_pos, fun he => (hx he).elim⟩
  · rintro ⟨c, hc, h⟩ hx
    exact ⟨(h hx).1, fun _ => ⟨c, hc, (h hx).2⟩⟩

theorem saving_power (hs : Large s) :
    x ≪≪[power s] y ↔ ∀ c : ℝ, 0 < c → Ev (s ^ c * |x| < |y|) := by
  rw [Saving, price_power hs]
  simp [Ev]

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra
