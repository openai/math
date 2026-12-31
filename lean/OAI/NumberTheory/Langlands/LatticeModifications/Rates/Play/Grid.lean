module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play

/-!
# Rounding temperatures in a circuit

We can round all temperatures using a common monotone grid; later we'll
take limits of both upper and lower bill calculations. Also, lemmas
tracking available precision through a move.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play

open Digit
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
variable {V : Type*} [AddCommGroup V] [Module (AinfC p) V]
variable {ι : Type*}
open Filter Topology

def temp (p : ℕ) (s : ℝ) (q : ℚ) := s * (q * logP p)

@[simp] theorem temp_zero (p : ℕ) (s : ℝ) : temp p s 0 = 0 := by
  simp [temp]

theorem temp_add (p : ℕ) (s : ℝ) (q q' : ℚ) :
    temp p s (q + q') = temp p s q + temp p s q' := by
  simp [temp, add_mul, mul_add]

theorem temp_sub (p : ℕ) (s : ℝ) (q q' : ℚ) :
    temp p s (q - q') = temp p s q - temp p s q' := by
  simp [temp, sub_mul, mul_sub]

variable {s : ℝ}

theorem temp_strictMono (hs : 0 < s) : StrictMono (temp p s) := fun _ _ h ↦
  mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (Rat.cast_lt.mpr h) (logP_pos p)) hs

/-- Common monotone grid approximating temperatures. -/
structure Grid (p : ℕ) (s : ℝ) where
  val : ℕ → ℝ → ℚ
  pos : 0 < s
  mono n : Monotone (val n)
  zero n : val n 0 = 0
  tends t : Tendsto (fun n ↦ temp p s (val n t)) atTop (𝓝 t)

namespace Grid

private def down (n : ℕ) (v : ℝ) : ℚ :=
  ⌊v * (n + 1)⌋ / (n+1)

private theorem down_le (n : ℕ) (v : ℝ) : (down n v : ℝ) ≤ v := by
  unfold down
  push_cast
  exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)

private theorem down_tends (v : ℝ) : Tendsto (fun n ↦ (down n v : ℝ)) atTop (𝓝 v) := by
  have lim : Tendsto (fun n : ℕ ↦ v - 1 / (n + 1)) atTop (𝓝 v) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := v)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds ?_ (fun n ↦ down_le n v)
  intro n
  unfold down
  push_cast
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
  exact (Int.lt_floor_add_one _).le

theorem exists_lower (hs : 0 < s) : ∃ g : Grid p s, ∀ n t, temp p s (g.val n t) ≤ t := by
  have hp := logP_pos p
  let v (t : ℝ) := (t/s)/(logP p)
  have eq (t : ℝ) : s * (v t * logP p) = t := by
    unfold v
    rw [div_mul_cancel₀ _ hp.ne', mul_div_cancel₀ _ hs.ne']
  have tends (t) := eq t ▸ ((down_tends (v t)).mul_const (logP p)).const_mul s
  refine ⟨⟨fun n t ↦ down n (v t), hs, ?_, ?_, tends⟩, ?_⟩
  · intro n x y h
    change down n (v x) ≤ down n (v y)
    unfold down v
    gcongr
  · intro n; simp [down, v]
  · intro n t
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (down_le n (v t)) hp.le) hs.le).trans_eq (eq t)

theorem exists_upper (hs : 0 < s) : ∃ g : Grid p s, ∀ n t, t ≤ temp p s (g.val n t) := by
  obtain ⟨g,low⟩ := exists_lower (p := p) hs
  refine ⟨⟨fun n t ↦ -g.val n (-t), hs,
      fun n _ _ h ↦ neg_le_neg (g.mono n (neg_le_neg h)),
      fun n ↦ by rw [neg_zero, g.zero, neg_zero],
      fun t ↦ ?_⟩, ?_⟩
  · simpa only [temp, Rat.cast_neg, neg_mul, mul_neg, neg_neg] using (g.tends (-t)).neg
  · intro n t
    change _ ≤ temp p s (-g.val n (-t))
    simpa only [temp, Rat.cast_neg, neg_mul, mul_neg, neg_neg] using neg_le_neg (low n (-t))

end Grid

/-- Precision asked of one row. Note the zero exception. -/
structure Ask (p : ℕ) (s w : ℝ) (d : ℚ) : Prop where
  nn : 0 ≤ d
  lt : d = 0 ∨ temp p s d < w

section
variable {u v w : ℝ} {d : ℚ}

omit [Fact p.Prime] in
theorem Ask.mono (h : Ask p s u d) (hu : u ≤ v) : Ask p s v d :=
  ⟨h.nn, h.lt.imp_right (fun l ↦ l.trans_le hu)⟩

theorem Ask.zero (h : Ask p s u d) (hs : 0 < s) (w : u ≤ 0) : d = 0 := by
  refine h.lt.resolve_right (not_lt.mpr (w.trans ?_))
  rw [← temp_zero p s]
  exact (temp_strictMono hs).monotone h.nn

omit [Fact p.Prime] in
theorem Ask.shift (h : Ask p s u d) (h₁ : v + u ≤ w) (h₂ : v < w) :
    v + temp p s d < w := by
  rcases h.lt with rfl|l
  · rwa [temp_zero, add_zero]
  exact (by gcongr : v + temp p s d < v + u).trans_le h₁

/-- Reserve a fixed amount of precision to fund a variable rational heat step. -/
theorem reserve (hs : 0 < s) {q : ℕ → ℚ} {δ : ℝ}
    (nn : ∀ n, 0 ≤ q n + d)
    (lim : Tendsto (fun n ↦ temp p s (q n)) atTop (𝓝 δ))
    (hw : δ + temp p s d < w) :
    ∃ e, Ask p s w e ∧ ∀ᶠ n in atTop, q n + d ≤ e := by
  obtain ⟨t,l,u⟩ := exists_between hw
  obtain ⟨g, -⟩ := Grid.exists_lower (p := p) hs
  obtain ⟨m,lo,up⟩ := ((g.tends t).eventually (Ioo_mem_nhds l u)).exists
  let e := g.val m t
  have ev : ∀ᶠ n in atTop, q n + d ≤ e := by
    filter_upwards [(lim.add_const _).eventually (gt_mem_nhds lo)] with n hn
    rw [← (temp_strictMono (p := p) hs).le_iff_le, temp_add]
    exact hn.le
  obtain ⟨n,hn⟩ := ev.exists
  exact ⟨e, ⟨(nn n).trans hn, .inr up⟩, ev⟩

end

/-- Demands array. -/
def Asks (s : ℝ) (x : ι → Tile p V) (d : ι → ℚ) : Prop :=
  ∀ i, Ask p s (x i).w (d i)

theorem Asks.zero (s : ℝ) (x : ι → Tile p V) : Asks s x 0 :=
  fun _ ↦ ⟨le_rfl, .inl rfl⟩

variable {x y : ι → Tile p V} {d : ι → ℚ}

theorem Asks.nn (h : Asks s x d) : 0 ≤ d := fun i ↦ (h i).nn

section

variable [DecidableEq ι] {i j : ι} {δ : ℝ} {q : ℕ → ℚ}

/-- Reserve at one row or two, using the same precision for both. -/
theorem Asks.extend (h : Asks s y d) (hs : 0 < s)
    (nn : ∀ n, 0 ≤ q n) (lim : Tendsto (fun n ↦ temp p s (q n)) atTop (𝓝 δ))
    (width : δ + (y j).w ≤ min (x i).w (x j).w)
    (strict : δ < min (x i).w (x j).w)
    (cover : i = j ∨ ∀ᶠ n in atTop, d i ≤ q n)
    (same : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    ∃ D, Asks s x D ∧ D i = D j ∧
      ∀ᶠ n in atTop, (Pi.single j (q n) : ι → ℚ) + d ≤ D := by
  obtain ⟨e,he,ev⟩ := reserve hs (fun n ↦ add_nonneg (nn n) (h j).nn)
    lim ((h j).shift width strict)
  let D (k : ι) := if k = i ∨ k = j then e else d k
  have Di : D i = e := ite_eq_left (.inl rfl)
  have Dj : D j = e := ite_eq_left (.inr rfl)
  refine ⟨D, fun k ↦ ?_, Di.trans Dj.symm, ?_⟩
  · by_cases hi : k = i
    · subst k; rw [Di]; exact he.mono (min_le_left ..)
    by_cases hj : k = j
    · subst k; rw [Dj]; exact he.mono (min_le_right ..)
    unfold D
    rw [same k hi hj, ite_eq_right (not_or.mpr ⟨hi,hj⟩)]
    exact h k
  have cv : ∀ᶠ n in atTop, d i ≤ q n + d j := by
    rcases cover with rfl | hc
    · exact .of_forall fun n ↦ le_add_of_nonneg_left (nn n)
    filter_upwards [hc] with n hn using hn.trans (le_add_of_nonneg_right (h j).nn)
  filter_upwards [ev,cv] with n hn u
  intro k
  rw [Pi.add_apply]
  by_cases hj : k = j
  · subst k; rwa [Pi.single_eq_same, Dj]
  rw [Pi.single_eq_of_ne hj, zero_add]
  by_cases hi : k = i
  · subst k; rw [Di]; exact u.trans hn
  unfold D
  rw [ite_eq_right (not_or.mpr ⟨hi,hj⟩)]

end

namespace Grid

variable (g : Grid p s)

/-- Rounded depths for a tile array. -/
def depths (x : ι → Tile p V) (n : ℕ) (i : ι) : ℚ :=
  g.val n (x i).t

theorem nn {x : ι → Tile p V} (h : ∀ i, 0 ≤ (x i).t) (n) :
    0 ≤ g.depths x n := fun i ↦
  (g.zero n).symm.trans_le (g.mono n (h i))

theorem eq (h : ∀ i, (x i).t = (y i).t) : g.depths x = g.depths y :=
  funext fun n ↦ funext fun i ↦ congrArg (g.val n) (h i)

theorem step [DecidableEq ι] {j : ι} {δ : ℝ}
    (hx : ∀ i, 0 ≤ (x i).t) (nn : 0 ≤ δ)
    (inc : (y j).t = (x j).t + δ)
    (same : ∀ k, k ≠ j → (y k).t = (x k).t) :
    (∀ i, 0 ≤ (y i).t) ∧ ∃ q : ℕ → ℚ,
      (∀ n, 0 ≤ q n) ∧
      Tendsto (fun n ↦ temp p s (q n)) atTop (𝓝 δ) ∧
      ∀ n, g.depths y n = g.depths x n + Pi.single j (q n) := by
  have mono : (x j).t ≤ (y j).t :=
    (le_add_of_nonneg_right nn).trans_eq inc.symm
  refine ⟨fun i ↦ ?_, fun n ↦ g.val n (y j).t - g.val n (x j).t,
    fun n ↦ sub_nonneg.mpr (g.mono n mono), ?_, fun n ↦ ?_⟩
  · by_cases hi : i = j
    · subst i; exact (hx j).trans mono
    rw [same i hi]; exact hx i
  · simp only [temp_sub]
    have e : (y j).t - (x j).t = δ := by rw [inc, add_sub_cancel_left]
    exact e ▸ ((g.tends _).sub (g.tends _))
  · funext k
    unfold depths
    by_cases hk : k = j
    · subst k; rw [Pi.add_apply, Pi.single_eq_same, add_sub_cancel]
    rw [Pi.add_apply, Pi.single_eq_of_ne hk, add_zero, same k hk]

end Grid

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play
