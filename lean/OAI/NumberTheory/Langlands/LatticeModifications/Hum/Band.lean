module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Billing

/-!
# Shift parameters

The quantity `margin` is the low-density target when a print on the
parameter is about to be probed. Probe in the inner `tip` fraction of
the parameter simplex. Test on a height mesh of `n` intervals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open Crystal
open scoped BigOperators

namespace Order

variable {d : ℕ} (o : Order d)

def margin := min o.T.δ (o.e / 4)
def tip := min (o.e / (8 * d)) (1 / 2)
def n := max 4 ⌈12 / o.e⌉₊
def step : ℝ := o.h / o.n
def t (i : ℕ) : ℝ := i * o.step

lemma margin_pos : 0 < o.margin :=
  lt_min o.T.δ_pos (by linarith [o.e_pos])

lemma tip_pos : 0 < o.tip :=
  lt_min (div_pos o.e_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr o.pos))) (by norm_num)

lemma tip_half : o.tip ≤ 1 / 2 := min_le_right ..

lemma tip_small : 2 * d * o.tip ≤ o.e / 4 := by
  have h : o.tip ≤ o.e / (8 * d) := min_le_left ..
  linarith [(le_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr o.pos))).mp h]

lemma four_le : 4 ≤ o.n := le_max_left ..

lemma n_pos : 0 < o.n := by have := o.four_le; omega

lemma step_pos : 0 < o.step := div_pos o.width (Nat.cast_pos.mpr o.n_pos)

lemma step_small : 3 * o.step ≤ (o.e / 4) * o.h := by
  have hn : 12 / o.e ≤ o.n :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  rw [div_le_iff₀ o.e_pos] at hn
  rw [step, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr o.n_pos)]
  linarith [mul_le_mul_of_nonneg_right hn o.width.le]

@[simp] lemma t_zero : o.t 0 = 0 := by simp [t]

@[simp] lemma t_n : o.t o.n = o.h := by
  rw [t, step, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr o.n_pos.ne')]

lemma strict_t : StrictMono o.t :=
  fun _ _ h => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) o.step_pos

lemma t_succ (i) : o.t (i + 1) = o.t i + o.step := by simp [t, add_mul]

lemma t_nonneg (i) : 0 ≤ o.t i :=
  o.t_zero ▸ o.strict_t.monotone (Nat.zero_le _)

lemma t_le {i} (hi : i ≤ o.n) : o.t i ≤ o.h :=
  (o.strict_t.monotone hi).trans_eq o.t_n

lemma step_thresh :
    o.thresh = o.step * (o.u * (o.margin / 2 * vol d (o.tip * o.b))) := by
  unfold thresh allowance margin tip vol step n
  rw [mul_pow]
  ring

/-- Full available mass in depth t. -/
def mass (p : ℝ) := o.u * vol d p

lemma mass_zero : o.mass 0 = 0 := by simp [mass, vol, zero_pow o.pos.ne']

end Order

lemma vol_mono {d : ℕ} {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : vol d r ≤ vol d s :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hrs _) (Nat.cast_nonneg _)

private lemma d_lower {l r : ℝ} (hl : 0 ≤ l) (hle : l ≤ r) (n : ℕ) :
    r ^ n * (r - l) ≤ r ^ (n+1) - l ^ (n+1) := by
  rw [pow_succ, pow_succ, mul_sub]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hle n) hl)

private lemma d_upper {l r : ℝ} (hl : 0 ≤ l) (hle : l ≤ r) (n : ℕ) :
    r ^ (n+1) - l ^ (n+1) ≤ (n+1 : ℝ) * r ^ n * (r - l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_right ih (hl.trans hle)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hle (n+1))
      (sub_nonneg.mpr hle)
    push_cast
    simp only [pow_succ] at h₁ h₂ ⊢
    linarith

lemma boundary {d : ℕ} (hd : 0 < d) {l r t κ : ℝ}
    (hl : 0 ≤ l) (ht : l ≤ t) (hr : t ≤ r) (hκ : 0 ≤ κ) (h : r - t ≤ κ * (r - l)) :
    vol d r - vol d t ≤ d * κ * (vol d r - vol d l) := by
  unfold vol
  rw [← sub_div, ← sub_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  obtain _|n := d
  · omega
  push_cast
  have hr0 := hl.trans (ht.trans hr)
  calc
    _ ≤ _ := d_upper (hl.trans ht) hr n
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((n : ℝ) + 1) * κ * (r ^ n * (r - l)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (d_lower hl (ht.trans hr) n) (by positivity)


/-- A jet-price band of length comparable to the low aperture b. -/
structure Belt {d : ℕ} (o : Order d) where
  l : ℝ
  r : ℝ
  first : 0 ≤ l
  last : r ≤ o.C
  wide : o.b / 2 ≤ r - l
  narrow : r ≤ l + o.b

namespace Belt

variable {d : ℕ} {o : Order d} (b : Belt o)

lemma lr : b.l < b.r := by linarith [b.wide, o.b_pos]

lemma pos : 0 < b.r := b.first.trans_lt b.lr

lemma ends : b.r + o.b ≤ o.L :=
  (add_le_add b.last le_rfl).trans o.room

lemma le : b.r ≤ o.L := b.last.trans o.C_le

def area : ℝ := vol d b.r - vol d b.l

lemma area_nonneg : 0 ≤ b.area := sub_nonneg.mpr (vol_mono b.first b.lr.le)

def mass : ℝ := o.u * b.area

lemma mass_nonneg : 0 ≤ b.mass := mul_nonneg o.unit b.area_nonneg

lemma mass_eq : b.mass = o.mass b.r - o.mass b.l := mul_sub ..

/-- Inner probing boundary. -/
def inner : ℝ := b.r - o.tip * o.b

lemma le_inner : b.l ≤ b.inner := by
  unfold inner
  linarith [b.wide, mul_le_mul_of_nonneg_right o.tip_half o.b_pos.le]

lemma inner_lt : b.inner < b.r := sub_lt_self _ (mul_pos o.tip_pos o.b_pos)

lemma omitted : vol d b.r - vol d b.inner ≤ o.e / 4 * b.area := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right o.tip_small b.area_nonneg)
  rw [mul_comm 2, mul_assoc (d : ℝ)]
  apply boundary o.pos b.first b.le_inner b.inner_lt.le (by have := o.tip_pos; positivity)
  unfold inner
  linarith [mul_le_mul_of_nonneg_right b.wide o.tip_pos.le]

/-- Enough mesh control if discrepancy is nonincreasing across every belt. -/
lemma telescope (f : ℝ → ℝ) (move : ∀ b : Belt o, f b.r ≤ f b.l) :
    f o.C ≤ f 0 := by
  suffices ∀ n : ℕ, ∀ r, r ≤ o.C → o.b / 2 ≤ r → r ≤ n * (o.b / 2) → f r ≤ f 0 by
    have hb : 0 < o.b / 2 := half_pos o.b_pos
    obtain ⟨n, hn⟩ := exists_nat_gt (o.C / (o.b / 2))
    exact this n _ le_rfl (by linarith [o.b_le]) ((div_lt_iff₀ hb).mp hn).le
  intro n
  induction n with
  | zero =>
    push_cast
    intro r _ hlo h
    linarith [o.b_pos]
  | succ n ih =>
    push_cast
    intro r hr hlo h
    rcases le_total r o.b with e|e
    · exact move ⟨0, r, le_rfl, hr, by linarith, by linarith⟩
    · have := o.b_pos
      trans f (r - o.b / 2)
      · exact move ⟨_, _, by linarith, hr, by linarith, by linarith⟩
      exact ih _ (by linarith) (by linarith) (by linarith)

end Belt
end OAI.NumberTheory.Langlands.LatticeModifications.Hum
