module

public import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Box
public import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Arch
public import OAI.NumberTheory.Langlands.HighDigitsCount

/-!
# Schedules and estimates for sharp remainder counts
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits

open ArithmeticGeometry.Langlands

open _root_.NumberField Module

open Filter Topology

/-- Polynomial upper bound of degree k. -/
def Upper (f : ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (f n : ℝ) ≤ C * (n : ℝ) ^ k

/-- Polynomial lower bound of degree k along a filter. -/
def Lower (f : ℕ → ℕ) (k : ℕ) (l : Filter ℕ := atTop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in l, C * (n : ℝ) ^ k ≤ (f n : ℝ)

/-- Polynomial lower bound of degree k with bounded gaps. -/
def OftenLower (f : ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Often fun n => C * (n : ℝ) ^ k ≤ (f n : ℝ)

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {c : Codec E K} {R : ℝ}

/-- Parameters of the sharp count. -/
structure Schedule (c : Codec E K) (R : ℝ) where
  speed : ℝ
  ε : ℝ
  pos : 0 < speed
  pos' : 0 < ε
  one : 1 ≤ R
  slack : ε + speed * slope E K R < 1

namespace Schedule

variable (p : Schedule c R)

def j (n : ℕ) := ⌊p.speed * n⌋₊

def b (n : ℕ) := ⌊p.ε * n⌋₊

def d (n : ℕ) := p.b n + ⌈slope E K R * p.j n⌉₊

lemma top : Tendsto p.j atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop p.pos)

lemma j_le (n) : (p.j n : ℝ) ≤ p.speed * n := by
  have := p.pos
  exact Nat.floor_le (by positivity)

lemma le_j : ∀ᶠ n : ℕ in atTop, p.speed / 2 * n ≤ (p.j n : ℝ) := by
  filter_upwards [p.top.eventually (eventually_ge_atTop 1)] with n hn
  have hr : (1 : ℝ) ≤ p.j n := by exact_mod_cast hn
  rw [j] at *
  linarith [Nat.lt_floor_add_one (p.speed * n)]

include p in
lemma posR : 0 < R := zero_lt_one.trans_le p.one

include p in
lemma slope_nonneg : 0 ≤ slope E K R := by
  rw [slope_eq c]
  exact div_nonneg (Real.log_nonneg p.one) (Real.log_pos c.one_lt_base).le

lemma d_lower (n) : R ^ p.j n * c.base ^ p.b n ≤ c.base ^ p.d n := by
  have h := scale c p.one (P := 0) (b := p.b n) (d := p.d n) (j := p.j n) (.inr rfl)
  simpa using h

lemma d_upper (n) : c.base ^ p.d n ≤ c.base * R ^ p.j n * c.base ^ p.b n := by
  have hb := c.base_pos
  have hr := p.posR
  rw [d, pow_add, mul_comm _ (c.base ^ p.b n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_mul hb.ne' (by positivity), Real.log_pow,
    ← le_div_iff₀ (Real.log_pos c.one_lt_base),
    add_div, div_self (Real.log_pos c.one_lt_base).ne', mul_div_assoc,
    ← slope_eq, mul_comm (p.j n : ℝ), add_comm]
  exact (Nat.ceil_lt_add_one (mul_nonneg p.slope_nonneg (by positivity))).le

private lemma room (u v : ℕ → ℕ) {a : ℝ} (ha : 0 < a)
    (h : ∀ n : ℕ, a * (n : ℝ) + u n ≤ v n + 1) (A : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ k * c.base ^ u n < c.base ^ v n := by
  have hb := c.base_pos
  have pos := Real.one_lt_rpow c.one_lt_base ha
  have tend := (tendsto_pow_const_div_const_pow_of_one_lt k pos).const_mul (c.base * A)
  rw [mul_zero] at tend
  filter_upwards [tend.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change c.base * A * ((n : ℝ) ^ k / (c.base ^ a)^n) < 1 at hn
  rw [← mul_div_assoc, div_lt_one (by positivity)] at hn
  rw [← mul_lt_mul_iff_right₀ hb, ← mul_assoc, ← mul_assoc]
  refine (mul_lt_mul_of_pos_right hn (by positivity)).trans_le ?_
  have e := Real.rpow_le_rpow_of_exponent_le c.one_lt_base.le (h n)
  rw [Real.rpow_add hb, Real.rpow_add hb, Real.rpow_mul hb.le, Real.rpow_one] at e
  simp only [Real.rpow_natCast] at e
  rwa [mul_comm c.base]

lemma room_b (A : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ k < c.base ^ p.b n := by
  simpa using room (c := c) (fun _ => 0) p.b p.pos' (fun n => by
    rw [Nat.cast_zero, add_zero]
    exact (Nat.lt_floor_add_one _).le) A k

lemma room_d (A : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ k * c.base ^ p.d n < c.base ^ n := by
  refine room p.d (fun n => n) (sub_pos.mpr p.slack) (fun n => ?_) A k
  have he := p.pos'
  have h₁ := Nat.floor_le (show 0 ≤ p.ε * n by positivity)
  have h₂ := Nat.ceil_lt_add_one (mul_nonneg p.slope_nonneg (show (0 : ℝ) ≤ p.j n by positivity))
  have h₃ := mul_le_mul_of_nonneg_left (p.j_le n) p.slope_nonneg
  rw [d, b, Nat.cast_add]
  linarith

/-- The exponents taking a shifted joint return. -/
def recurrent (shift : ℕ) : Filter ℕ :=
  atTop ⊓ comap p.j (map (fun k => k + shift) returns)

lemma recur {shift : ℕ} {P : ℕ → Prop} (h : ∀ᶠ k in returns, P (k + shift)) :
    ∀ᶠ n in p.recurrent shift, P (p.j n) :=
  (show Tendsto p.j (p.recurrent shift) (map (fun k => k + shift) returns) from
    tendsto_comap.mono_left inf_le_right).eventually (eventually_map.mpr h)

private lemma hit (hs : p.speed ≤ 1) (L : ℕ) :
    ∃ M, ∀ n k, p.j n ≤ k → k ≤ p.j n + L →
      ∃ m, n ≤ m ∧ m ≤ n + M ∧ p.j m = k := by
  have hp := p.pos
  have step (m) : p.j (m+1) ≤ p.j m + 1 := by
    rw [j, j, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      ← Nat.floor_add_one (by positivity)]
    exact Nat.floor_mono (by linarith)
  obtain ⟨M, hM⟩ := (p.top.eventually (eventually_ge_atTop L)).exists
  refine ⟨M, fun n k h h' => ?_⟩
  have le : k ≤ p.j (n+M) := by
    refine h'.trans (Nat.le_floor ?_)
    rw [Nat.cast_add, Nat.cast_add, mul_add]
    exact add_le_add (p.j_le _) (((Nat.cast_le (α := ℝ)).mpr hM).trans (p.j_le M))
  clear hM
  induction M with
  | zero => exact ⟨n, le_rfl, by omega, le_antisymm h le⟩
  | succ M ih =>
    by_cases g : k ≤ p.j (n+M)
    · obtain ⟨m, a, b, e⟩ := ih g
      exact ⟨m, a, by omega, e⟩
    · have s : p.j (n+M.succ) ≤ _ := step (n+M)
      exact ⟨_, Nat.le_add_right n _, le_rfl, le_antisymm (s.trans (by omega)) le⟩

lemma often (hs : p.speed ≤ 1) {shift : ℕ} {P : ℕ → Prop}
    (h : ∀ᶠ n in p.recurrent shift, P n) : Often P := by
  obtain ⟨_, ha, _, hb, eq⟩ := mem_inf_iff.mp h
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp ha
  obtain ⟨U, hU, sub⟩ := mem_comap.mp hb
  obtain ⟨L, hL⟩ := often_returns (show ∀ᶠ k in returns, k + shift ∈ U from hU)
  obtain ⟨M, hm⟩ := p.hit hs (L+shift)
  refine ⟨a + M, fun n => ?_⟩
  obtain ⟨k, lo, hi, hk⟩ := hL (p.j (n+a))
  obtain ⟨m, h₁, h₂, e⟩ := hm (n+a) (k+shift) (by omega) (by omega)
  exact ⟨m, by omega, by omega, eq.ge ⟨ha _ (by omega), sub
    (show p.j m ∈ U by rwa [e])⟩⟩

variable {I : Type} [Fintype I] [Nonempty I]
    (r : Digits c) (a : ℕ → I → 𝓞 E)

def box (n : ℕ) : Box r I := ⟨p.b n, p.d n, a (p.j n)⟩

local notation "B" => p.box r a
local notation "Γ" => E →+* ℂ

def MaxUpper (s : (Γ) → ℕ) : Prop :=
  ∀ σ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    (B n).maximum σ ≤ C * ((p.j n : ℝ) ^ s σ * R ^ p.j n)

def MaxLower (s : (Γ) → ℕ) (l : Filter ℕ) : Prop :=
  ∀ σ, 0 < s σ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l,
    C * ((p.j n : ℝ) ^ s σ * R ^ p.j n) ≤ (B n).maximum σ

variable {p r a} {s : (E →+* ℂ) → ℕ} {l : Filter ℕ}

lemma MaxUpper.gain (h : p.MaxUpper r a s) (σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (B n).gain σ ≤ C * (n : ℝ) ^ s σ := by
  obtain ⟨C, hc, hm⟩ := h σ
  have hb := c.base_pos
  have hr := p.posR
  have hp := p.pos
  refine ⟨max 1 (C * p.speed ^ s σ), by positivity, ?_⟩
  filter_upwards [hm, eventually_ge_atTop 1] with n hn h₁
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le (le_max_left ..)
      (one_le_pow₀ (by exact_mod_cast h₁))
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (C * ((p.speed * n) ^ s σ * R ^ p.j n)) * c.base ^ p.b n := by
      refine mul_le_mul_of_nonneg_right (hn.trans ?_) (by positivity)
      gcongr
      exact p.j_le n
    _ = (C * p.speed ^ s σ * (n : ℝ) ^ s σ) * (R ^ p.j n * c.base ^ p.b n) := by ring
    _ ≤ _ :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
        (p.d_lower _) (by positivity) (by positivity)

lemma MaxLower.gain (hl : l ≤ atTop) (h : p.MaxLower r a s l) (σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in l, C * (n : ℝ) ^ s σ ≤ (B n).gain σ := by
  by_cases z : s σ = 0
  · exact ⟨1, one_pos, Eventually.of_forall fun n => by simpa [z] using (B n).gain_one σ⟩
  obtain ⟨C, hc, hm⟩ := h σ (Nat.pos_of_ne_zero z)
  have hb := c.base_pos
  have hr := p.posR
  have hp := p.pos
  refine ⟨C * (p.speed / 2) ^ s σ / c.base, by positivity, ?_⟩
  filter_upwards [hm, p.le_j.filter_mono hl] with n hn hj
  rw [← mul_le_mul_iff_left₀ (pow_pos hb (p.d n))]
  refine (mul_le_mul_of_nonneg_left (p.d_upper n) (by positivity)).trans ?_
  calc
    _ = C * ((p.speed / 2 * n) ^ s σ * R ^ p.j n) * c.base ^ p.b n := by
      rw [mul_pow (p.speed / 2)]
      field_simp
    _ ≤ (B n).maximum σ * c.base ^ p.b n := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hn) (by positivity)
      gcongr
    _ ≤ _ := (B n).maximum_mul σ

lemma MaxUpper.enough (h : p.MaxUpper r a s) :
    ∀ᶠ n in atTop, (B n).Enough n := by
  unfold Box.Enough
  rw [eventually_and, eventually_all, eventually_all]
  constructor
  · intro σ
    obtain ⟨C, _, hc⟩ := h.gain σ
    filter_upwards [hc, p.room_b C (s σ)] with n h₁ h₂ using h₁.trans h₂.le
  · intro σ
    obtain ⟨C, _, hc⟩ := h.gain σ
    have hr := r.pos
    have hb := c.base_pos
    filter_upwards [hc, p.room_d (2 * (((Fintype.card I : ℝ) + 1) * r.C * C))
      (s σ)] with n h₁ h₂
    refine lt_of_le_of_lt ?_ h₂
    conv_rhs => rw [mul_assoc 2, mul_assoc _ C, mul_assoc 2]
    change 2 * (_ * c.base ^ p.d n) ≤ _
    gcongr

lemma MaxUpper.upper (h : p.MaxUpper r a s) :
    Upper (fun n => (B n).count n) (∑ σ, s σ) := by
  obtain ⟨A, hA, bound⟩ := Box.upper I r
  choose C pos hC using h.gain
  refine ⟨A * ∏ σ, C σ, mul_pos hA (Finset.prod_pos fun _ _ => pos _), ?_⟩
  filter_upwards [eventually_all.mpr hC] with n hn
  rw [mul_assoc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact (bound _ _).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun σ _ => ((B n).gain_pos σ).le) (fun σ _ => hn σ)) hA.le)

lemma MaxLower.lower (hl : l ≤ atTop)
    (h : p.MaxLower r a s l) (u : p.MaxUpper r a s) :
    Lower (fun n => (B n).count n) (∑ σ, s σ) l := by
  obtain ⟨A, hA, bound⟩ := Box.lower I r
  choose C pos hC using h.gain hl
  refine ⟨(∏ σ, C σ) / A, div_pos (Finset.prod_pos fun _ _ => pos _) hA, ?_⟩
  filter_upwards [eventually_all.mpr hC, u.enough.filter_mono hl] with n hn hf
  rw [div_mul_eq_mul_div, div_le_iff₀' hA, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  exact (Finset.prod_le_prod₀ (fun σ _ => mul_nonneg (pos σ).le (by positivity))
    (fun σ _ => hn σ)).trans (bound _ _ hf)

end Schedule
end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits
