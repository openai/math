module

public import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Sharp

/-!
# Scales for Hankel recovery
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Hankel

open ArithmeticGeometry.Langlands

open Polynomial _root_.NumberField Module Filter Topology

structure Rate (f : ℕ → ℝ) (r : ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < f n
  lim : Tendsto (fun n => Real.log (f n) / n) atTop (𝓝 r)

namespace Rate

variable {f g : ℕ → ℝ} {r s : ℝ}

lemma lt (hf : Rate f r) (hg : Rate g s) (h : r < s) :
    ∀ᶠ n in atTop, f n < g n := by
  filter_upwards [hf.lim.eventually_lt hg.lim h, hf.pos, hg.pos,
    eventually_gt_atTop 0] with n a b c d
  exact (Real.log_lt_log_iff b c).mp ((div_lt_div_iff_of_pos_right (show (0:ℝ) < n by positivity)).mp a)

lemma le (hf : Rate f r) (hg : Rate g s) (h : ∀ᶠ n in atTop, f n ≤ g n) :
    r ≤ s := by
  by_contra! b
  obtain ⟨_, h, h'⟩ := (h.and (hg.lt hf b)).exists
  exact h'.not_ge h

lemma const {a : ℝ} (ha : 0 < a) : Rate (fun _ => a) 0 :=
  ⟨.of_forall fun _ => ha, tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop⟩

lemma mul (hf : Rate f r) (hg : Rate g s) :
    Rate (fun n => f n * g n) (r + s) := by
  refine ⟨?_, (hf.lim.add hg.lim).congr' ?_⟩
  · filter_upwards [hf.pos, hg.pos] with _ h h' using mul_pos h h'
  · filter_upwards [hf.pos, hg.pos] with _ h h'
    rw [Real.log_mul h.ne' h'.ne', add_div]

lemma const_mul {a : ℝ} (ha : 0 < a) (hf : Rate f r) :
    Rate (fun n => a * f n) r := by simpa using (const ha).mul hf

lemma pow (hf : Rate f r) (m : ℕ) :
    Rate (fun n => f n ^ m) (m * r) := by
  refine ⟨hf.pos.mono fun _ h => pow_pos h _, ?_⟩
  simpa only [Real.log_pow, mul_div_assoc] using hf.lim.const_mul (m : ℝ)

lemma geo {a : ℝ} (ha : 0 < a) : Rate (fun n => a ^ n) (Real.log a) := by
  refine ⟨.of_forall fun _ => pow_pos ha _, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.log_pow]
  field_simp

lemma prod_zero {ι : Type} (f : ι → ℕ → ℝ) (hf : ∀ i, Rate (f i) 0) (s : Finset ι) :
    Rate (fun n => ∏ i ∈ s, f i n) 0 := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const zero_lt_one
  | insert i s hi ih => simpa [hi] using (hf i).mul ih

lemma comp (hf : Rate f r) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop)
    (h : Tendsto (fun n => (v n : ℝ) / n) atTop (𝓝 s)) :
    Rate (fun n => f (v n)) (r * s) := by
  refine ⟨hv.eventually hf.pos, ((hf.lim.comp hv).mul h).congr' ?_⟩
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with n hn
  dsimp
  field_simp

lemma add (hf : Rate f r) (i : ℕ) : Rate (fun n => f (n+i)) r := by
  rw [← mul_one r]
  refine hf.comp (tendsto_add_atTop_nat i) ?_
  have h := (tendsto_const_nhds.div_atTop (a := (i : ℝ)) tendsto_natCast_atTop_atTop).const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Nat.cast_add, add_div, div_self (by positivity)]

end Rate

lemma upper_log {f : ℕ → ℕ} {k : ℕ} (h : Upper f k) (pos : ∀ n, 0 < f n) :
    Tendsto (fun n => Real.log (f n) / n) atTop (𝓝 0) := by
  obtain ⟨C, hc, bound⟩ := h
  have id' : Rate (fun n => (n : ℝ)) 0 :=
    ⟨tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop 0),
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop⟩
  have t := ((id'.pow k).const_mul hc).lim
  rw [mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · exact .of_forall fun n => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (pos n : 1 ≤ f n))) (by positivity)
  · exact bound.mono fun n hn => div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast pos n) hn) (by positivity)

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {c : Codec E K} {R : ℝ}
  {P : (integers K)[X]} {p : Schedule c R}

section
variable (p)

def v (j : ℕ) : ℕ := ⌈p.speed⁻¹ * j⌉₊

lemma v_top : Tendsto (v p) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (inv_pos.mpr p.pos))

lemma v_lim : Tendsto (fun j => (v p j : ℝ) / j) atTop (𝓝 p.speed⁻¹) :=
  (tendsto_nat_ceil_mul_div_atTop (inv_pos.mpr p.pos).le).comp tendsto_natCast_atTop_atTop

lemma v_mono : Monotone (v p) :=
  fun _ _ h => Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (by exact_mod_cast h) (inv_pos.mpr p.pos).le)

lemma j_v (hs : p.speed ≤ 1) (j : ℕ) : p.j (v p j) = j := by
  have hp := p.pos
  have l := mul_le_mul_of_nonneg_left (Nat.le_ceil (p.speed⁻¹ * j)) hp.le
  have u := mul_lt_mul_of_pos_left
    (Nat.ceil_lt_add_one (show 0 ≤ p.speed⁻¹ * j by positivity)) hp
  rw [mul_add, mul_one] at u
  rw [mul_inv_cancel_left₀ hp.ne'] at l u
  exact Nat.floor_eq_on_Ico _ _ ⟨l, u.trans_le (add_le_add le_rfl hs)⟩

def baseRate := Real.log c.base * p.speed⁻¹

lemma baseRate_pos : 0 < baseRate p :=
  mul_pos (Real.log_pos c.one_lt_base) (inv_pos.mpr p.pos)

lemma spacingRate : Rate (fun j => c.base ^ v p j) (baseRate p) :=
  (Rate.geo c.base_pos).comp (v_top _) (v_lim _)

def B (j : ℕ) := c.base ^ p.b (v p j)

def D (r : Digits c) (j : ℕ) := (2 * r.C * c.base) * (R ^ j * B p j)

def bRate := p.ε * baseRate p

def dRate := Real.log R + bRate p

lemma bRate_pos : 0 < bRate p := mul_pos p.pos' (baseRate_pos _)

lemma B_pos (j) : 0 < B p j := pow_pos c.base_pos _

lemma B_rate : Rate (B p) (bRate p) := by
  have t : Rate (fun n => c.base ^ p.b n) (p.ε * Real.log c.base) := by
    refine ⟨.of_forall fun _ => pow_pos c.base_pos _, ?_⟩
    simp_rw [Real.log_pow, mul_div_right_comm _ (Real.log _)]
    exact ((tendsto_nat_floor_mul_div_atTop p.pos'.le).comp tendsto_natCast_atTop_atTop).mul_const _
  rw [bRate, baseRate, ← mul_assoc]
  exact t.comp (v_top _) (v_lim _)

lemma B_mono : Monotone (B p) := fun _ _ h =>
  pow_le_pow_right₀ c.one_lt_base.le (Nat.floor_mono (mul_le_mul_of_nonneg_left
    (by exact_mod_cast v_mono p h) p.pos'.le))

variable (r : Digits c)

lemma D_rate : Rate (D p r) (dRate p) :=
  ((Rate.geo p.posR).mul (B_rate p)).const_mul (mul_pos (mul_pos two_pos r.pos) c.base_pos)

lemma D_pos (j) : 0 < D p r j :=
  mul_pos (mul_pos (mul_pos two_pos r.pos) c.base_pos) (mul_pos (pow_pos p.posR _) (B_pos _ _))

lemma D_mono : Monotone (D p r) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ p.one h) (B_mono p h)
    (B_pos _ _).le (pow_pos p.posR _).le) (mul_pos (mul_pos two_pos r.pos) c.base_pos).le

lemma bound (hs : p.speed ≤ 1) (j) :
    2 * (r.C * c.base ^ p.d (v p j)) ≤ D p r j := by
  have h := p.d_upper (v p j)
  rw [j_v p hs] at h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h r.pos.le) two_pos.le).trans ?_
  exact le_of_eq (by unfold D B; ring)

end

variable (K) in
def q := ((resChar K).val : ℝ)

variable (K) in
lemma logq_pos : 0 < Real.log (q K) :=
  Real.log_pos (by unfold q; exact_mod_cast (resChar K).property.one_lt)

variable (P) in
def ν := -Real.log ‖(P.coeff 0 : K)‖ / Real.log (q K)

variable (p P) in
structure Setting : Prop where
  monic : P.Monic
  deg : 0 < P.natDegree
  ne : P.coeff 0 ≠ 0
  slow : p.speed ≤ 1
  arch : (P.natDegree + 1 : ℝ) * (p.ε + p.speed * slope E K R) < 1
  localBound : p.speed * ν P < 1

lemma Setting.room (h : Setting P p) :
    (P.natDegree + 1 : ℝ) * dRate p < baseRate p := by
  have e : dRate p = (p.ε + p.speed * slope E K R) * baseRate p := by
    have := Real.log_pos c.one_lt_base
    have := p.pos
    rw [slope_eq c]
    unfold dRate bRate baseRate
    field_simp
    ring
  rw [e, ← mul_assoc]
  simpa only [one_mul] using mul_lt_mul_of_pos_right h.arch (baseRate_pos p)

lemma Setting.uniqueRoom (h : Setting P p) :
    dRate p + bRate p < baseRate p := by
  have d : bRate p ≤ dRate p := le_add_of_nonneg_left (Real.log_nonneg p.one)
  have m : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast h.deg
  refine lt_of_le_of_lt ?_ h.room
  nlinarith [bRate_pos p]

lemma Setting.loss_pos (h : Setting P p) : 0 < ‖(P.coeff 0 : K)‖ :=
  norm_pos_iff.mpr fun e => h.ne (Subtype.ext e)

lemma Setting.precRoom (h : Setting P p) {f} (hf : Rate f 0) :
    ∃ a : ℝ, 0 < a ∧ a < ‖(P.coeff 0 : K)‖ ∧
      ∀ᶠ j in atTop, f j * (q K ^ v p j)⁻¹ < a ^ j := by
  have e : Real.log ((q K)⁻¹) * p.speed⁻¹ < Real.log ‖(P.coeff 0 : K)‖ := by
    rw [Real.log_inv, ← div_eq_mul_inv, div_lt_iff₀ p.pos]
    have h₀ := h.localBound
    rw [ν, ← mul_div_assoc, div_lt_iff₀ (logq_pos _)] at h₀
    linarith
  obtain ⟨r, lo, hi⟩ := exists_between e
  refine ⟨Real.exp r, Real.exp_pos _, (Real.lt_log_iff_exp_lt h.loss_pos).mp hi, ?_⟩
  have qpos : 0 < q K := by unfold q; exact_mod_cast (resChar K).property.pos
  simp_rw [← inv_pow]
  exact (hf.mul ((Rate.geo (inv_pos.mpr qpos)).comp (v_top p) (v_lim p))).lt
    (Rate.geo (Real.exp_pos r)) (by rwa [zero_add, Real.log_exp])

end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Hankel
