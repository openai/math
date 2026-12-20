module
public import OAI.NumberTheory.RankCircuits.XL.North.Rise
public import OAI.NumberTheory.RankCircuits.XL.North.Current

/-! Residue and graded Galois action. -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

lemma v_p_norm : v p (p : ℕ) = ‖((p : ℕ) : QL p)‖ := by
  simpa using v_pour p (p : ℕ)

lemma v_p : v p (p : ℕ) = ((p : ℕ) : ℝ)⁻¹ := (v_p_norm p).trans (norm_p p)

lemma v_p_pos : 0 < v p (p : ℕ) := v_p_norm p ▸ norm_p_pos p

lemma v_p_lt_one : v p (p : ℕ) < 1 := v_p_norm p ▸ norm_p_lt_one p

variable {x y : ℂ}

lemma v_sub_le (x y : ℂ) : v p (x - y) ≤ max (v p x) (v p y) := by
  simpa using v_triangle p x 0 y

lemma v_bound (x y : ℂ) : v p y ≤ max (v p x) (v p (x-y)) := by
  simpa using v_sub_le p x (x-y)

lemma v_close (h : v p (x-y) < v p x) : v p y = v p x := by
  apply le_antisymm ((v_bound p x y).trans (max_le le_rfl h.le))
  have := v_bound p y x
  rw [v_sub_rev, le_max_iff] at this
  exact this.resolve_right h.not_ge

/-- Reduction on the integers. Zero elsewhere. -/
def rem (x : ℂ) : kL p := small p (approx p x one_pos).choose

lemma rem_close {z : QL p} (h : v p (x - pour p z) < 1) : rem p x = small p z := by
  unfold rem
  apply small_of_close
  rw [← v_pour, map_sub]
  refine (v_triangle p _ x _).trans_lt (max_lt ?_ h)
  rw [v_sub_rev]
  exact (approx p x one_pos).choose_spec

lemma rem_pour (z : QL p) : rem p (pour p z) = small p z := rem_close p (by simp)

lemma rem_arch (x : QB) : rem p (arch x) = small p (via p x) := by rw [← pour_via p, rem_pour]

lemma rem_eq_of_close (h : v p (x - y) < 1) : rem p x = rem p y := by
  obtain ⟨z,hz⟩ := approx p y one_pos
  rw [rem_close p hz]
  exact rem_close p ((v_triangle p _ y _).trans_lt (max_lt h hz))

lemma rem_ne_zero : rem p x ≠ 0 ↔ v p x = 1 := by
  obtain ⟨z,hz⟩ := approx p x one_pos
  rw [rem_close p hz, small_ne_zero, ← v_pour]
  constructor
  · intro h
    rw [v_close p (y := x) (x := pour p z) (by rwa [h, v_sub_rev]), h]
  · intro h
    rw [v_close p (by rwa [h]), h]

lemma rem_out (h : ¬ v p x ≤ 1) : rem p x = 0 :=
  not_ne_iff.mp fun hn => h ((rem_ne_zero p).mp hn).le

lemma rem_zero_iff (h : v p x ≤ 1) : rem p x = 0 ↔ v p x < 1 := by
  rw [← not_ne_iff, rem_ne_zero]
  exact ⟨lt_of_le_of_ne h, ne_of_lt⟩

@[simp] lemma rem_zero : rem p 0 = 0 := by simpa using rem_pour p 0
@[simp] lemma rem_one : rem p 1 = 1 := by simpa using rem_pour p 1
@[simp] lemma rem_natCast (n : ℕ) : rem p n = n := by simpa using rem_pour p n
@[simp] lemma rem_intCast (n : ℤ) : rem p n = n := by simpa using rem_pour p n

@[simp] lemma rem_neg (x : ℂ) : rem p (-x) = -rem p x := by
  obtain ⟨z,hz⟩ := approx p x one_pos
  rw [rem_close p hz, ← small_neg]
  apply rem_close
  rwa [map_neg, neg_sub_neg, v_sub_rev]

private lemma approx₁ (hx : v p x ≤ 1) :
    ∃ z, v p (x - pour p z) < 1 ∧ ‖z‖ ≤ 1 := by
  obtain ⟨z,hz⟩ := approx p x one_pos
  exact ⟨z,hz,by rw [← v_pour]; exact (v_bound p ..).trans (max_le hx hz.le)⟩

lemma rem_add (hx : v p x ≤ 1) (hy : v p y ≤ 1) :
    rem p (x+y) = rem p x + rem p y := by
  obtain ⟨z,hz,bz⟩ := approx₁ p hx
  obtain ⟨w,hw,bw⟩ := approx₁ p hy
  rw [rem_close p hz, rem_close p hw, ← small_add p bz bw]
  apply rem_close
  rw [map_add, add_sub_add_comm]
  exact (v_nonarch p ..).trans_lt (max_lt hz hw)

lemma rem_sub (hx : v p x ≤ 1) (hy : v p y ≤ 1) :
    rem p (x-y) = rem p x - rem p y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, rem_add p hx (by simpa using hy), rem_neg]

lemma rem_eq_iff (hx : v p x ≤ 1) (hy : v p y ≤ 1) :
    rem p x = rem p y ↔ v p (x-y) < 1 := by
  rw [← sub_eq_zero, ← rem_sub p hx hy]
  exact rem_zero_iff p ((v_sub_le p ..).trans (max_le hx hy))

lemma rem_mul (hx : v p x ≤ 1) (hy : v p y ≤ 1) :
    rem p (x*y) = rem p x * rem p y := by
  obtain ⟨z,hz,bz⟩ := approx₁ p hx
  obtain ⟨w,hw,bw⟩ := approx₁ p hy
  rw [rem_close p hz, rem_close p hw, ← small_mul p bz bw]
  apply rem_close
  rw [map_mul]
  apply (v_triangle p _ (pour p z * y) _).trans_lt
  rw [← sub_mul, ← mul_sub, map_mul, map_mul, v_pour]
  exact max_lt ((mul_le_of_le_one_right ((v p).nonneg _) hy).trans_lt hz)
    ((mul_le_of_le_one_left ((v p).nonneg _) bz).trans_lt hw)

lemma rem_mul_unit (x : ℂ) (hy : v p y = 1) :
    rem p (x*y) = rem p x * rem p y := by
  by_cases hx : v p x ≤ 1
  · exact rem_mul p hx hy.le
  rw [rem_out p hx, zero_mul]
  exact rem_out p (by rwa [map_mul, hy, mul_one])

@[simp] lemma rem_pow (x : ℂ) (n : ℕ) : rem p (x ^ n) = rem p x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : v p x ≤ 1
    · rw [pow_succ, pow_succ, rem_mul, ih]
      · rw [map_pow]
        exact pow_le_one₀ ((v p).nonneg _) h
      · exact h
    rw [rem_out p h, zero_pow (by omega)]
    exact rem_out p (by rw [map_pow]; exact (one_lt_pow₀ (lt_of_not_ge h) (by omega)).not_ge)

@[simp] lemma rem_inv (x : ℂ) : rem p x⁻¹ = (rem p x)⁻¹ := by
  by_cases h : v p x = 1
  · have hx : x ≠ 0 := (v p).pos_iff.mp (by rw [h]; exact one_pos)
    apply eq_inv_of_mul_eq_one_left
    rw [← rem_mul_unit p _ h, inv_mul_cancel₀ hx, rem_one]
  have : rem p x = 0 := not_ne_iff.mp (mt (rem_ne_zero p).mp h)
  rw [this, inv_zero, ← not_ne_iff, rem_ne_zero, map_inv₀, inv_eq_one]
  exact h

lemma rem_div_unit (x : ℂ) (hy : v p y = 1) :
    rem p (x/y) = rem p x / rem p y := by
  rw [div_eq_mul_inv, rem_mul_unit p x (by simp [hy]), rem_inv, div_eq_mul_inv]

/-- Residue ring homomorphism for integral families. -/
@[expose] def leftover {A : Type*} [Ring A] (f : A →+* ℂ) (h : ∀ x, v p (f x) ≤ 1) : A →+* kL p where
  toFun x := rem p (f x)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by rw [map_add, rem_add p (h x) (h y)]
  map_mul' x y := by rw [map_mul, rem_mul p (h x) (h y)]

lemma rem_surj (a : kL p) : ∃ x ∈ snow p, v p x ≤ 1 ∧ rem p x = a := by
  obtain rfl | h := eq_or_ne a 0
  · exact ⟨0, by simp⟩
  obtain ⟨n,hn,ha⟩ := residue_torsion p h
  obtain ⟨z,e,hz⟩ := lift_root p ha hn
  have he := (rem_pour p z).trans e
  exact ⟨_, pour_mem_snow p (fun _ hg => inertia_root p hg hz hn),
    ((rem_ne_zero p).mp (by rwa [he])).le, he⟩

lemma rem_rise (g : GLoc p) (x : ℂ) : rem p (rise p g x) = air p g (rem p x) := by
  obtain ⟨z,hz⟩ := approx p x one_pos
  rw [rem_close p hz, air_small]
  exact rem_close p (by rwa [← rise_pour, ← map_sub, v_rise])

lemma rem_inertia {g : GLoc p} (hg : g ∈ inertia p) (x : ℂ) :
    rem p (rise p g x) = rem p x := by rw [rem_rise, (air_eq_one p).mpr hg]; rfl

lemma rem_frob (x : ℂ) :
    rem p (rise p (frob p) x) = rem p x ^ (p : ℕ) := by
  rw [rem_rise, (air_eq_drift p).mpr (froben_frob p), drift_apply]

lemma rem_ratio_congr {g : GLoc p} (hg : g ∈ inertia p) (h : v p x = v p y) :
    rem p (rise p g x / x) = rem p (rise p g y / y) := by
  obtain rfl | hy := eq_or_ne y 0
  · have : x = 0 := by simpa using h
    rw [this]
  let u := x / y
  have hu : v p u = 1 := by
    rw [show u = x / y from rfl, map_div₀, h, div_self ((v p).pos hy).ne']
  have e : x = y * u := (mul_div_cancel₀ _ hy).symm
  have hgu : v p (rise p g u / u) = 1 := by simp [v_rise, hu]
  rw [e, map_mul, mul_div_mul_comm, rem_mul_unit p _ hgu, rem_div_unit p _ hu,
    rem_inertia p hg, div_self ((rem_ne_zero p).mpr hu), mul_one]

lemma exists_v_local (x : ℂ) : ∃ z : QL p, ‖z‖ = v p x := by
  obtain rfl | h := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨z,hz⟩ := approx p x ((v p).pos h)
  exact ⟨z, (v_pour p z).symm.trans (v_close p hz)⟩

lemma rem_hue {g : GLoc p} (hg : g ∈ inertia p) {z : QL p} (hz : ‖z‖ = v p x) :
    rem p (rise p g x / x) = hue p g z := by
  rw [rem_ratio_congr p hg ((v_pour p z).trans hz).symm, rise_pour, ← map_div₀, rem_pour]
  rfl

lemma rem_tame {g : GLoc p} (hg : g ∈ inertia p)
    {n : ℕ} (hn : ¬ (p : ℕ) ∣ n) {m : ℤ} (hx : v p x ^ n = v p (p : ℕ) ^ m) :
    rem p (rise p g x / x) = (rem p (arch (zeta n)) ^ (tame p n g).val) ^ m := by
  obtain ⟨z,hz⟩ := exists_v_local p x
  rw [rem_hue p hg hz, rem_arch]
  exact hue_formula hg hn (by rwa [hz, ← v_p_norm])

lemma rem_tau {n : ℕ} (hn : ¬ (p : ℕ) ∣ n) {m : ℤ} (hx : v p x ^ n = v p (p : ℕ) ^ m) :
    rem p (rise p (tau p) x / x) = rem p (arch (zeta n)) ^ m := by
  obtain ⟨z,hz⟩ := exists_v_local p x
  rw [rem_hue p (tau_mem p) hz, rem_arch]
  exact hue_tau p hn (by rwa [hz, ← v_p_norm])
