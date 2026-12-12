module

public import OAI.NumberTheory.Transcendence.Schanuel.Orbit.Estimates
public import OAI.NumberTheory.Transcendence.Schanuel.Orbit.Sheet
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

/-!
# The affine plane

Here we stay at the sheet center. Take the basis obtained by the
arithmetic argument and write the remaining logarithms via linear
combinations. Include the period coordinate `τ` to account for
torsion and lift ambiguities. With a bounded common denominator
`p` we get integer linear expressions giving `p` times the log vector.

The resulting matrix `W` will encode a plane for `SheetOrbit`.
Here we obtain the `loop` property: for translations along the
columns, the finite-level exponential lifts transport to the
translated lifts by Galois.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open Complex

variable {ι : Type}

local notation "τ" => tatePeriod

/-- Presentation of a logarithmic plane, at one point.
Here the loop is phrased in the forward direction. -/
public structure Plan (F : IntermediateField ℚ ℂ) (L : Option ι → ℂ) (J : Finset ι)
    (R : ℕ) where
  p : ℕ
  pos : 0 < p
  even : Even p
  bound : p ≤ R
  W : Matrix (Option ι) (Option (↥J)) ℤ
  height (i j) : (W i j).natAbs ≤ R
  pivot (j) : W (col J j) j = p
  offdiag {j j'} : j ≠ j' → W (col J j) j' = 0
  logs (i) : (p : ℂ) * L i = ∑ j, (W i j : ℂ) * L (col J j)
  shift (u : Option (↥J) → ℤ) (d : ℕ) :
    ∃ σ : Gal(ℂ/F), ∀ i, σ (exp (L i / 2 ^ d)) =
      exp ((L i + τ * (W.mulVec u i : ℂ)) / 2 ^ d)

public theorem norm_int (n : ℤ) : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by simp

public theorem tau_lb : 1 ≤ ‖τ‖ := by
  simp [tatePeriod, abs_of_pos Real.pi_pos]
  linarith [Real.two_le_pi]

variable {F : IntermediateField ℚ ℂ} {L : Option ι → ℂ} {J : Finset ι} {H : ℕ}

local notation "B" => Option J
local notation "Y" => fun i => exp (L (some i))

/-- Construct one row. -/
private theorem row [DecidableEq ι]
    (chart : Chart F Y J H) (period : L none = τ)
    (hL : ∀ i, ‖L i‖ ≤ H) (hJ : J.card ≤ H) (hH : 2 ≤ H) (i : Option ι) :
    ∃ (d : ℕ) (v : B → ℤ), 0 < d ∧ d ≤ H ∧ (∀ j, (v j).natAbs ≤ H ^ 4) ∧
      (d : ℂ) * L i = ∑ j, (v j : ℂ) * L (col J j) ∧
      (∀ j, col J j = i → ∀ k, v k = if k = j then (d : ℤ) else 0) := by
  have h1 : 1 ≤ H := by omega
  have h4 : H ≤ H ^ 4 := Nat.le_self_pow (by decide) H
  by_cases hi : i ∈ Set.range (col J)
  · obtain ⟨j, rfl⟩ := hi
    refine ⟨1, fun k => if k = j then 1 else 0, Nat.one_pos, h1, fun k => ?_, ?_, ?_⟩
    · beta_reduce
      split
      · exact h1.trans h4
      · exact Nat.zero_le _
    · simp [-Fintype.sum_option, apply_ite]
    · intro k hk
      obtain rfl := Option.map_injective Subtype.val_injective hk
      exact fun _ => rfl
  rcases i with _ | i
  · exact (hi ⟨none, rfl⟩).elim
  obtain ⟨d, hd, hd', e, he, eq⟩ := chart.express i
  simp only [← exp_nat_mul, ← exp_int_mul, ← exp_sum] at eq
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.mp eq
  refine ⟨d, fun j => j.elim m e, hd, hd', ?_, ?_, fun j hj => (hi ⟨j, hj⟩).elim⟩
  · rintro (_ | j)
    · rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, ← norm_int]
      apply le_trans (le_mul_of_one_le_right (norm_nonneg _) tau_lb)
      rw [← norm_mul]
      erw [← sub_eq_iff_eq_add'.mpr hm]
      refine (norm_sub_le ..).trans ?_
      calc
        _ ≤ H * (H : ℝ) + ∑ _ : ↥J, H * (H : ℝ) := by
          refine add_le_add ?_ (norm_sum_le_of_le _ fun j _ => ?_)
          · rw [norm_mul, norm_natCast]
            exact mul_le_mul (by exact_mod_cast hd') (hL _) (norm_nonneg _) (by positivity)
          · rw [norm_mul, norm_int]
            exact mul_le_mul (by exact_mod_cast he j) (hL _) (norm_nonneg _) (by positivity)
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          rw [← one_add_mul, show 4 = 2 + 2 from rfl, pow_add, sq]
          gcongr
          exact_mod_cast (by nlinarith : 1 + J.card ≤ H * H)
    · exact (he j).trans h4
  · rw [Fintype.sum_option, show col J none = none from rfl, period, hm, add_comm]
    rfl

private theorem power_lift (z : ℂ) (v : ℤ) (n : ℕ) :
    exp ((z + τ * v) / 2 ^ n) ^ (2 ^ n : ℕ) = exp z := by
  rw [← exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num)),
    exp_add, mul_comm τ, exp_int_mul, exp_tatePeriod, one_zpow, mul_one]

private theorem positive_lift (u : ℤ) (n : ℕ) :
    ∃ (t : ℕ) (w : ℤ), u = t + 2 ^ n * w :=
  ⟨(u % (2 ^ n)).toNat, u / (2 ^ n), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), Int.emod_def, sub_add_cancel]⟩

private def PivotShift (F : IntermediateField ℚ ℂ) (L : Option ι → ℂ) (J : Finset ι)
    (p : ℕ) : Prop :=
  ∀ (u : Option J → ℤ) (n : ℕ), ∃ σ : Gal(ℂ/F), ∀ j,
    σ (exp (L (col J j) / 2 ^ n)) =
      exp ((L (col J j) + p * τ * (u j : ℂ)) / 2 ^ n)

private theorem pivot_shift (chart : Chart F Y J H) (period : L none = τ) :
    ∃ h : ℕ, 0 < h ∧ h ≤ H ∧ ∀ p, h ∣ p → PivotShift F L J p := by
  obtain ⟨b, hb, gal⟩ := chart.galois
  refine ⟨_, by positivity, hb, ?_⟩
  rintro _ ⟨q, rfl⟩ u n
  obtain ⟨t, w, he⟩ := positive_lift (u none) n
  have pow (z : ℂ) : exp (z / 2 ^ n) ^ (2 ^ n : ℕ) = exp z := by
    simpa using power_lift z 0 n
  obtain ⟨σ, hc, hz⟩ := gal n (fun j => exp (L (some j) / 2 ^ n)) (fun _ => pow _)
    (1 + (2 ^ b * q) * t)
    ((Nat.modEq_iff_dvd' (Nat.le_add_right ..)).mpr
      (by rw [Nat.add_sub_cancel_left, mul_assoc]; exact dvd_mul_right ..)).symm
    (fun j => exp ((0 + τ * ((q * u (some j) : ℤ) : ℂ)) / 2 ^ n))
    (fun j => (power_lift ..).trans exp_zero)
  refine ⟨σ, ?_⟩
  rintro (_ | j)
  · rw [show col J none = none from rfl, period, he, hc _ ((pow _).trans exp_tatePeriod),
      ← exp_nat_mul]
    refine (exp_eq_exp_iff_exists_int.mpr ⟨2 ^ b * q * w, ?_⟩).symm
    push_cast
    unfold tatePeriod
    field_simp
    ring
  · rw [show col J (some j) = some j.val from rfl, hz j, ← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring

private theorem full_shift (mem : ∀ i, exp (L i) ∈ F) {p : ℕ}
    (pos : 0 < p) (pivot : PivotShift F L J p)
    (W : Matrix (Option ι) B ℤ)
    (logs : ∀ i, (p : ℂ) * L i = ∑ j, (W i j : ℂ) * L (col J j))
    (u : B → ℤ) (d : ℕ) :
    ∃ σ : Gal(ℂ/F), ∀ i, σ (exp (L i / 2 ^ d)) =
      exp ((L i + τ * (W.mulVec u i : ℂ)) / 2 ^ d) := by
  -- Cut off the exact 2-part of p by passing to higher level.
  obtain ⟨k, m, odd, eq⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  obtain ⟨σ, hσ⟩ := pivot u (k + d)
  refine ⟨σ, fun i => ?_⟩
  have gc : Nat.gcd (2 ^ d) m = 1 := odd.coprime_two_left.pow_left _
  rw [← div_eq_one_iff_eq (exp_ne_zero _)]
  conv_lhs => rw [← pow_one (_ / _)]; rhs; rw [← gc]
  refine pow_gcd_eq_one.mpr ⟨?_, ?_⟩
  · have plain : exp (L i / 2 ^ d) ^ (2 ^ d : ℕ) = exp (L i) := by
      simpa using power_lift (L i) 0 d
    rw [div_pow, ← map_pow, power_lift, plain, div_eq_one_iff_eq (exp_ne_zero _)]
    exact σ.commutes ⟨_, mem i⟩
  · have prod {z : ℂ} {v : B → ℂ} (h : (p : ℂ) * z = ∑ j, (W i j : ℂ) * v j) :
        exp (z / 2 ^ d) ^ m = ∏ j, exp (v j / 2 ^ (k + d)) ^ (W i j) := by
      rw [← exp_nat_mul]
      simp only [← exp_int_mul, ← exp_sum, div_eq_mul_inv, ← mul_assoc,
        ← Finset.sum_mul, ← h, eq, pow_add]
      push_cast
      field_simp
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (exp_ne_zero _)),
      ← map_pow, prod (logs i), map_prod]
    simp only [map_zpow₀, hσ]
    refine (prod ?_).symm
    simp only [mul_add, Finset.sum_add_distrib, ← logs, Matrix.mulVec, dotProduct,
      Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl (fun _ _ => by ring))

public theorem Chart.weaken {y : ι → ℂ} (chart : Chart F y J H) {H' : ℕ} (le : H ≤ H') :
    Chart F y J H' where
  independent := chart.independent
  express i := by
    obtain ⟨d, hd, hd', e, he, eq⟩ := chart.express i
    exact ⟨d, hd, hd'.trans le, e, fun j => (he j).trans le, eq⟩
  galois := by
    obtain ⟨b, hb, h⟩ := chart.galois
    exact ⟨b, hb.trans le, h⟩

/-- From an orbit chart to a logarithmic plane. -/
public theorem plan [Fintype ι] (chart : Chart F Y J H) (period : L none = τ)
    (mem : ∀ i, exp (L i) ∈ F) (hL : ∀ i, ‖L i‖ ≤ H)
    (hJ : J.card ≤ H) (hH : 2 ≤ H) :
    Nonempty (Plan F L J (H ^ (2 + Fintype.card (Option ι) + 4))) := by
  classical
  choose d v pos hd hv logs diag using row chart period hL hJ hH
  obtain ⟨h, hh, hh', hs⟩ := pivot_shift chart period
  let p := 2 * h * ∏ i, d i
  have shift : PivotShift F L J p := hs p (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have pp : 0 < p := Nat.mul_pos (by positivity) (Finset.prod_pos fun i _ => pos i)
  have even : Even p := (even_two.mul_right h).mul_right _
  have pb : p ≤ H ^ (2 + Fintype.card (Option ι)) := by
    rw [pow_add, sq, ← Finset.card_univ]
    exact Nat.mul_le_mul (Nat.mul_le_mul hH hh') (Finset.prod_le_pow_card _ _ _ fun i _ => hd i)
  choose q hq using fun i => show d i ∣ p from
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) _
  have pe (i) : p = q i * d i := (hq i).trans (Nat.mul_comm ..)
  let W := Matrix.of fun i j => (q i : ℤ) * v i j
  have logW (i) : (p : ℂ) * L i = ∑ j, (W i j : ℂ) * L (col J j) := by
    rw [pe i, Nat.cast_mul, mul_assoc, logs, Finset.mul_sum]
    simp only [W, Matrix.of_apply, Int.cast_mul, Int.cast_natCast, mul_assoc]
  refine ⟨p, pp, even, ?_, W, ?_, ?_, ?_, logW, full_shift mem pp shift W logW⟩
  · exact pb.trans (Nat.pow_le_pow_right (by positivity) (by omega))
  · intro i j
    have le : q i ≤ p := by rw [pe i]; exact Nat.le_mul_of_pos_right _ (pos i)
    unfold W
    rw [Matrix.of_apply, Int.natAbs_mul, Int.natAbs_natCast, pow_add]
    exact Nat.mul_le_mul (le.trans pb) (hv i j)
  · intro j
    unfold W
    rw [Matrix.of_apply, diag _ j rfl, ite_eq_left rfl, ← Nat.cast_mul, ← pe]
  · intro j j' ne
    unfold W
    rw [Matrix.of_apply, diag _ j rfl, ite_eq_right (Ne.symm ne), mul_zero]

end OAI.NumberTheory.Transcendence.Schanuel.Orbit
