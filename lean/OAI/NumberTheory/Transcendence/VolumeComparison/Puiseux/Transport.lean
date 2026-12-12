module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Binomial

/-!
# Sliding one variable

Many-variable formal log-Taylor (Puiseux expansions, characteristic
zero). Introduce a formal relative displacement `t` at a variable.
The root variable is multiplied by `(1+t)^(1/N)`; equivalently,
multiply terms of exponent `i/N` by `(1+t)^(i/N)`.

This gives a ring map to power series with coefficients that are again
Puiseux, and we give the arithmetic estimate on coefficients, also for
matrices (*p-adic Schanuel* §10, *Arithmetic estimates*). Compare earlier single-variable
`LogHasse` in MumfordTate.F.Tame. Here the Puiseux convolution convenience
lemmas make the general construction particularly direct.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open HahnSeries Filter

variable {J K : Type} [Field K] (N : ℕ) (j : J)

private def slid (f : Puiseux J K) : PowerSeries (Puiseux J K) :=
  PowerSeries.mk fun k => ⟨fun i =>
    ↑(Ring.choose ((i j:ℚ)/N) k) * f.coeff i, f.isPWO_support.mono (by
      intro i hi
      exact right_ne_zero_of_mul hi)⟩

private theorem slid_coeff (f : Puiseux J K) (k i) :
    (PowerSeries.coeff k (slid N j f)).coeff i =
      ↑(Ring.choose ((i j:ℚ)/N) k) * f.coeff i := by
  rw [slid, PowerSeries.coeff_mk]

private theorem slid_C (x : K) : slid N j (C x) = PowerSeries.C (C x) := by
  ext k i
  rw [PowerSeries.coeff_C, slid_coeff, C_apply]
  split
  · subst k; simp
  · rename_i hk
    by_cases hi : i = 0
    · subst i
      simp [Ring.choose_zero_pos _ (Nat.pos_of_ne_zero hk)]
    · simp [hi]

variable [CharZero K]

private theorem slid_mul (f g : Puiseux J K) :
    slid N j (f*g) = slid N j f * slid N j g := by
  ext k i
  obtain ⟨s, ⟨_,hf⟩,hs⟩ := ((eventually_conv f g i).and
    ((eventually_all_finset (Finset.HasAntidiagonal.antidiagonal k)).mpr fun p _ =>
      eventually_conv (PowerSeries.coeff p.1 (slid N j f))
        (PowerSeries.coeff p.2 (slid N j g)) i)).exists
  rw [slid_coeff, hf, PowerSeries.coeff_mul, coeff_sum,
    Finset.sum_congr rfl (fun p hp => (hs p hp).2), Finset.sum_comm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (i j:ℚ)/N = (a j:ℚ)/N + ((i-a) j:ℚ)/N by
      rw [← add_div, Pi.sub_apply, Int.cast_sub, add_sub_cancel],
    Ring.add_choose_eq k (Commute.all ..), Rat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by
    rw [slid_coeff, slid_coeff, Rat.cast_mul, mul_mul_mul_comm]

def slide : Puiseux J K →ₐ[K] PowerSeries (Puiseux J K) where
  toFun := slid N j
  map_zero' := by simpa using slid_C N j (0 : K)
  map_add' _ _ := by ext; simp only [map_add, coeff_add, slid_coeff, mul_add]
  map_one' := by simpa using slid_C N j (1 : K)
  map_mul' := slid_mul N j
  commutes' _ := by rw [PowerSeries.algebraMap_apply, HahnSeries.algebraMap_apply, slid_C]

lemma coeff_coeff_slide (f : Puiseux J K) (k i) :
    (PowerSeries.coeff k (slide N j f)).coeff i =
      ↑(Ring.choose ((i j:ℚ)/N) k) * f.coeff i :=
  slid_coeff ..

@[simp] lemma slide_C (x : K) :
    slide N j (C x) = PowerSeries.C (C x) :=
  slid_C ..

@[simp] theorem constantCoeff_slide (f : Puiseux J K) :
    PowerSeries.constantCoeff (slide N j f) = f := by
  ext i
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_slide]
  simp

theorem slide_stationary {f : Puiseux J K}
    (hf : ∀ i ∈ f.support, i j = 0) :
    slide N j f = PowerSeries.C f := by
  ext k i
  rw [coeff_coeff_slide, PowerSeries.coeff_C]
  split
  · subst k; simp
  · rename_i hk
    by_cases hi : f.coeff i = 0
    · simp [hi]
    · simp [hf i hi, Ring.choose_zero_pos _ (Nat.pos_of_ne_zero hk)]

theorem slide_single (i : J → ℤ) (x : K) :
    slide N j (single i x) =
      PowerSeries.C (single i x) *
        PowerSeries.binomialSeries (Puiseux J K) ((i j:ℚ)/N) := by
  ext k a
  rw [coeff_coeff_slide, PowerSeries.coeff_C_mul, PowerSeries.binomialSeries_coeff,
    Algebra.smul_def, mul_one, HahnSeries.algebraMap_apply, C_apply, single_mul_single,
    add_zero]
  by_cases ha : a = i
  · subst a; simp [mul_comm]
  · simp [ha]

open Real Arith

variable {X Y : Type}

lemma coeffM_slide (M : Matrix X Y (Puiseux J K)) (k i) :
    coeffM ((M.map (slide N j)).map (PowerSeries.coeff k)) i =
      (↑(Ring.choose ((i j:ℚ)/N) k) : K) • coeffM M i :=
  Matrix.ext fun _ _ => coeff_coeff_slide ..

theorem Pole.slide {m} {M : Matrix X Y (Puiseux J K)} (hp : Pole m M) (k) :
    Pole m ((M.map (Puiseux.slide N j)).map (PowerSeries.coeff k)) := by
  intro i hi
  exact hp i (fun h => hi (by rw [coeffM_slide, h, smul_zero]))

variable [Fintype J] [Fintype X] [Fintype Y]
variable {e : J → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {h h' : J → ℝ} {m : J → ℤ} {b : ℝ}

private lemma slideDepth {i : J → ℤ} (hi : 0 ≤ i + m)
    (hh : h ≤ h') (hj : h j + infinity v ≤ h' j) :
    infinity v * |(i j:ℝ)| / (e j : ℕ) ≤
      infinity v * |(m j:ℝ)| / (e j : ℕ) +
        (depth e h' (i+m) - depth e h (i+m)) := by
  have hic (k) : 0 ≤ (((i+m) k):ℝ) := by exact_mod_cast show 0 ≤ (i+m) k from hi k
  rw [← depth_sub_left, depth]
  have hhk (k) : 0 ≤ (h'-h) k := sub_nonneg.mpr (hh k)
  calc
    _ ≤ infinity v * (|(m j:ℝ)| + ↑((i+m) j)) / (e j : ℕ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (infinity_nonneg v)
      simpa only [← Int.cast_neg, ← Int.cast_add, Pi.add_apply, neg_add_eq_sub, add_sub_cancel_right]
        using (abs_add_le (-↑(m j):ℝ) (↑((i+m) j))).trans
          (by rw [abs_neg, abs_of_nonneg (hic j), Pi.add_apply])
    _ ≤ _ := by
      rw [mul_add, add_div]
      apply add_le_add le_rfl
      refine le_trans ?_ (Finset.single_le_sum (fun k _ =>
        mul_nonneg (div_nonneg (hhk k) (by positivity)) (hic k)) (Finset.mem_univ j))
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_sub_iff_add_le'.mpr hj) (by positivity)) (hic _)

variable {N}

/-- Taylor coefficient cost in degree k, increasing the slope
in that variable by a unit at infinity only. -/
theorem Quote.slide {M : Matrix X Y (Puiseux J K)} (H : Quote e v σ h m b M) (k : ℕ)
    (hN : (e j : ℕ) = N) (hh : h ≤ h') (hj : h j + infinity v ≤ h' j) :
    Quote e v σ h' m (b + infinity v * |(m j:ℝ)| / N + 2 * wild v N * k)
      ((M.map (Puiseux.slide N j)).map (PowerSeries.coeff k)) := by
  subst N
  refine H.modify (H.pole.slide _ j k) fun i => ?_
  rw [fiberCost, fiberCost, coeffM_slide]
  by_cases hi : coeffM M i = 0
  · simp [hi]
  have through (r : K) : (r • coeffM M i).map σ = σ r • (coeffM M i).map σ :=
    Matrix.ext fun _ _ => map_mul σ _ _
  rw [through, opNorm_smul, map_ratCast, mul_comm _ (opNorm ..), mul_assoc,
    mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (opNorm_nonneg ..)
  refine (mul_le_mul_of_nonneg_right (choose_bound ..) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [slideDepth (e := e) j (H.pole i hi) hh hj]

theorem Bill.slide {f : Puiseux J K} (H : Bill e v σ h m b f) (k : ℕ)
    (hN : (e j : ℕ) = N) (hh : h ≤ h') (hj : h j + infinity v ≤ h' j) :
    Bill e v σ h' m (b + infinity v * |(m j:ℝ)| / N + 2 * wild v N * k)
      (PowerSeries.coeff k (Puiseux.slide N j f)) :=
  H.quote.slide j k hN hh hj

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
