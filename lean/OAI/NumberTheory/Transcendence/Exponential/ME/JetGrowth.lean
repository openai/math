module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Jets

/-! # Archimedean growth of jets

From the defining recurrences and convolution. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular.FrameState

open PowerSeries Complex

variable {F : FrameState} {M : ℝ}

private lemma row_bound {n : ℕ} {x y a b : ℂ} {R T : ℝ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hx : ‖x‖ ≤ T) (hy : ‖y‖ ≤ T) :
    ‖(-a * ((6*n+1)*x) - b * ((6*(n:ℂ)-1)*y)) / (6*(n+1))‖ ≤ 2 * R * T := by
  have hr := (norm_nonneg _).trans ha
  have ht := (norm_nonneg _).trans hx
  have hd : ‖(6:ℂ) * (n+1)‖ = 6 * ((n:ℝ)+1) := by
    exact_mod_cast Complex.norm_natCast (6*(n+1))
  rw [norm_div, hd, div_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_mul,
    show 2 * R * T * (6 * ((n:ℝ)+1)) = 2 * (R * (6 * ((n:ℝ)+1) * T)) by ring, two_mul]
  gcongr
  · refine (norm_add_le _ _).trans ?_
    simp; linarith
  · refine (norm_sub_le _ _).trans ?_
    simp; linarith

lemma pair_bound (hM : 2 ≤ M) (hb : F.Bound M) (n : ℕ) :
    ‖(F.pair n).1‖ ≤ M^(3*n+1) ∧ ‖(F.pair n).2‖ ≤ M^(3*n+1) := by
  have h1 : 1 ≤ M := by linarith
  have h2 := le_self_pow₀ h1 (by decide : 2 ≠ 0)
  induction n with
  | zero => simpa [pair] using And.intro hb.x hb.y
  | succ n ih =>
    have he : 2 * M^2 * M^(3*n+1) ≤ M^(3*(n+1)+1) := by
      rw [show 3*(n+1)+1 = 3+(3*n+1) by omega, pow_add M 3, pow_succ' _ 2]
      gcongr
    have ha : ‖F.a^2‖ ≤ M^2 := by rw [norm_pow]; gcongr; exact hb.a
    rw [pair]
    exact ⟨(row_bound (hb.b.trans h2) (hb.a.trans h2) ih.1 ih.2).trans he,
      (row_bound ha (hb.b.trans h2) ih.1 ih.2).trans he⟩

/-- Coefficient bound for a generator. -/
private def Tight (M : ℝ) (p : PowerSeries ℂ) := ∀ n, ‖coeff n p‖ ≤ M^(3*n+1)

/-- With a little slack in growth rate. -/
private def Loose (M : ℝ) (e : ℕ) (p : PowerSeries ℂ) := ∀ n, ‖coeff n p‖ ≤ M^(4*n+e)

private lemma loose_mul (hM : 2 ≤ M) {e} {p q : PowerSeries ℂ}
    (hp : Loose M e p) (hq : Tight M q) : Loose M (e+2) (p*q) := by
  intro n
  have hg : ∑ i ∈ Finset.range (n+1), M^i ≤ M^(n+1) := by
    refine (le_mul_of_one_le_right (by positivity) (show 1 ≤ M-1 by linarith)).trans ?_
    rw [geom_sum_mul]; linarith
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), M^i * M^(3*n+e+1) := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [norm_mul, ← pow_add,
        show i+(3*n+e+1) = (4*i+e) + (3*(n-i)+1) by omega, pow_add]
      exact mul_le_mul (hp _) (hq _) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul, show 4*n+(e+2) = n+1+(3*n+e+1) by omega,
        pow_add M (n+1)]
      gcongr

private lemma loose_pow (hM : 2 ≤ M) {e} {p q : PowerSeries ℂ}
    (hp : Loose M e p) (hq : Tight M q) (r : ℕ) : Loose M (e+2*r) (p*q^r) := by
  induction r with
  | zero => simpa
  | succ r ih => rw [pow_succ, ← mul_assoc, Nat.mul_succ, ← add_assoc]; exact loose_mul hM ih hq

variable {k d L : ℕ}

lemma col_bound (hM : 2 ≤ M) (hb : F.Bound M) (c : Col k d) (n : ℕ) :
    ‖coeff n (F.colSeries c)‖ ≤ M^(4*n+20*(k+d)) := by
  have h1 : 1 ≤ M := by linarith
  have hx : Tight M F.xSeries := fun i => by
    rw [xSeries, coeff_mk]; exact (pair_bound hM hb i).1
  have hy : Tight M F.ySeries := fun i => by
    rw [ySeries, coeff_mk]; exact (pair_bound hM hb i).2
  have ha : Tight M F.aSeries := by
    intro i
    cases i with
    | zero => simpa [aSeries] using hb.a
    | succ i => simp [aSeries]; positivity
  have hb' : Tight M F.bSeries := by
    intro i
    rw [bSeries]
    match i with
    | 0 => simpa using hb.b
    | 1 =>
      rw [map_add, coeff_succ_mul_X]
      simp
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_pow]
      calc
        _ ≤ M^2 + M^3 := by gcongr; exact hb.b; exact hb.a
        _ ≤ M^3 + M^3 := by gcongr; decide
        _ ≤ _ := by rw [← two_mul, pow_succ' M 3]; gcongr
    | i+2 =>
      rw [map_add, coeff_succ_mul_X]
      rw [coeff_C, ite_eq_right (by omega), coeff_C, ite_eq_right (by omega)]
      rw [add_zero, norm_zero]
      positivity

  have h0 : Loose M 0 1 := by
    intro i
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_one, ite_eq_right (by omega), norm_zero]
      positivity
  have h := loose_pow hM (loose_pow hM (loose_pow hM (loose_pow hM h0 ha c.b) hb' c.a)
    hx c.x) hy c.e n
  rw [one_mul] at h
  refine h.trans (pow_le_pow_right₀ h1 ?_)
  have hw := c.weight
  have hf := c.fiber_degree
  unfold fiberDegree at hf
  omega

theorem test_bound (hM : 2 ≤ M) (hb : F.Bound M)
    (Q : ArrayCoeff k d L) (r n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c, |(Q.test r c : ℝ)| ≤ B) :
    ‖coeff n (F.testSeries Q r)‖ ≤ B * M^(4*n+22*(k+d)) := by
  have low (a : ℕ) : (a : ℝ) ≤ M^a :=
    le_trans (show (a : ℝ) ≤ 2^a by exact_mod_cast (Nat.lt_two_pow_self (n := a)).le)
      (pow_le_pow_left₀ (by norm_num) hM _)
  rw [testSeries, map_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => B * M^(4*n+20*(k+d))) (fun c _ => ?_)).trans ?_
  · rw [coeff_C_mul, norm_mul, Complex.norm_intCast]
    exact mul_le_mul (h c) (col_bound hM hb c n) (norm_nonneg _) hB
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    rw [mul_left_comm _ B]
    apply mul_le_mul_of_nonneg_left _ hB
    calc
      _ ≤ M^d * (M^d * M^k) * M^(4*n+20*(k+d)) := by gcongr <;> exact low _
      _ ≤ _ := by
        simp only [← pow_add]
        exact pow_le_pow_right₀ (by linarith) (by omega)

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular.FrameState
