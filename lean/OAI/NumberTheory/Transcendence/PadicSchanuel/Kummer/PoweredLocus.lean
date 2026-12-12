module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.ApproximationFamilies
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Counterexample
public import OAI.NumberTheory.Transcendence.PadicSchanuel.IntegralScale
public import OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale.PowerBounds

import OAI.Analysis.UltrametricPolynomial
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp
import OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Reduction
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# Algebraic relations of powered exponential coordinates

In an approximation family for a minimal counterexample to p-adic Schanuel,
fixed polynomial vanishing conditions transfer between the centers and the
exponential coordinates along the ultrafilter. This remains true after powering
the multiplicative coordinates and scaling the additive coordinates accordingly.

A short multiplicative relation at an unpowered center yields an additive
relation there by ultrametric estimates and the p-adic logarithm.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer

open Filter MvPolynomial PadicComplex NormedSpace

variable {p n : ℕ} [Fact p.Prime]

open IsUltrametricDist

public lemma norm_eq {x y : ℂ_[p]} (h : dist x y < 1) (hy : ‖y‖ = 1) :
    ‖x‖ = 1 := by
  rw [← dist_zero_right, dist_eq_max_of_dist_ne_dist x y 0 (by rw [dist_zero_right, hy]; exact h.ne),
    dist_zero_right, hy, max_eq_right h.le]

lemma radius_lower : Real.exp (-1) ≤ expRadius p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [expRadius, Real.rpow_def_of_pos (by linarith), Real.exp_le_exp,
    ← mul_div_assoc, le_div_iff₀ (by linarith)]
  linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < p)]

@[expose] public section

abbrev scale (j : ℕ) (z : Fin n → ℂ_[p]) (i : Fin n) : ℂ_[p] :=
  (p : ℂ_[p]) ^ j * z i

section
variable {R : Type} [CommRing R]

/-- Power the multiplicative part and correspondingly scale the additive part. -/
def power (N : ℕ) (x : Coord n → R) : Coord n → R :=
  Sum.elim (fun i => x (.inl i) ^ N) (fun i => 1 + N * (x (.inr i) - 1))

lemma power_inl (N : ℕ) (x : Coord n → R) (i) :
    power N x (.inl i) = x (.inl i) ^ N := rfl

lemma power_inr (N : ℕ) (x : Coord n → R) (i) :
    power N x (.inr i) = 1 + N * (x (.inr i) - 1) := rfl

lemma power_map {S : Type} [CommRing S] {F : Type} [FunLike F R S] [RingHomClass F R S]
    (σ : F) (N : ℕ) (x : Coord n → R) :
    σ ∘ power N x = power N (σ ∘ x) := by
  funext i
  cases i <;> simp [power_inl, power_inr]

lemma eval_power_X [Algebra ℤ R] (x : Coord n → R) (N : ℕ) (i) :
    aeval x (power N (X (R := ℤ)) i) = power N x i := by
  cases i <;> simp [power_inl, power_inr]

end

variable {z : Fin n → ℂ_[p]}

lemma scale_zero : scale 0 z = z := by funext i; simp [scale]

lemma power_point (hz : Counterexample p n z) (j : ℕ) :
    power (p ^ j) (exponentialCoordinates z) = exponentialCoordinates (scale j z) := by
  funext i
  cases i with
  | inl i =>
    rw [power_inl, exponentialCoordinates_inl, exponentialCoordinates_inl,
      ← LogTheory.exp_nat_mul (hz.small i), Nat.cast_pow]
  | inr i => simp [power_inr, scale]

lemma close_power (hz : Counterexample p n z) (j : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    {x : Coord n → ℂ_[p]} (h : ∀ i, dist (x i) (exponentialCoordinates z i) ≤ d) (i) :
    dist (power (p ^ j) x i) (exponentialCoordinates (scale j z) i) ≤ d := by
  have one (l) : ‖x l‖ = 1 := norm_eq ((h l).trans_lt hd') (hz.norm_point l)
  rw [← power_point hz, ← eval_power_X, ← eval_power_X (exponentialCoordinates z), dist_eq_norm]
  exact (OAI.Analysis.norm_aeval_le_one_and_norm_sub_aeval_le _
    (fun l => (one l).le) (fun l => (hz.norm_point l).le) hd
    (by simpa only [dist_eq_norm] using h)).2

/-- Approximation data fixed before powering. -/
structure Source (z : Fin n → ℂ_[p]) where
  hard (j : ℕ) : Counterexample p n (scale j z)
  m : ℕ
  idx : Fin m → Coord n
  family : Approximation.Family (exponentialCoordinates z) idx
  var : ∃ j, Sum.inl j ∈ Set.range idx
  a : ℝ
  a_pos : 0 < a
  a_lt : a < (1 / 10000 : ℝ)
  margin : a * (16 * n + 3000 : ℝ) < family.ξ

lemma exists_source [Approximation.HasApproximationFamilies] (hard : ∀ j : ℕ, Counterexample p n (scale j z))
    (ε : ℝ) (hε : 0 < ε) : ∃ s : Source z, s.a < ε := by
  have hz : Counterexample p n z := by simpa [scale_zero] using hard 0
  obtain ⟨j, hj⟩ := hz.varies
  obtain ⟨m, idx, h, ⟨f⟩⟩ := Approximation.HasApproximationFamilies.exists_family (exponentialCoordinates z)
    (fun i => (hz.norm_point i).le) (.inl j) hj
  have hξ := f.hξ.1
  obtain ⟨a, ha, ha'⟩ := exists_between
    (show 0 < min (f.ξ / (16 * n + 3000)) (min (1 / 10000) ε) from by positivity)
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀ (by positivity)] at ha'
  exact ⟨⟨hard, m, idx, f, ⟨j, h⟩, a, ha, ha'.2.1, ha'.1⟩, ha'.2.2⟩

namespace Source
variable (s : Source z)

include s in
lemma hz : Counterexample p n z := by simpa [scale_zero] using s.hard 0

def drum : IntegralScale where
  U := Ultrafilter.of atTop
  k := s.family.k
  k_large := s.family.k_large
  grows := s.family.scales.mono_left (Ultrafilter.of_le _)
  a := s.a
  a_pos := s.a_pos
  a_lt := s.a_lt

abbrev c := s.drum.clock

lemma u_le : (s.c.U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

lemma size : s.c.Sub (fun i => (s.family.H i : ℝ)) :=
  fun ε hε => ((s.family.subpower ε hε).filter_mono s.u_le).mono
    fun _ h => by rwa [Real.norm_of_nonneg (by positivity)]

lemma close (i l) : dist (s.family.w i l) (exponentialCoordinates z l) ≤ Real.exp (-s.c.k i) := by
  refine ((dist_le_pi_dist _ _ _).trans (s.family.sheet i).close).trans ?_
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  refine (Real.rpow_one _).ge.trans ?_
  exact s.c.kpow_mono i (le_add_of_nonneg_right (mul_nonneg (by norm_num) s.family.hξ.1.le))

lemma tiny_radius (i) : Real.exp (-s.c.k i) < expRadius p :=
  (Real.exp_lt_exp.mpr (neg_lt_neg (s.c.one_lt_k i))).trans_le radius_lower

lemma tiny (i) : Real.exp (-s.c.k i) < 1 :=
  (s.tiny_radius i).trans (expRadius_lt_one p)

lemma norm (i l) : ‖s.family.w i l‖ = 1 :=
  norm_eq ((s.close i l).trans_lt (s.tiny i)) (s.hz.norm_point l)

lemma w_ne (i l) : s.family.w i l ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [s.norm]; exact one_ne_zero)

lemma power_ne (j i l) : power (p ^ j) (s.family.w i) l ≠ 0 := by
  have h := close_power s.hz j (Real.exp_pos _).le (s.tiny i) (s.close i) l
  have h' := norm_eq (h.trans_lt (s.tiny i)) ((s.hard j).norm_point l)
  exact norm_ne_zero_iff.mp (by rw [h']; exact one_ne_zero)

lemma varies : ∃ l, ∀ i, Transcendental ℚ (s.family.w i (.inl l)) := by
  obtain ⟨l, j, hj⟩ := s.var
  refine ⟨l, fun i => ?_⟩
  rw [← hj, ← Function.comp_apply (f := s.family.w i), (s.family.sheet i).base]
  exact s.family.indep.transcendental j

include s in
lemma x_small (l) : ‖exponentialCoordinates z (.inl l) - 1‖ < expRadius p :=
  (LogTheory.norm_exp_sub_one (s.hz.small l)).trans_lt (s.hz.small l)

lemma y_small (i l) : ‖s.family.w i (.inl l) - 1‖ < expRadius p := by
  rw [← dist_eq_norm]
  refine (IsUltrametricDist.dist_triangle_max ..).trans_lt (max_lt
    ((s.close i (.inl l)).trans_lt (s.tiny_radius i)) ?_)
  rw [dist_eq_norm]
  exact s.x_small l

lemma root_near {L : ℕ} (hL : L.Prime) (hLp : L ≠ p) (m i l) :
    ∃ r : ℂ_[p], r ^ (L ^ m) = s.family.w i (.inl l) ∧ ‖r - 1‖ < 1 := by
  have hp : ¬ p ∣ L := fun h => hLp ((Nat.prime_dvd_prime_iff_eq Fact.out hL).mp h).symm
  have hone : ‖((L ^ m : ℕ) : ℂ_[p])‖ = 1 := by
    rw [Nat.cast_pow, norm_pow, LogTheory.norm_natCast p _ hL.pos,
      padicValNat.eq_zero_of_not_dvd hp, pow_zero, inv_one, one_pow]
  let x := log (s.family.w i (.inl l)) / (L ^ m : ℕ)
  have hx : ‖x‖ < expRadius p := by
    unfold x
    rw [norm_div, norm_log (s.y_small i l), hone, div_one]
    exact s.y_small i l
  refine ⟨exp x, ?_, (LogTheory.norm_exp_sub_one hx).trans_lt
    (hx.trans (expRadius_lt_one p))⟩
  rw [← LogTheory.exp_nat_mul hx]
  unfold x
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ hL.ne_zero)),
    exp_log (s.y_small i l)]

open scoped MvPolynomialNorm

private lemma gap (i) (P : MvPolynomial (Coord n) ℤ)
    (hd : (P.totalDegree : ℝ) ≤ s.c.k i ^ s.family.ξ) (hc : ‖P‖ ≤ s.c.k i ^ s.family.ξ)
    (h : ‖aeval (s.family.w i) P‖ ≤ Real.exp (-s.c.k i)) :
    aeval (s.family.w i) P = 0 := by
  by_contra ne
  have h' := (s.family.sheet i).gap P hd
    (fun _ => ((norm_coeff_le ..).trans hc).trans
      (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))) ne
  apply (h'.trans h).not_gt
  rw [Real.exp_lt_exp, neg_lt_neg_iff]
  exact (s.c.kpow_lt i (show 1 - s.family.ξ < 1 from sub_lt_self _ s.family.hξ.1)).trans_eq
    (Real.rpow_one _)

/-- Transfer of the algebraic locus. -/
lemma locus (P : MvPolynomial (Coord n) ℤ) : ∀ᶠ i in s.c.U,
    aeval (s.family.w i) P = 0 ↔ aeval (exponentialCoordinates z) P = 0 := by
  have tiny : Tendsto (fun i => Real.exp (-s.c.k i)) s.c.U (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp s.c.grows
  have closeEval (i) :
      ‖aeval (s.family.w i) P - aeval (exponentialCoordinates z) P‖ ≤ Real.exp (-s.c.k i) :=
    (OAI.Analysis.norm_aeval_le_one_and_norm_sub_aeval_le _
      (fun l => (s.norm i l).le) (fun l => (s.hz.norm_point l).le)
      (Real.exp_pos _).le (by simpa only [dist_eq_norm] using s.close i)).2
  by_cases h : aeval (exponentialCoordinates z) P = 0
  · have grows := s.c.kpow_grows s.family.hξ.1
    filter_upwards [grows.eventually (eventually_ge_atTop (P.totalDegree : ℝ)),
      grows.eventually (eventually_ge_atTop ‖P‖)] with i hd hc
    exact iff_of_true (s.gap i P hd hc (by simpa [h] using closeEval i)) h
  · filter_upwards [tiny.eventually (gt_mem_nhds (norm_pos_iff.mpr h))] with i hi
    refine iff_of_false (fun eq => ?_) h
    exact (not_le_of_gt hi) (by simpa [eq] using closeEval i)

/-- Transfer after powering. -/
lemma locus_power (j : ℕ) (P : MvPolynomial (Coord n) ℤ) : ∀ᶠ i in s.c.U,
    aeval (power (p ^ j) (s.family.w i)) P = 0 ↔
      aeval (exponentialCoordinates (scale j z)) P = 0 := by
  simpa only [aeval_bind₁, eval_power_X, power_point s.hz] using
    s.locus (bind₁ (power (p ^ j) X) P)

private lemma mismatch (i l) :
    ‖(s.family.w i (.inr l) - 1) - log (s.family.w i (.inl l))‖ ≤
      Real.exp (-s.c.k i) := by
  rw [← dist_eq_norm]
  refine (IsUltrametricDist.dist_triangle_max _ (z l) _).trans (max_le ?_ ?_)
  · rw [dist_eq_norm, sub_sub, ← dist_eq_norm]
    exact s.close i (.inr l)
  · rw [dist_comm, dist_eq_norm, ← log_exp (s.hz.small l), ← exponentialCoordinates_inl]
    rw [LogTheory.norm_log_sub_log (isLog p) (s.y_small ..) (s.x_small l), ← dist_eq_norm]
    exact s.close i (.inl l)

private lemma additive_small (i) (r : Fin n → ℤ)
    (h : ∏ l, s.family.w i (.inl l) ^ r l = 1) :
    ‖∑ l, r l * (s.family.w i (.inr l) - 1)‖ ≤ Real.exp (-s.c.k i) := by
  have hlog := congrArg log h
  rw [log_prod (fun l _ => zpow_ne_zero (r l) (s.w_ne i (.inl l))), log_one] at hlog
  simp only [log_zpow] at hlog
  rw [← sub_zero (∑ l, (r l : ℂ_[p]) * _), ← hlog, ← Finset.sum_sub_distrib]
  apply norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le
  intro l _
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one ..)).trans (s.mismatch i l)

/-- Short row relations transfer to the additive side. -/
lemma additive (B : ℕ → ℝ) (hB : s.c.Sub B) :
    ∀ᶠ i in s.c.U, ∀ r : Fin n → ℤ, (∀ l, ‖r l‖ ≤ B i) →
      ∏ l, s.family.w i (.inl l) ^ r l = 1 →
      ∑ l, r l * (s.family.w i (.inr l) - 1) = 0 := by
  filter_upwards [((hB.mul_const 2).const_mul n).le s.family.hξ.1] with i hi r hr he
  let P : MvPolynomial (Coord n) ℤ := ∑ l, C (r l) * (X (.inr l) - 1)
  have hd : P.totalDegree ≤ 1 := by
    refine totalDegree_finsetSum_le fun _ _ => (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub ..).trans (by simp)
  have hP : ‖P‖ ≤ (n : ℝ) * (B i * 2) := by
    refine (norm_sum_le_of_le _ (n := fun _ => B i * 2) (fun l _ => ?_)).trans (by simp)
    refine (norm_mul_le ..).trans ?_
    rw [norm_C]
    exact mul_le_mul (hr l) ((norm_sub_le ..).trans (by rw [norm_one, norm_X]; norm_num))
      (norm_nonneg _) ((norm_nonneg _).trans (hr l))
  have eq : aeval (s.family.w i) P = ∑ l, r l * (s.family.w i (.inr l) - 1) := by
    simp [P]
  refine eq.symm.trans (s.gap i P ?_ (hP.trans hi) ?_)
  · exact (show (P.totalDegree : ℝ) ≤ 1 by exact_mod_cast hd).trans
      (Real.one_le_rpow (s.c.one_lt_k i).le s.family.hξ.1.le)
  · rw [eq]
    exact s.additive_small i r he

end Source

end

end OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer
