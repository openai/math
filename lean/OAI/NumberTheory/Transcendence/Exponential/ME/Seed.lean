module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Conjugate
public import OAI.NumberTheory.Transcendence.Basic

/-! # Algebraic initial data

A `Seed` is our arithmetic starting point: a high scaled point (z,s) with
integral values (E₄,E₆,Δ), and algebraic x,y exhibiting the target ratio θ
through E₂. We construct such seeds under the CM hypothesis, for both
period ratios needed.

This includes algebraicity of scaled completed E₂ at such a CM point,
deduced from our Hecke tuple theorem by using a trace-zero endomorphism
of the CM lattice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

/-- Arithmetic starting data for a target ratio θ. -/
structure Seed (θ : ℂ) where
  base : Point
  int : base.Integral
  hs : base.s ≠ 0
  tall : 1 < base.z.im
  x : ℂ
  y : ℂ
  x_alg : x ∈ qbar
  y_alg : y ∈ qbar
  rel : y = base.s ^ 2 * E2 base.z * x + 12 * base.s * θ

variable {θ x y : ℂ} {P : Point}

lemma int_alg (hx : IsIntegral ℤ x) : x ∈ qbar :=
  mem_algebraicClosure_iff.mpr hx.tower_top.isAlgebraic

lemma int_dvd {a b : ℕ} (h : a ∣ b) (hx : IsIntegral ℤ (a * x)) : IsIntegral ℤ (b * x) := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm a, Nat.cast_mul, mul_assoc]
  exact (isIntegral_natCast c).mul hx

lemma common_den (s : Finset ℂ) (h : ∀ x ∈ s, x ∈ qbar) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ s, IsIntegral ℤ (N * x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert x s _ ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    obtain ⟨N, hN, hs⟩ := ih h.2
    have hx := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (mem_algebraicClosure_iff.mp h.1)
    obtain ⟨d, hd, hx⟩ := hx.exists_integral_multiple
    refine ⟨d.natAbs * N, mul_pos (Int.natAbs_pos.mpr hd) hN,
      int_dvd (dvd_mul_right ..) ?_, fun x hx => int_dvd (dvd_mul_left ..) (hs x hx)⟩
    rcases d.eq_nat_or_neg with ⟨n,rfl|rfl⟩
    · simpa using hx
    · simpa using hx.neg

lemma scale_integral (ha : P.A ∈ qbar) (hb : P.B ∈ qbar) :
    ∃ N : ℕ, (N : ℂ) ≠ 0 ∧ (P.rescale N).Integral := by
  classical
  have hd : P.disc ∈ qbar := by
    rw [Point.disc_eq]
    exact div_mem (sub_mem (pow_mem ha _) (pow_mem hb _)) (ofNat_mem ..)
  obtain ⟨N, hN, hi⟩ := common_den {P.A, P.B, P.disc} (by simp [ha, hb, hd])
  refine ⟨N, by exact_mod_cast hN.ne', ⟨?_, ?_, ?_⟩⟩
  all_goals
    simp only [Point.rescale_A, Point.rescale_B, Point.rescale_disc, ← Nat.cast_pow]
    exact int_dvd (dvd_pow_self _ (by decide)) (hi _ (by simp))

lemma step_rel (rel : y = P.s ^ 2 * E2 P.z * x + 12 * P.s * θ) {n : ℕ} (g : Hecke n) :
    P.tup g 2 * x + n * y =
      (P.step g).s ^ 2 * E2 (P.step g).z * x + 12 * (P.step g).s * (g.d * θ) := by
  have hn : (n : ℂ) = (g.a : ℂ) * g.d := by exact_mod_cast g.ad.symm
  rw [P.tup_two_holo, P.step_s, rel, hn]
  ring

private lemma seed_tall (ht : 1 < P.z.im) (hs : P.s ≠ 0)
    (ha : P.A ∈ qbar) (hb : P.B ∈ qbar) (hx : x ∈ qbar) (hy : y ∈ qbar)
    (rel : y = P.s ^ 2 * E2 P.z * x + 12 * P.s * θ) : Nonempty (Seed θ) := by
  obtain ⟨N, hN, hi⟩ := scale_integral ha hb
  refine ⟨_, hi, mul_ne_zero hN hs, ht, x/N, N*y,
    div_mem hx (natCast_mem ..), mul_mem (natCast_mem ..) hy, ?_⟩
  dsimp only [Point.rescale]
  rw [rel]
  field_simp

lemma seed_nonempty (hp : P.Integral) (hs : P.s ≠ 0)
    (hx : x ∈ qbar) (hy : y ∈ qbar)
    (rel : y = P.s ^ 2 * E2 P.z * x + 12 * P.s * θ) : Nonempty (Seed θ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / P.z.im)
  have hn' : 0 < n := by exact_mod_cast (lt_trans (a := 0) (by positivity) hn)
  let g := Hecke.high hn'
  have rel' := step_rel rel g
  rw [Hecke.high_d, Nat.cast_one, one_mul] at rel'
  refine seed_tall ?_ ?_ (int_alg (hp.tuple g 0)) (int_alg (hp.tuple g 1)) hx
    (add_mem (mul_mem (int_alg (hp.tuple g 2)) hx) (mul_mem (natCast_mem ..) hy)) rel'
  · rw [Point.step_z, im_high]
    exact (div_lt_iff₀ P.z.im_pos).mp hn
  · rw [Point.step_s]
    exact mul_ne_zero (by exact_mod_cast g.a_pos.ne') hs

variable {z : ℍ}

open Polynomial

lemma quadratic_int (hz : (minpoly ℚ (z : ℂ)).natDegree = 2) :
    ∃ a b c : ℤ, a ≠ 0 ∧ a * (z : ℂ)^2 + b * (z : ℂ) + c = 0 := by
  let q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (z : ℂ))
  have hd : q.natDegree = 2 := by
    obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
      (minpoly ℚ (z : ℂ))
    rw [← natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),
      he, natDegree_smul _ (nonZeroDivisors.ne_zero hd), hz]
  have he : aeval (z : ℂ) q = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ..)
  refine ⟨q.coeff 2, q.coeff 1, q.coeff 0, ?_, ?_⟩
  · rw [← hd, coeff_natDegree, leadingCoeff_ne_zero]
    intro h; simp [h] at hd
  · simpa [aeval_eq_sum_range, hd, Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
      using he

lemma im_alg (hz : (minpoly ℚ (z : ℂ)).natDegree = 2) :
    2 * I * z.im ∈ qbar := by
  have ha : IsAlgebraic ℚ (z : ℂ) :=
    ⟨_, fun h => by simp [h] at hz, minpoly.aeval ..⟩
  have he : 2 * I * z.im = z - starRingEnd ℂ z := by
    rw [sub_conj, UpperHalfPlane.coe_im]
    push_cast
    ring
  rw [he]
  exact mem_algebraicClosure_iff.mpr (ha.sub (ha.isIntegral.map conjAe).isAlgebraic)

private lemma pos_from_sq {t : ℂ} (ht : t.im ≠ 0) {n : ℤ}
    (hs : t^2 = -(n : ℂ)) : 0 < n := by
  have hr := congrArg Complex.re hs
  have hi := congrArg Complex.im hs
  simp [pow_two] at hr hi
  have he : t.re * t.im = 0 := by linarith
  rw [(mul_eq_zero.mp he).resolve_right ht] at hr
  have : 0 < (n : ℝ) := by nlinarith [sq_pos_of_ne_zero ht]
  exact_mod_cast this

lemma cm_move (hz : (minpoly ℚ (z : ℂ)).natDegree = 2) :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : 0 < M.det),
      realGL M hM • z = z ∧ denom (realGL M hM) z ^ 2 = -(M.det : ℂ) := by
  obtain ⟨a, b, c, ha, he⟩ := quadratic_int hz
  let M := !![-b, -2*c; 2*a, b]
  let t := (M 1 0 : ℂ) * z + M 1 1
  have ht : t.im ≠ 0 := by simp [t, M, ha, z.im_ne_zero]
  have hs : t^2 = -(M.det : ℂ) := by
    simp [t, M, Matrix.det_fin_two]
    linear_combination 4 * (a:ℂ) * he
  have hM := pos_from_sq ht hs
  refine ⟨M, hM, UpperHalfPlane.ext ?_, by rw [denom_realGL]; exact hs⟩
  rw [coe_smul_realGL, ← denom_realGL M hM, div_eq_iff (denom_ne_zero _ _), denom_realGL]
  simp [M]
  linear_combination -2 * he

/-- Algebraicity of scaled completed E₂ under CM. -/
lemma cm_alg (hp : P.Integral) (hz : (minpoly ℚ (P.z : ℂ)).natDegree = 2) :
    P.C ∈ qbar := by
  obtain ⟨M, hM, hm, hs⟩ := cm_move hz
  have hC : (P.move M hM).C = -(M.det : ℂ) * P.C := by
    have hn : (M.det : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    dsimp only [Point.C, Point.move]
    rw [hm, div_pow, hs]
    field_simp
  obtain ⟨n, he⟩ : ∃ n : ℕ, M.det = n := ⟨_, (Int.toNat_of_nonneg hM.le).symm⟩
  obtain ⟨g, γ, hg⟩ := P.move_eq_slash_step M hM he
  rw [hg, Point.slash_C, he, Int.cast_natCast] at hC
  have eq : P.C = P.tup g 2 / (-(2 * (n : ℂ))) := by
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast g.pos.ne'
    rw [P.tup_two, hC]
    field_simp
    ring
  rw [eq]
  exact div_mem (int_alg (hp.tuple g 2)) (neg_mem (mul_mem (ofNat_mem ..) (natCast_mem ..)))

theorem seed_cm (hz : (minpoly ℚ (z : ℂ)).natDegree = 2) {Ω : ℂ} (hΩ : Ω ≠ 0)
    (h4 : E₄ z / (Ω / (ω)) ^ 4 ∈ qbar) (h6 : E₆ z / (Ω / (ω)) ^ 6 ∈ qbar) :
    Nonempty (Seed (1/Ω)) ∧ Nonempty (Seed (Ω / (ω))) := by
  have hw := two_pi_I_ne_zero
  let P : Point := ⟨z, ω / Ω⟩
  rw [div_eq_mul_inv, ← inv_pow, inv_div, mul_comm] at h4 h6
  have ha : P.A ∈ qbar := h4
  have hb : P.B ∈ qbar := h6
  obtain ⟨N, hN, hi⟩ := scale_integral ha hb
  have hs := mul_ne_zero hN (div_ne_zero hw hΩ)
  have hx := div_mem (im_alg hz) (natCast_mem qbar N)
  constructor
  · refine seed_nonempty hi hs hx (mul_mem (cm_alg hi hz) hx) ?_
    dsimp only [Point.C, Point.rescale, starE, corr, P]
    have hz' : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_ne_zero
    field_simp [I_ne_zero, Real.pi_ne_zero]
  · refine seed_nonempty hi hs (zero_mem _) (mul_mem (ofNat_mem _ 12) (natCast_mem _ N)) ?_
    rw [mul_zero, zero_add]
    dsimp only [Point.rescale, P]
    field_simp [I_ne_zero, Real.pi_ne_zero]

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
