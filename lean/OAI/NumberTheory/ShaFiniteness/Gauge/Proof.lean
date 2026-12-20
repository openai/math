module

public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic
public import OAI.NumberTheory.ShaFiniteness.Op.Cost

/-!
# Integrality, height and inversion for the gauge matrix
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Gauge

open OAI.NumberTheory.RankCircuits NSA Growth
open Polynomial Finset

section finite

variable {K : Type} [Field K]

lemma binomial_sum {J : ℕ} (i j : Fin J) :
    (∑ b : Fin J, (-1 : K)^(b.val-j.val) * b.val.choose j.val * i.val.choose b.val) =
      if i = j then 1 else 0 := by
  have t : (X : K[X]) ^ i.val =
      ∑ b : Fin J, (X + C (-1 : K)) ^ b.val * C (i.val.choose b.val : K) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun b ↦ (X + C (-1 : K)) ^ b * C (i.val.choose b : K))]
    calc
      (X : K[X]) ^ i.val = ((X + C (-1 : K)) + 1) ^ i.val := by simp
      _ = ∑ b ∈ range (i.val+1), (X + C (-1 : K)) ^ b * C (i.val.choose b : K) := by
        rw [add_pow]
        simp
      _ = _ := by
        refine sum_subset (range_mono i.isLt) ?_
        intro b _ hb
        rw [mem_range, not_lt] at hb
        simp [Nat.choose_eq_zero_of_lt (show i.val < b from hb)]
  have h := congrArg (fun p : K[X] ↦ p.coeff j.val) t.symm
  simpa only [finsetSum_coeff, coeff_mul_C, coeff_X_add_C_pow, coeff_X_pow,
    Fin.val_inj, eq_comm (a := j)] using h

lemma rows_mul_inv {x : K} (hx : x ≠ 0) (J : ℕ) :
    rows x J 0 * inv x J = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = (∑ b : Fin J, (-1 : K)^(b.val-j.val) * b.val.choose j.val * i.val.choose b.val) *
        (x ^ i.val * x⁻¹ ^ j.val) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro b _
      simp only [rows, inv, Matrix.of_apply, zero_mul, add_zero]
      ring
    _ = _ := by
      rw [binomial_sum]
      split
      · subst j
        rw [← mul_pow, mul_inv_cancel₀ hx, one_pow, one_mul]
      · rw [zero_mul]

lemma norm_choose (m i : ℕ) :
    ‖(m.choose i : ℂ)‖ ≤ Real.exp m := by
  rw [Complex.norm_natCast]
  calc
    _ ≤ 2^m := by exact_mod_cast Nat.choose_le_two_pow m i
    _ ≤ Real.exp 1 ^ m := pow_le_pow_left₀ (by norm_num) (by
      linarith [Real.add_one_le_exp (1 : ℝ)]) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]
lemma rows_bound {x : K} (v : Arch K) (hx : ‖v x‖ ≤ Real.exp 1)
    (J r : ℕ) (i j : Fin J) :
    ‖v (rows x J r i j)‖ ≤ Real.exp ((2 * (1+r)) * J) := by
  simp only [rows, Matrix.of_apply, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
    (norm_choose ..) (norm_nonneg _) (by positivity)) ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith [show (i.val : ℝ) < J by exact_mod_cast i.isLt]

lemma inv_bound {x : K} {C : ℝ} (v : Arch K) (hc : 0 ≤ C)
    (hx : ‖v x⁻¹‖ ≤ Real.exp C) (J : ℕ) (i j : Fin J) :
    ‖v (inv x J i j)‖ ≤ Real.exp ((1+C) * J) := by
  simp only [inv, Matrix.of_apply, map_mul, map_pow, map_natCast, map_neg, map_one,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine le_trans (mul_le_mul (norm_choose ..)
    (pow_le_pow_left₀ (norm_nonneg _) hx _) (by positivity) (by positivity)) ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hi : (i.val : ℝ) < J := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < J := by exact_mod_cast j.isLt
  linarith [mul_le_mul_of_nonneg_left hj.le hc]

end finite

variable {D : Script} (g : Gauge D)

lemma h_unit (σ : D.Br) (q : Nat.Primes) (v : FinEmb D.K q) : ‖v (g.h σ)‖ = 1 :=
  g.unit q (v.comp (σ⁻¹ : D.Br))

lemma h_ne_zero (σ : D.Br) : g.h σ ≠ 0 := by
  intro he
  have h := g.h_unit σ ⟨2, Nat.prime_two⟩ (Classical.arbitrary _)
  simp [he] at h

lemma h_arch (σ : D.Br) (v : Arch D.K) : ‖v (g.h σ)‖ ≤ Real.exp 1 :=
  g.arch (v.comp (σ⁻¹ : D.Br))

lemma h_integral (σ : D.Br) : IsIntegral ℤ (g.h σ) :=
  integral_of_fin fun q v ↦ (g.h_unit σ q v).le

lemma h_integral_inv (σ : D.Br) : IsIntegral ℤ (g.h σ)⁻¹ := by
  apply integral_of_fin
  intro q v
  rw [map_inv₀, norm_inv, g.h_unit, inv_one]

lemma GB : g.G 0 * g.B = 1 := by
  funext σ
  simp only [G,B,Pi.mul_apply,Pi.one_apply]
  rw [← Op.inflate_mul, ← Op.inflate_one g.port]
  unfold Gmat Bmat
  rw [← Op.ofMatrix_mul, ← Op.ofMatrix_one]
  congr 2
  standardize
  exact rows_mul_inv (g.h_ne_zero σ) _

lemma BG : g.B * g.G 0 = 1 := by
  funext σ
  simp only [G,B,Pi.mul_apply,Pi.one_apply]
  rw [← Op.inflate_mul, ← Op.inflate_one g.port]
  unfold Gmat Bmat
  rw [← Op.ofMatrix_mul, ← Op.ofMatrix_one]
  congr 2
  standardize
  exact mul_eq_one_comm.mpr (rows_mul_inv (g.h_ne_zero σ) _)

lemma Gpure (r : ℕ) : (g.G r).Pure := by
  intro σ
  simp [G, Gmat]

lemma Bpure : g.B.Pure := by
  intro σ
  simp [B, Bmat]

lemma Gintegral (r : ℕ) (σ : D.Br) : (g.G r σ).Integral := by
  rw [G, Op.inflate_integral]
  standardize
  classical
  intro i j a
  simp only [Matrix.map_apply, MonoidAlgebra.coeff_single]
  rw [Finsupp.single_apply]
  split
  · exact ((g.h_integral σ).pow _).mul (isIntegral_natCast _)
  · exact isIntegral_zero

lemma Bintegral (σ : D.Br) : (g.B σ).Integral := by
  rw [B, Op.inflate_integral]
  standardize
  classical
  intro i j a
  simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split
  · exact ((isIntegral_one.neg.pow _).mul (isIntegral_natCast _)).mul
      ((g.h_integral_inv σ).pow _)
  · exact isIntegral_zero

lemma Gbdd (r : ℕ) (σ : D.Br) :
    (g.G r σ).Bdd (std (2 * (1+(r : ℝ))) * g.J) := by
  rw [G, Op.inflate_bdd]
  standardize
  classical
  intro i j a v
  simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split
  · exact rows_bound _ (g.h_arch σ v) ..
  · simp [Real.exp_nonneg]

lemma Bbdd (σ : D.Br) :
    ∃ C : ℝ, 0 ≤ C ∧ (g.B σ).Bdd (std C * g.J) := by
  obtain ⟨c, hc⟩ := (Set.finite_range (fun v : Arch D.K ↦ ‖v (g.h σ)⁻¹‖)).bddAbove
  refine ⟨1 + max c 0, by positivity, ?_⟩
  rw [B, Op.inflate_bdd]
  standardize
  classical
  intro i j a v
  simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split
  · exact inv_bound v (le_max_right c 0)
      ((hc (Set.mem_range_self v)).trans ((le_max_left c 0).trans (by
        linarith [Real.add_one_le_exp (max c 0)]))) _ _ _
  · simp [Real.exp_nonneg]

lemma good_of (X : D.R) {c : ℝ} (hc : 0 ≤ c)
    (hb : X.Bdd (std c * g.J)) (hi : X.Integral) (hp : X.Pure) :
    X.Good D.n ∧ X.cost D.n ≤ c * sts ((g.J : ℝˢ) / D.n) := by
  have hn : 1 ≺ (D.n : ℝˢ) := Fits.large (S := D.S)
  have h := has_sts (show (g.J : ℝˢ) / (D.n : ℝˢ) ≼ 1 by trop [g.fits])
  refine hb.good ⟨_, Set.finite_singleton _, hp⟩ hi ?_ (mul_nonneg hc ?_)
  · rw [mul_div_assoc]
    exact (HasSt.of_std c).mul h
  · exact (HasSt.zero.le h).mpr (by trop)

lemma Ggood (r : ℕ) : (g.G r).Good := fun σ ↦
  (g.good_of _ (by positivity) (g.Gbdd r σ) (g.Gintegral r σ) (g.Gpure r σ)).1

lemma Bgood : g.B.Good := by
  intro σ
  obtain ⟨C, hc, hb⟩ := g.Bbdd σ
  exact (g.good_of _ hc hb (g.Bintegral σ) (g.Bpure σ)).1

theorem ok : g.OK where
  Ggood := g.Ggood
  Gpure := g.Gpure
  Bgood := g.Bgood
  Bpure := g.Bpure
  extraGood r σ := (g.Ggood r σ).mul (g.Bgood σ)
  extraPure r σ := (g.Gpure r σ).mul (g.Bpure σ)
  GB := g.GB
  BG := g.BG
  cost σ := by
    simpa using (g.good_of _ (by positivity)
      (g.Gbdd 0 σ) (g.Gintegral 0 σ) (g.Gpure 0 σ)).2

end OAI.NumberTheory.ShaFiniteness.Gauge
