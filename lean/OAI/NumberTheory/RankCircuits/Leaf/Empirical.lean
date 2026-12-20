module

public import OAI.NumberTheory.RankCircuits.Leaf.Entropy
public import OAI.NumberTheory.RankCircuits.Leaf.ProbPi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Leaf
open Finset Real
open scoped BigOperators

variable {P A B I : Type*} [Fintype P] [Nonempty P]

lemma avg_sq_le (f : P → ℝ) : (𝔼 p, f p)^2 ≤ 𝔼 p, (f p)^2 := by
  have h := expect_nonneg (s := univ) fun p _ => sq_nonneg (f p - (𝔼 q, f q))
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib] at h
  rw [Fintype.expect_const, ← expect_mul, ← mul_expect] at h
  linarith

lemma mass_law [DecidableEq A] (x : P → A) (a) :
    (law x).mass a = 𝔼 p, if x p = a then (1:ℝ) else 0 := by
  rw [law, Prob.mass_map, Prob.event_eq, avg_unif]

lemma Uniform.expect [Fintype A] [Nonempty A] {x : P → A} (h : Uniform x) (f : A → ℝ) :
    (𝔼 p, f (x p)) = 𝔼 a, f a := by
  rw [← avg_unif, ← avg_unif, ← show law x = _ from h]
  rfl

lemma Indep.expect_mul {x : P → A} {y : P → B} (h : Indep x y) (f : A → ℝ) (g : B → ℝ) :
    (𝔼 p, f (x p)*g (y p)) = (𝔼 p, f (x p)) * (𝔼 p, g (y p)) := by
  rw [← avg_unif, ← avg_unif, ← avg_unif]
  change (law (fun p => (x p,y p))).avg (fun z => f z.1 * g z.2) = _
  rw [show law _ = _ from h, Prob.avg_prod]
  simp only [← Prob.mul_avg, ← Prob.avg_mul]
  rfl

variable (I) [Fintype I] [Nonempty I] [DecidableEq I]

lemma empirical_mean (x : P → A) (a) :
    (𝔼 z : I → P, (law (x ∘ z)).mass a) = (law x).mass a := by
  classical
  simp only [mass_law]
  rw [expect_comm, ← Fintype.expect_const (ι := I) (𝔼 p, if x p = a then (1:ℝ) else 0)]
  exact expect_congr rfl fun i _ =>
    (uniform_coordinate (T := fun _ => P) i).expect (fun p => if x p = a then 1 else 0)

lemma empirical_var (x : P → A) (a) :
    (𝔼 z : I → P, ((law (x ∘ z)).mass a - (law x).mass a)^2) ≤
      (law x).mass a / Fintype.card I := by
  classical
  let u p : ℝ := if x p = a then 1 else 0
  let m := (law x).mass a
  have mu : (𝔼 p, u p) = m := (mass_law ..).symm
  let f p := u p - m
  have mf : (𝔼 p, f p) = 0 := by rw [expect_sub_distrib,Fintype.expect_const,mu,sub_self]
  have eq (z : I → P) : (law (x ∘ z)).mass a - m = 𝔼 i, f (z i) := by
    rw [expect_sub_distrib,Fintype.expect_const,mass_law]
    rfl
  change (𝔼 z : I → P, ((law (x ∘ z)).mass a - m)^2) ≤ _
  simp_rw [eq,pow_two,Fintype.expect_mul_expect]
  rw [expect_comm]
  refine expect_le univ_nonempty fun i _ => ?_
  rw [expect_comm,Fintype.expect_eq_sum_div_card,sum_eq_single_of_mem i (mem_univ _)]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [(uniform_coordinate (T := fun _ => P) i).expect (fun p => f p * f p)]
    have v (p) : f p * f p = u p - 2 * m * u p + m^2 := by
      unfold f u; split <;> ring
    simp_rw [v]
    rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect, mu]
    change _ ≤ m
    nlinarith
  · intro j _ h
    have ij : Indep (fun z : I → P => z i) (fun z => z j) :=
      (Mutual.pi {i}).of
        (fun _ _ e => congrFun e ⟨i,rfl⟩) (fun _ _ e => congrFun e ⟨j,h⟩)
    rw [ij.expect_mul, (uniform_coordinate (T := fun _ => P) i).expect f, mf, zero_mul]

lemma empirical_l1 (x : P → A) (a) :
    (𝔼 z : I → P, |(law (x ∘ z)).mass a - (law x).mass a|) ≤
      √(1 / Fintype.card I) := by
  apply le_sqrt_of_sq_le
  refine (avg_sq_le _).trans ?_
  simp_rw [sq_abs]
  exact (empirical_var ..).trans
    (div_le_div_of_nonneg_right ((law x).mass_le_one _) (by positivity))

private lemma log_bias (v : P → ℝ) (m ε : ℝ) (hv : ∀ p, v p ∈ Set.Icc 0 1)
    (hm : (𝔼 p, v p) = m) (he : 0 ≤ ε) (hvar : (𝔼 p, (v p - m)^2) ≤ m*ε) :
    m * -log m - ε ≤ 𝔼 p, v p * -log (v p) := by
  rcases (show 0 ≤ m from hm ▸ expect_nonneg (fun p _ => (hv p).1)).eq_or_lt with h|h
  · rw [← h,zero_mul]
    refine (sub_nonpos.mpr he).trans (expect_nonneg fun p _ =>
      mul_nonneg (hv p).1 (neg_nonneg.mpr (log_nonpos (hv p).1 (hv p).2)))
  have g (p) : m * (v p * -log m) - m * (v p - m) - (v p - m)^2 ≤ m * (v p * -log (v p)) := by
    rcases (hv p).1.eq_or_lt with e|e
    · rw [← e]; exact le_of_eq (by ring)
    have l := log_le_sub_one_of_pos (div_pos e h)
    rw [log_div e.ne' h.ne',le_sub_iff_add_le,le_div_iff₀ h] at l
    linear_combination (v p) * l
  have t := expect_le_expect (s := univ) fun p _ => g p
  rw [expect_sub_distrib,expect_sub_distrib, ← mul_expect, ← expect_mul, ← mul_expect,
    expect_sub_distrib,Fintype.expect_const, ← mul_expect, hm] at t
  apply le_of_mul_le_mul_left _ h
  linear_combination t + hvar

theorem empirical_entropy [Fintype A] (x : P → A) :
    H x - Fintype.card A / Fintype.card I ≤ (𝔼 z : I → P, H (x ∘ z)) ∧
    (𝔼 z : I → P, H (x ∘ z)) ≤ H x := by
  constructor
  · simp only [H,Prob.entropy,Prob.avg_eq_sum]
    rw [expect_sum_comm, div_eq_mul_inv, ← nsmul_eq_mul, ← card_univ, ← sum_const,
      ← sum_sub_distrib]
    exact sum_le_sum fun a _ => log_bias _ _ _
      (fun _ => ⟨Prob.mass_nonneg .., Prob.mass_le_one ..⟩)
      (empirical_mean ..) (by positivity)
      ((empirical_var ..).trans_eq (div_eq_mul_inv ..))
  · have sup (z : I → P) (a) (hz : 0 < (law (x ∘ z)).mass a) : 0 < (law x).mass a := by
      rw [← empirical_mean I]
      rw [Fintype.expect_eq_sum_div_card]
      exact div_pos (sum_pos' (fun _ _ => Prob.mass_nonneg ..)
        ⟨z,mem_univ _,hz⟩) (Nat.cast_pos.mpr Fintype.card_pos)
    refine (expect_le_expect (fun z _ =>
      (law _).entropy_le_cross (law x) (sup z))).trans ?_
    simp only [H,Prob.entropy,Prob.avg_eq_sum,expect_sum_comm, ← expect_mul, empirical_mean, le_refl]

end OAI.NumberTheory.RankCircuits.Leaf
