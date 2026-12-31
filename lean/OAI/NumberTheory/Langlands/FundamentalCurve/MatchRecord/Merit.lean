module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.API
public import OAI.NumberTheory.Langlands.Recording.RecorderAPI
import OAI.NumberTheory.Langlands.Recording.Record.DriftAverage
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.SampleMoments

/-!
# Retaining match merit

With drift small, merit persists in average. Restricting the active
set multiplies it by a factor corresponding to the single-site
probability of remaining active.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord

open Probability.Langlands

open Gap Recording
open scoped BigOperators

variable {I S K : Type} [Fintype I] (M : Match I S) {n : ℕ}

/-- Contribution of one possible active edge to the dot test normalized
at the scale of the total site count. -/
def edge (ω : Sample I n) (s : S) (i : I) : ℝ :=
  row ω.1 i (fun k => bipolar (ω.2 (M.p s i,k))) /
    (√(Fintype.card I) * √n)

def edges (ω : Sample I n) (s : S) : ℝ :=
  ∑ i ∈ M.A, edge M ω s i

lemma edges_eq (ω : Sample I n) :
    edges M ω = density M • M.dot ω := by
  funext s
  rw [Pi.smul_apply,smul_eq_mul, Match.dot_eq, Match.read,density,edges]
  unfold edge
  rw [← Finset.sum_div]
  rcases M.A.eq_empty_or_nonempty with h|h
  · simp [h]
  have hr : √M.r ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr h.card_pos)
  rw [div_div, div_mul_div_comm, mul_left_comm (√(Fintype.card I)),
    mul_div_mul_left _ _ hr]

variable [DecidableEq I]

lemma cov_edge (hn : 0 < n) (s : S) (i j : I) :
    (𝔼 ω : Sample I n, edge M ω s i * edge M ω s j)
      = if i = j then (1:ℝ) / Fintype.card I else 0 := by
  rw [expect_sample]
  simp only [edge, div_mul_div_comm, ← Finset.expect_div, row_two, ← sq,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  split
  · subst j
    simp [dotProduct, ← sq]
    rw [mul_comm, ← div_div, div_self (Nat.cast_ne_zero.mpr hn.ne'),one_div]
  · simp

lemma edges_bound (hn : 0 < n) (s : S) (f : I → ℝ) {b : ℝ}
    (hf : ∀ i ∈ M.A, |f i| ≤ b) :
    𝔼 ω : Sample I n, (∑ i ∈ M.A, f i * edge M ω s i)^2 ≤ b^2 := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm,
    mul_mul_mul_comm (f _) (edge ..) (f _), ← Finset.mul_expect,
    cov_edge M hn, mul_ite, mul_zero]
  calc
    _ = ∑ i ∈ M.A, f i ^ 2 / Fintype.card I := by simp [sq, div_eq_mul_inv]
    _ ≤ ∑ _i ∈ M.A, b ^ 2 / Fintype.card I :=
      Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_right
        (sq_le_sq.mpr ((hf i hi).trans (le_abs_self _))) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← sq, mul_div_left_comm]
      exact mul_le_of_le_one_right (sq_nonneg _) (div_le_one_of_le₀
        (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity))

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]

lemma avg_edges [Finite S] {X : S → C} (F : Score (Sb (bipro X))) :
    (𝔼 ω : Sample I n, F.width (edges M ω)) = merit M F n := by
  simp only [edges_eq,Score.width_smul,abs_of_nonneg (density_nonneg M),
    ← Finset.mul_expect, merit]

variable [Fintype K] (d : K → Bool)

def probe (ω : Sample I n) (z : Both (I × K)) (s : S) :=
  ∑ i ∈ M.A, (if ∀ k, z.left (i,k) = d k then (1:ℝ) else 0) * edge M ω s i

lemma probe_sq (hn : 0 < n) (z : Both (I × K)) (s : S) :
    𝔼 ω : Sample I n, (probe M d ω z s)^2 ≤ 1 := by
  simpa [probe] using edges_bound M hn s
    (fun i => if ∀ k, z.left (i,k) = d k then (1:ℝ) else 0) (b := 1)
    (fun _ _ => by split <;> simp)

omit [DecidableEq I] in
lemma probe_test (ω : Sample I n) (z : Both (I × K)) :
    Record.test (r := labels M K) (probe M d ω) z = edges (outMatch M d z) ω := by
  funext a
  rw [Record.test, probe, edges, outMatch]
  dsimp only
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [one_mul]; rfl
  · rw [zero_mul]

variable [DecidableEq K]

lemma success (p : I × K → Bool → ℝ) (h : ∀ ik, ∑ b, p ik b = 1) (i : I) :
    ∑ l : I × K → Bool, (∏ a, p a (l a)) * (if ∀ k, l (i,k) = d k then 1 else 0)
      = ∏ k, p (i,k) (d k) := by
  let q (a : I × K) (b) := if a.1 = i ∧ b ≠ d a.2 then (0:ℝ) else p a b
  have step (l : I × K → Bool) :
      (∏ a, p a (l a)) * (if ∀ k, l (i,k) = d k then 1 else 0) = ∏ a, q a (l a) := by
    split
    · rename_i hl
      rw [mul_one]
      refine Finset.prod_congr rfl ?_
      rintro ⟨j,k⟩ -
      by_cases h : j = i
      · subst j; simp [q,hl]
      · simp [q,h]
    · rename_i hl
      obtain ⟨k,hk⟩ := not_forall.mp hl
      rw [mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ (i,k)) (by simp [q,hk])).symm
  simp only [step]
  rw [← Fintype.prod_sum q, Fintype.prod_prod_type,
    Finset.prod_eq_single i _ (by simp)]
  · simp [q]
  · intro j _ hj
    simp at h
    simp [q,hj,h]

variable [Tensor C] [TensorMeasured C] {A : Room (I × K) C} (P : A.PairLayers Bool)
  (ha : A.Pos) (hp : ∀ i j, (P i j).Valid)

def prob (s : S) (i : I) :=
  ∏ k, Record.fraction P (i,k) (M.p s i,k) (d k)

include ha hp

omit [LengthComplete C] in
lemma cond_probe (ω : Sample I n) (s : S) :
    Record.cond (rep M K) P (labels M K) (probe M d ω) s =
    ∑ i ∈ M.A, prob M d P s i * edge M ω s i := by
  simp only [Record.cond, probe, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  exact congrArg (· * edge M ω s i)
    (success d (fun a => Record.fraction P a (rep M K s a))
      (fun _ => Record.sum_fraction P hp ha _ _) i)

variable {M P}

omit [DecidableEq K] in
public lemma keep [Finite S] {X : S → C} {F : Score (Sb (bipro X))} {ε t c : ℝ}
    (hf : F.InRange (-1) 1) (hx : 0 < len C (bipro X)) (hn : 0 < n)
    (h : Record.Drift (rep M K) P (Both.ordered (rep M K)) F ε) (he : 0 ≤ ε)
    (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hprob : ∀ s, ∀ i ∈ M.A, |c - ∏ k, Record.fraction P (i,k) (M.p s i,k) (d k)| ≤ t) :
    c * merit M F n ≤
      ∑ z, weight M P X z * merit (outMatch M d z) (grade M P F z) n
      + 2 * ε + 2 * t := by
  classical
  let := Fintype.ofFinite S
  have key := h.average he hf hp ha hx (fun ω => c • edges M ω) (probe M d)
    (probe_sq M d hn) ht (fun s => by
      simp only [Pi.smul_apply, smul_eq_mul, edges, Finset.mul_sum, cond_probe M d P ha hp,
        ← Finset.sum_sub_distrib, ← sub_mul]
      exact edges_bound M hn _ (fun i => c - prob M d P s i) (hprob s))
  simpa only [Score.width_smul, abs_of_nonneg hc, ← Finset.mul_expect, avg_edges,
    probe_test] using key

end OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord
