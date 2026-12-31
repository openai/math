module

public import OAI.NumberTheory.Langlands.Param.Approx
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Separable
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.LinearCombination

/-!
# From approximate to exact roots by a polynomial Newton iteration
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open Polynomial Finset

variable {F S : Type} [NormedField F] {R : Subalgebra F (S → F)}
variable {K : Type} [Field K] (e : S → K →+* F)
variable (mem : ∀ a, (fun x => e x a) ∈ R)

include mem

/-- Scale out nonintegral coefficients. -/
private theorem scaled (u : Uniform R) (ha : Approx R)
    (small : ∃ a : F, 0 < ‖a‖ ∧ ‖a‖ < 1)
    (p : K[X]) (pm : p.Monic) (hp : 0 < p.natDegree) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∃ f ∈ R,
      (∀ x, ‖f x‖ ≤ M) ∧ ∀ x, ‖p.eval₂ (e x) (f x)‖ ≤ ε := by
  let n := p.natDegree
  obtain ⟨B, B1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ i < n, ∀ x, ‖e x (p.coeff i)‖ ≤ B := by
    choose M hM using fun i => u.bounded (mem (p.coeff i))
    obtain ⟨b, hb⟩ := ((range n).finite_toSet.image M).bddAbove
    exact ⟨max 1 b, le_max_left .., fun i hi x =>
      (hM i x).trans ((hb ⟨i, mem_range.mpr hi, rfl⟩).trans (le_max_right ..))⟩
  have Bpos := one_pos.trans_le B1
  obtain ⟨a, apos, ab⟩ : ∃ a : F, 0 < ‖a‖ ∧ ‖a‖ ≤ 1 / B := by
    obtain ⟨b, bp, bl⟩ := small
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos one_pos Bpos) bl
    exact ⟨b ^ m, by rw [norm_pow]; exact pow_pos bp _, by rw [norm_pow]; exact hm.le⟩
  have a1 := ab.trans ((div_le_one Bpos).mpr B1)
  have anz := norm_pos_iff.mp apos
  refine ⟨‖a‖⁻¹, (one_le_inv₀ apos).mpr a1, fun ε he => ?_⟩
  let c (i : ℕ) (x : S) := a ^ (n - i) * e x (p.coeff i)
  have cm (i) (_ : i < n) : c i ∈ R :=
    R.mul_mem (R.algebraMap_mem _) (mem _)
  have cb (i) (hi : i < n) (x) : ‖c i x‖ ≤ 1 := by
    dsimp only [c]
    rw [norm_mul, norm_pow]
    have le : ‖a‖ ^ (n - i) ≤ ‖a‖ :=
      (pow_le_pow_of_le_one apos.le a1 (show 1 ≤ n - i by omega)).trans_eq (pow_one _)
    exact (mul_le_mul le (hB _ hi x) (norm_nonneg _) apos.le).trans
      ((le_div_iff₀ Bpos).mp ab)
  obtain ⟨g, gm, gb, h⟩ := ha n hp c cm cb _ (mul_pos (pow_pos apos n) he)
  let f x := a⁻¹ * g x
  refine ⟨f, R.mul_mem (R.algebraMap_mem _) gm, fun x => ?_, fun x => ?_⟩
  · dsimp only [f]
    rw [norm_mul, norm_inv]
    exact mul_le_of_le_one_right (inv_pos.mpr apos).le (gb x)
  · apply le_of_mul_le_mul_left _ (pow_pos apos n)
    have gx : g x = a * f x := (mul_inv_cancel_left₀ anz _).symm
    specialize h x
    rw [gx] at h
    rw [← norm_pow a, ← norm_mul]
    rw [norm_pow]
    refine le_trans (le_of_eq (congrArg norm ?_)) h
    rw [eval₂_eq_sum_range, sum_range_succ, pm.coeff_natDegree, map_one, one_mul,
      add_comm, mul_add, ← mul_pow, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    dsimp only [c]
    rw [mul_pow a, mul_mul_mul_comm _ _ (a ^ i), ← pow_add,
      Nat.sub_add_cancel (mem_range.mp hi).le]

omit mem in
private theorem newton_poly (p : K[X]) (hp : p.Separable) :
    ∃ b q : K[X], p.comp (X + b * p) = q * p ^ 2 := by
  obtain ⟨a, b, eq⟩ := hp
  obtain ⟨d, hd⟩ := exists_mul_sq_add_linear_part_eq_eval_add (p.map C) X (-b * p)
  rw [derivative_map] at hd
  have h (p q : K[X]) : p.eval₂ C q = p.comp q := rfl
  simp only [eval_map, h, comp_X] at hd
  refine ⟨-b, d * b ^ 2 + a, ?_⟩
  rw [← hd]
  linear_combination -p * eq

private theorem eval_mem {f} (hf : f ∈ R) (q : K[X]) :
    (fun x => q.eval₂ (e x) (f x)) ∈ R := by
  induction q using Polynomial.induction_on with
  | C a => simpa only [eval₂_C] using mem a
  | add q r hq hr =>
    simp only [eval₂_add]
    exact R.add_mem hq hr
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    simp only [eval₂_mul, eval₂_X] at ih ⊢
    exact R.mul_mem ih hf

private theorem eval_bound (u : Uniform R) (q : K[X]) (M : ℝ) (hM : 1 ≤ M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x y, ‖y‖ ≤ M → ‖q.eval₂ (e x) y‖ ≤ B := by
  induction q using Polynomial.induction_on with
  | C a =>
    obtain ⟨B, h⟩ := u.bounded (mem a)
    exact ⟨max 1 B, le_max_left .., fun x y _ => by
      rw [eval₂_C]; exact (h x).trans (le_max_right ..)⟩
  | add q r hq hr =>
    obtain ⟨A, a1, ha⟩ := hq
    obtain ⟨B, b1, hb⟩ := hr
    refine ⟨A + B, a1.trans (le_add_of_nonneg_right (zero_le_one.trans b1)), fun x y hy => ?_⟩
    rw [eval₂_add]
    exact (norm_add_le ..).trans (add_le_add (ha _ _ hy) (hb _ _ hy))
  | monomial n a ih =>
    obtain ⟨B, b1, hb⟩ := ih
    refine ⟨B * M, one_le_mul_of_one_le_of_one_le b1 hM, fun x y hy => ?_⟩
    rw [pow_succ, ← mul_assoc, eval₂_mul, eval₂_X, norm_mul]
    exact mul_le_mul (hb _ _ hy) hy (norm_nonneg _) (zero_le_one.trans b1)

open Filter Topology

private theorem sep_root [IsUltrametricDist F] [CompleteSpace F]
    (u : Uniform R) (ha : Approx R)
    (small : ∃ a : F, 0 < ‖a‖ ∧ ‖a‖ < 1)
    (p : K[X]) (pm : p.Monic) (hp : 0 < p.natDegree) (ps : p.Separable) :
    ∃ f ∈ R, ∀ x, p.eval₂ (e x) (f x) = 0 := by
  obtain ⟨M, hm, approx⟩ := scaled e mem u ha small p pm hp
  obtain ⟨b, q, eq⟩ := newton_poly p ps
  obtain ⟨B, bp, hb⟩ := eval_bound e mem u b M hm
  obtain ⟨D, _, hq⟩ := eval_bound e mem u q M hm
  let A := max B D
  have hA := bp.trans (le_max_left B D)
  have pos : 0 < A := one_pos.trans_le hA
  obtain ⟨r, rp, r1⟩ := exists_between (show (0 : ℝ) < 1 from one_pos)
  obtain ⟨g, gm, gb, gh⟩ := approx _ (div_pos rp pos)
  let step (f : S → F) x := (X + b * p).eval₂ (e x) (f x)
  let v (n : ℕ) := step^[n] g
  have vs n : v (n + 1) = step (v n) := Function.iterate_succ_apply' ..
  have vm n : v n ∈ R := by
    induction n with
    | zero => exact gm
    | succ n ih => rw [vs]; exact eval_mem e mem ih _
  have dec n x (h : ‖v n x‖ ≤ M) :
      ‖v (n + 1) x - v n x‖ ≤ A * ‖p.eval₂ (e x) (v n x)‖ := by
    rw [vs]
    dsimp only [step]
    rw [eval₂_add, eval₂_X, eval₂_mul, add_sub_cancel_left, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hb _ _ h).trans (le_max_left ..)) (norm_nonneg _)
  have inv (x) (n) :
      ‖v n x‖ ≤ M ∧ A * ‖p.eval₂ (e x) (v n x)‖ ≤ r ^ (n + 1) := by
    induction n with
    | zero => exact ⟨gb x, by rw [pow_one]; exact (le_div_iff₀' pos).mp (gh x)⟩
    | succ n ih =>
      have er : A * ‖p.eval₂ (e x) (v n x)‖ ≤ r :=
        ih.2.trans ((pow_le_pow_of_le_one rp.le r1.le (Nat.succ_pos n)).trans_eq (pow_one _))
      constructor
      · rw [← sub_add_cancel (v (n + 1) x) (v n x)]
        exact (IsUltrametricDist.norm_add_le_max ..).trans
          (max_le ((dec n x ih.1).trans (er.trans (r1.le.trans hm))) ih.1)
      · rw [vs]
        dsimp only [step]
        rw [← eval₂_comp, eq, eval₂_mul, eval₂_pow, norm_mul, norm_pow, pow_succ r (n + 1)]
        set err := ‖p.eval₂ (e x) (v n x)‖
        calc
          _ ≤ A * (A * err ^ 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ((hq _ _ ih.1).trans (le_max_right ..)) (sq_nonneg _))
            pos.le
          _ = (A * err) * (A * err) := by ring
          _ ≤ _ := mul_le_mul ih.2 er (mul_nonneg pos.le (norm_nonneg _)) (pow_nonneg rp.le _)
  have dv x n : dist (v n x) (v (n + 1) x) ≤ r * r ^ n := by
    rw [dist_comm, dist_eq_norm, ← pow_succ']
    exact (dec _ _ (inv x n).1).trans (inv x n).2
  have lim (x) : ∃ c, Tendsto (fun n => v n x) atTop (𝓝 c) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ r1 (dv x))
  choose f hf using lim
  have ht : Tendsto (fun n : ℕ => r * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one rp.le r1).const_mul r
  refine ⟨f, u.closed (fun ε he => ?_), fun x => ?_⟩
  · obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (mul_pos he (sub_pos.mpr r1)))).exists
    refine ⟨_, vm n, fun x => ?_⟩
    rw [← dist_eq_norm, dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto _ _ r1 (dv x) (hf x) n).trans
      ((div_le_iff₀ (sub_pos.mpr r1)).mpr (le_of_lt hn))
  · refine tendsto_nhds_unique (((p.continuous_eval₂ (e x)).tendsto _).comp (hf x))
      (squeeze_zero_norm' (Eventually.of_forall (fun n => ?_)) ht)
    exact (le_mul_of_one_le_left (norm_nonneg _) hA).trans
      ((inv x n).2.trans_eq (pow_succ' _ _))

omit mem

public theorem approxTheorem : ApproxTheorem := by
  intro p hp F S _ _ _ _ small R u frob ha K _ e mem P pm pi
  cases isEmpty_or_nonempty S
  · exact ⟨_, R.zero_mem, fun x => isEmptyElim x⟩
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have : CharP K p := ⟨fun n => by
    rw [← (e x₀).injective.eq_iff, map_natCast, map_zero]
    exact CharP.cast_eq_zero_iff F p n⟩
  obtain ⟨n, q, qs, rfl⟩ := exists_separable_of_irreducible p pi hp.out.ne_zero
  have qm := (monic_expand_iff (pow_pos hp.out.pos n)).mp pm
  have qn := pi.natDegree_pos
  rw [natDegree_expand] at qn
  obtain ⟨f, fm, hf⟩ := sep_root e mem u ha small q qm
    (Nat.pos_of_mul_pos_right qn) qs
  have perf (i : ℕ) : ∃ g ∈ R, ∀ x, g x ^ (p ^ i) = f x := by
    induction i with
    | zero => exact ⟨f, fm, by simp⟩
    | succ i ih =>
      obtain ⟨g, gm, hg⟩ := ih
      obtain ⟨w, wm, hw⟩ := frob g gm
      exact ⟨w, wm, fun x => by rw [pow_succ', pow_mul, hw, hg]⟩
  obtain ⟨g, gm, hg⟩ := perf n
  exact ⟨g, gm, fun x => by rw [eval_map, expand_eq_comp_X_pow, eval₂_comp,
    eval₂_pow, eval₂_X, hg, hf]⟩

end OAI.NumberTheory.Langlands.Param
