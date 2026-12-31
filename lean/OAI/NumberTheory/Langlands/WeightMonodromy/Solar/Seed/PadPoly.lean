module

public import OAI.NumberTheory.Langlands.PlacesDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# CRT polynomial for the pad

A monic polynomial over the integers of the base field, reducing to
powers of larger and larger Frobenius-fixed polynomials at each of
the given places. CRT coefficients independent of the degree; at
infinity this polynomial is very close to the leading power outside
the disk of radius two.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Polynomial _root_.NumberField Filter Topology
open scoped Classical

namespace Seed

variable {K : Type} [Field K] [NumberField K]

def size (v : FinPlace K) : ℕ := Nat.card (𝓞 K ⧸ v.asIdeal)

lemma size_gt (v : FinPlace K) : 1 < size v := Finite.one_lt_card

structure Good (s : Finset (FinPlace K)) (P : Polynomial (𝓞 K)) : Prop where
  monic : P.Monic
  pos : 0 < P.natDegree
  small (σ : K →+* ℂ) {z : ℂ}
    (h : (P.map (σ.comp (algebraMap (𝓞 K) K))).IsRoot z) : ‖z‖ ≤ 2
  red (v) (hv : v ∈ s) :
    ∃ n m : ℕ, n ≠ 0 ∧ m ≠ 0 ∧
      P.map (Ideal.Quotient.mk v.asIdeal) = (X ^ (size v ^ n) - X)^m

variable (s : Finset (FinPlace K))

private lemma crt : ∃ c : s → 𝓞 K, ∀ v w : s,
    Ideal.Quotient.mk w.val.asIdeal (c v) = if v = w then 1 else 0 := by
  let f : s → Ideal (𝓞 K) := fun v => v.val.asIdeal
  have cop : Pairwise (Function.onFun IsCoprime f) := by
    intro v w dne
    exact Ideal.isCoprime_of_isMaximal (fun h => dne (Subtype.ext (by ext : 1; exact h)))
  let a (v : s) : (w : s) → (𝓞 K ⧸ f w) := fun w => if v = w then 1 else 0
  choose c hc using fun v => ((Ideal.quotientInfRingEquivPiQuotient f cop).surjective.comp
    Ideal.Quotient.mk_surjective) (a v)
  exact ⟨c, fun v w => congrFun (hc v) w⟩

private def D := ∏ v : s, size v.val

variable {s}

private def M (v : s) := ∏ w ∈ Finset.univ.erase v, size w.val

private lemma D_pos : 0 < D s :=
  Finset.prod_pos (fun _ _ => (size_gt _).trans' zero_lt_one)

private lemma M_pos (v : s) : 0 < M v :=
  Finset.prod_pos (fun _ _ => (size_gt _).trans' zero_lt_one)

private lemma den (n : ℕ) (v : s) :
    size v.val ^ n * M v ^ n = D s ^ n := by
  rw [← mul_pow]
  congr 1
  exact Finset.mul_prod_erase _ (fun w : s => size w.val) (Finset.mem_univ v)

private def P (c : s → 𝓞 K) (n : ℕ) :=
  X^(D s ^ n) - ∑ v, C (c v) * (X^(D s ^ n) -
    (X^(size v.val ^ n) - X)^(M v ^ n))

private lemma gap {R : Type} [CommRing R] [IsDomain R] (q m : ℕ) (hq : 1 < q) :
    (X^(q*m) - (X^q - X)^m : Polynomial R).degree < ↑(q*m) := by
  have h : (X : Polynomial R).degree < (X^q : Polynomial R).degree := by simp [hq]
  rw [← degree_X_pow (R := R)]
  refine degree_sub_lt_left ?_ (monic_X_pow _).ne_zero ?_
  · rw [degree_X_pow, degree_pow, degree_sub_eq_left_of_degree_lt h,
      degree_X_pow]
    simp [mul_comm]
  · rw [(monic_X_pow _).leadingCoeff,
      ((monic_X_pow_sub (by simpa using h)).pow m).leadingCoeff]

private lemma clean (c : s → 𝓞 K) {n : ℕ} (hn : n ≠ 0) :
    (P c n).Monic ∧ 0 < (P c n).natDegree := by
  let t (v : s) : Polynomial (𝓞 K) :=
    X^(D s ^ n) - (X^(size v.val ^ n) - X)^(M v ^ n)
  have hg : (∑ v, C (c v) * t v).degree < ↑(D s ^ n) := by
    rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ ?_
    rw [mem_degreeLT]
    unfold t
    rw [← den n v]
    exact gap _ _ (one_lt_pow₀ (size_gt _) hn)
  refine ⟨monic_X_pow_sub hg, ?_⟩
  rw [← degree_X_pow (R:=𝓞 K)] at hg
  have hd : (P c n).degree = (D s ^ n : ℕ) :=
    (degree_sub_eq_left_of_degree_lt hg).trans (degree_X_pow _)
  rw [natDegree, hd]
  exact pow_pos D_pos n

private lemma close {x : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) (m : ℕ) :
    ‖1 - (1-x)^m‖ ≤ Real.exp (m*r) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = ‖x + (1-(1-x)^m)*(1-x)‖ := by congr 1; ring
      _ ≤ r + (Real.exp (m*r)-1) * (Real.exp r) :=
        (norm_add_le ..).trans (add_le_add hx <| (norm_mul_le ..).trans <|
          mul_le_mul ih (by
            refine (norm_sub_le ..).trans ?_
            rw [norm_one, add_comm]
            exact (add_le_add_left hx _).trans (Real.add_one_le_exp _))
            (norm_nonneg _) ((norm_nonneg _).trans ih))
      _ ≤ _ := by
        rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add]
        linarith [Real.add_one_le_exp r]

private lemma close' {z : ℂ} (hz : 2 < ‖z‖) {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    ‖(z^(q*m)-(z^q-z)^m)/z^(q*m)‖ ≤ Real.exp (m*(2/2^q))-1 := by
  have hz' : z ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [sub_div, div_self (pow_ne_zero _ hz'), pow_mul, ← div_pow, sub_div,
    div_self (pow_ne_zero _ hz')]
  apply close
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  rw [norm_div, norm_pow, pow_succ', pow_succ']
  rw [div_mul_eq_div_div, div_self (by linarith), div_mul_eq_div_div, div_self (by norm_num)]
  gcongr

private def error (v : s) (n : ℕ) : ℝ :=
  Real.exp ((M v ^ n : ℕ)*(2/2^(size v.val ^ n))) - 1

private lemma lim (v : s) : Tendsto (error v) atTop (𝓝 0) := by
  let q := size v.val
  have hq : 1 < q := size_gt _
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (M v) hq
  suffices Tendsto (fun n : ℕ => (M v ^ n : ℕ) / (2^(q^n):ℝ)) atTop (𝓝 0) by
    have a := ((this.mul_const 2).rexp.sub_const 1)
    simp only [zero_mul, Real.exp_zero, sub_self] at a
    refine a.congr (fun _ => ?_)
    unfold error q
    rw [div_mul_eq_mul_div, mul_div_assoc]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_pow_atTop_atTop_of_one_lt hq)) (fun _ => by positivity)
  intro n
  rw [Function.comp_apply, ← Nat.cast_pow, ← pow_mul, mul_comm n k, pow_mul]
  beta_reduce
  gcongr

private lemma small (c : s → 𝓞 K) (σ : 𝓞 K →+* ℂ) (n : ℕ)
    (hn : (∑ v, ‖σ (c v)‖ * error v n) < 1)
    {z : ℂ} (hz : ((P c n).map σ).IsRoot z) : ‖z‖ ≤ 2 := by
  by_contra! h
  have hz' : z ≠ 0 := norm_pos_iff.mp (by linarith)
  simp only [IsRoot, P, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_sum,
    Polynomial.map_mul, map_C, eval_sub, eval_pow, eval_finsetSum, eval_X, eval_mul, eval_C,
    sub_eq_zero] at hz
  apply hn.not_ge
  rw [← norm_one (α:=ℂ), ← div_self (pow_ne_zero (D s ^ n) hz')]
  nth_rw 1 [hz]
  rw [Finset.sum_div]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun v _ => ?_))
  rw [mul_div_assoc, norm_mul, ← den n v]
  exact mul_le_mul_of_nonneg_left (close' h (pow_ne_zero _ (ne_zero_of_lt (size_gt _))) _) (norm_nonneg _)

theorem exists_good (s : Finset (FinPlace K)) : ∃ p, Good s p := by
  obtain ⟨c,hc⟩ := crt s
  have hm : ∀ᶠ n in atTop, ∀ σ : K →+* ℂ,
      ∑ v, ‖σ (c v)‖ * error v n < 1 := by
    refine eventually_all.mpr (fun σ => ?_)
    have t := tendsto_finsetSum Finset.univ (fun v _ => (lim v).const_mul ‖σ (c v)‖)
    simp only [mul_zero, Finset.sum_const_zero] at t
    exact t.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hn, hm⟩ := ((eventually_gt_atTop 0).and hm).exists
  refine ⟨P c n, (clean c hn.ne').1, (clean c hn.ne').2,
    fun σ => small c _ n (hm σ), fun v hv => ?_⟩
  let w : s := ⟨v, hv⟩
  refine ⟨n, M w ^ n, hn.ne', pow_ne_zero _ (M_pos w).ne', ?_⟩
  have hcv : ∀ i : s, Ideal.Quotient.mk v.asIdeal (c i) =
      if i = w then 1 else 0 := fun i => hc i w
  simp only [P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sum,
    Polynomial.map_mul, map_X, map_C, hcv, apply_ite C, map_one, map_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, sub_sub_cancel]
  rfl

end Seed

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
