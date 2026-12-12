module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Binomial
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# ArithmeticOrbits rates at embeddings

For *p-adic Schanuel* §10.3 and related work.
Repackages earlier height and log lemmas for embeddings into
the **completed** local algebraic closures, and gives an
elementary API for upper bounds on budgets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.LocalEstimates.Facet

open Arith Real VolumeComparison.Puiseux
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K]

private theorem through_mean {f : Emb K → ℝ} {g : (v : Option Nat.Primes) →
    (K →+* completedAt v) → ℝ}
    (hf : Emb.light f) {r} (hr : Emb.mean K f = r)
    (hg : ∀ v : Emb K, f v = g v.base v.cHom) :
    HasSum (fun v => 𝔼 σ, g v σ) r := by
  rw [← hr]
  convert hf.hasSum using 1
  funext v
  rw [Emb.contribution_apply, Emb.localMean_eq_expect]
  exact (Fintype.expect_equiv (Emb.completedEquiv v) _ _ (fun σ => by
    rw [Emb.completedEquiv_eq]; exact hg _)).symm

lemma hasSum_log (x : K) :
    HasSum (fun v => 𝔼 σ : K →+* completedAt v, log ‖σ x‖) 0 :=
  through_mean (Emb.light_log x) (Emb.product_formula x)
    (fun v => by rw [Emb.norm_cHom])

lemma hasSum_logpos (x : K) :
    HasSum (fun v => 𝔼 σ : K →+* completedAt v, max 0 (log ‖σ x‖)) (height x) := by
  have h := Set.finite_range_const (α := Unit) (c := x)
  refine through_mean (Emb.light_logsAff h) (Emb.mean_logsAff h) (fun v => ?_)
  rw [Emb.norm_cHom]
  apply le_antisymm
  · exact v.logsAff_le (le_max_left ..) fun _ => le_exp_of_log_le (le_max_right ..)
  refine max_le (v.logsAff_nonneg h) ?_
  rcases (v.abv.nonneg x).eq_or_lt with e|e
  · rw [← e, log_zero]; exact v.logsAff_nonneg h
  exact (log_le_iff_le_exp e).mpr (v.abv_le_exp_logsAff h ())

lemma hasSum_abs_log (x : K) :
    HasSum (fun v => 𝔼 σ : K →+* completedAt v, |log ‖σ x‖|) (2 * height x) := by
  have e (x : ℝ) : |x| = 2 * max 0 x - x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h, max_eq_right h]; ring
    · rw [abs_of_nonpos h, max_eq_left h]; ring
  simpa only [e, Finset.expect_sub_distrib, ← Finset.mul_expect, sub_zero] using
    ((hasSum_logpos x).mul_left 2).sub (hasSum_log x)

lemma hasSum_infinity : HasSum infinity 1 :=
  hasSum_single none (fun _ h => by rw [infinity, ite_eq_right h])

private lemma hasSum_nat (N : ℕ) :
    HasSum (fun v => log ‖(N : completedAt v)‖) 0 := by
  simpa only [map_natCast, Fintype.expect_const] using hasSum_log (N : ℚ)

lemma hasSum_wild (N : ℕ) :
    HasSum (fun v => wild v N) (1 + log N) := by
  convert! (hasSum_infinity.mul_left (1 + log N)).sub (hasSum_nat N) using 1
  · funext v
    by_cases hv : v = none
    · subst v
      change 1 = _ - log ‖(N : ℂ)‖
      simp
    · simp [infinity, wild, hv]
  · simp

lemma hasSum_abs_log_nat (N : ℕ) :
    HasSum (fun v => |log ‖(N : completedAt v)‖|) (2 * log N) := by
  convert! (hasSum_infinity.mul_left (2 * log N)).sub (hasSum_nat N) using 1
  · funext v
    by_cases hv : v = none
    · subst v
      change |log ‖(N : ℂ)‖| = _ - log ‖(N : ℂ)‖
      rw [Complex.norm_natCast, abs_of_nonneg (log_natCast_nonneg _), infinity_none]
      ring
    · have hw := wild_nonneg v N
      rw [wild, ite_eq_right hv, neg_nonneg] at hw
      simp [abs_of_nonpos hw, infinity, hv]
  · simp

lemma norm_completed_nat {p : Nat.Primes} {N : ℕ} (h : ¬ p.val ∣ N) :
    ‖(N : completedAt (some p))‖ = 1 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  change ‖(N : ℂ_[p.val])‖ = 1
  rw [← map_natCast (algebraMap ℚ_[p.val] ℂ_[p.val]), norm_algebraMap',
    Padic.norm_natCast_eq_one_iff, p.property.coprime_iff_not_dvd]
  exact h

lemma wild_coprime {p : Nat.Primes} {N : ℕ} (h : ¬ p.val ∣ N) :
    wild (some p) N = 0 := by simp [wild, norm_completed_nat h]

structure Rate (K : Type) [Field K] [NumberField K]
    (f : (v : Option Nat.Primes) → (K →+* completedAt v) → ℝ) (A : ℝ) : Prop where
  nonneg : ∀ v σ, 0 ≤ f v σ
  summable : Summable (fun v => 𝔼 σ, f v σ)
  total : ∑' v, 𝔼 σ, f v σ ≤ A

variable {f g : (v : Option Nat.Primes) → (K →+* completedAt v) → ℝ} {A B : ℝ}

lemma Rate.mono (h : Rate K f A) (le : A ≤ B) : Rate K f B :=
  {h with total := h.total.trans le}

lemma Rate.of_hasSum (hf : ∀ v σ, 0 ≤ f v σ)
    (hs : HasSum (fun v => 𝔼 σ, f v σ) A) : Rate K f A :=
  ⟨hf, hs.summable, hs.tsum_eq.le⟩

lemma Rate.add (h : Rate K f A) (h' : Rate K g B) :
    Rate K (fun v σ => f v σ + g v σ) (A+B) := by
  refine Rate.mono (.of_hasSum (fun v σ => add_nonneg (h.nonneg ..) (h'.nonneg ..)) ?_)
    (add_le_add h.total h'.total)
  simp_rw [Finset.expect_add_distrib]
  exact h.summable.hasSum.add h'.summable.hasSum

lemma Rate.scale {c : ℝ} (h : Rate K f A) (hc : 0 ≤ c) :
    Rate K (fun v σ => c * f v σ) (c*A) := by
  refine Rate.mono (.of_hasSum (fun v σ => mul_nonneg hc (h.nonneg ..)) ?_)
    (mul_le_mul_of_nonneg_left h.total hc)
  simp_rw [← Finset.mul_expect]
  exact h.summable.hasSum.mul_left _

lemma rate_abs_log (x : K) :
    Rate K (fun _ σ => |log ‖σ x‖|) (2 * height x) :=
  .of_hasSum (fun _ _ => abs_nonneg _) (hasSum_abs_log x)

variable (K)

lemma rate_base {f : Option Nat.Primes → ℝ}
    (hf : ∀ v, 0 ≤ f v) (hs : HasSum f A) :
    Rate K (fun v _ => f v) A :=
  .of_hasSum (fun v _ => hf v) (by simpa only [Fintype.expect_const])

lemma rate_zero : Rate K (fun _ _ => 0) 0 :=
  rate_base _ (fun _ => le_rfl) hasSum_zero

lemma rate_infinity : Rate K (fun v _ => infinity v) 1 :=
  rate_base _ infinity_nonneg hasSum_infinity

lemma rate_wild (N : ℕ) : Rate K (fun v _ => wild v N) (1+log N) :=
  rate_base _ (fun v => wild_nonneg v N) (hasSum_wild N)

lemma rate_abs_log_nat (N : ℕ) :
    Rate K (fun v _ => |log ‖(N : completedAt v)‖|) (2 * log N) :=
  rate_base _ (fun _ => abs_nonneg _) (hasSum_abs_log_nat N)

variable {K}

lemma rate_sum {ι : Type*} {s : Finset ι}
    {f : ι → (v : Option Nat.Primes) → (K →+* completedAt v) → ℝ}
    {a : ι → ℝ} (h : ∀ i ∈ s, Rate K (f i) (a i)) :
    Rate K (fun v σ => ∑ i ∈ s, f i v σ) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using rate_zero K
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

lemma Rate.weaken (h : Rate K f A) (hg : ∀ v σ, 0 ≤ g v σ)
    (hfg : ∀ v σ, g v σ ≤ f v σ) :
    Rate K g A := by
  have hle v : 𝔼 σ, g v σ ≤ 𝔼 σ, f v σ :=
    Finset.expect_le_expect (fun σ _ => hfg v σ)
  have hs := h.summable.of_nonneg_of_le
    (fun v => Finset.expect_nonneg (fun σ _ => hg v σ)) hle
  exact ⟨hg, hs, (hs.tsum_le_tsum hle h.summable).trans h.total⟩

end OAI.NumberTheory.Transcendence.LocalEstimates.Facet
