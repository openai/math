module

public import Mathlib.Algebra.Module.BigOperators

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Contact volumes: algebraic setup

Notation and basic algebraic lemmas for the expansion vol:sum, in an arbitrary
real algebra.
-/

@[expose] public section

noncomputable section

open Finset

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R S : Type*} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]

def dp (n : ℕ) (x : R) : R := (n.factorial : ℝ)⁻¹ • x ^ n

/-- Right side of vol:sum, grouped by total excess order q, in terms of the
mixed Segre intersection numbers `m r a` (including division by r!). In any
real vector space. -/
def expansion {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (n : ι → ℕ) (d : ℕ) (w : ι → ℝ) (m : ℕ → (ι → ℕ) → V) (j : ℝ) : V :=
  ∑ q ∈ range (d+1), ∑ a ∈ (univ : Finset ι).piAntidiag q,
    (dp ((∑ i, n i) + q) j * ∏ i, (w i)⁻¹ ^ (n i + a i)) • m (d-q) a

@[simp] lemma dp_zero (x : R) : dp 0 x = 1 := by simp [dp]

lemma dp_real (n : ℕ) (x : ℝ) : dp n x = x ^ n / (n.factorial : ℝ) := by
  rw [dp, smul_eq_mul, div_eq_inv_mul]

lemma dp_smul (n : ℕ) (y : ℝ) (x : R) :
    dp n (y • x) = dp n y • x ^ n := by rw [dp, smul_pow, smul_smul, dp, smul_eq_mul]

lemma map_dp (f : R →ₐ[ℝ] S) (n : ℕ) (x : R) :
    f (dp n x) = dp n (f x) := by simp only [dp, map_smul, map_pow]

private lemma aux (n m : ℕ) (d : ℝ) (hd : d ≠ 0) (h : d * m = n.factorial) (x : R) :
    (n.factorial : ℝ)⁻¹ • ((m:R) * x) = d⁻¹ • x := by
  rw [← show (m:ℝ) • x = (m:R) * x by rw [Algebra.smul_def, map_natCast], smul_smul]
  congr 1
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [mul_comm]
  exact h

lemma dp_add (n : ℕ) (x y : R) :
    dp n (x+y) = ∑ q ∈ range (n+1), dp q x * dp (n-q) y := by
  rw [dp, add_pow, smul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [dp, dp, smul_mul_smul_comm, ← mul_inv, mul_comm _ (n.choose q : R)]
  refine aux _ _ _ (by positivity) ?_ _
  rw [mul_comm, ← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hq))

omit [DecidableEq ι] in
lemma prod_smul (c : ι → ℝ) (x : ι → R) :
    ∏ i, (c i • x i) = (∏ i, c i) • ∏ i, x i := by
  simp only [Algebra.smul_def, prod_mul_distrib, map_prod]

lemma dp_sum (n : ℕ) (x : ι → R) :
    dp n (∑ i, x i) = ∑ a ∈ (univ : Finset ι).piAntidiag n, ∏ i, dp (a i) (x i) := by
  rw [dp, sum_pow_eq_sum_piAntidiag, smul_sum]
  refine sum_congr rfl fun a ha => ?_
  simp only [dp, prod_smul, prod_inv_distrib]
  refine aux _ _ _ (prod_ne_zero_iff.mpr fun _ _ => by positivity) ?_ _
  have h := Nat.multinomial_spec univ a
  rw [(mem_piAntidiag.mp ha).1] at h
  exact_mod_cast h

lemma map_expansion {V W : Type*} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (n : ι → ℕ) (d : ℕ) (w : ι → ℝ)
    (m : ℕ → (ι → ℕ) → V) (j : ℝ) :
    f (expansion n d w m j) = expansion n d w (fun r a => f (m r a)) j := by
  simp only [expansion, map_sum, map_smul]

end OAI.NumberTheory.Langlands.LatticeModifications.Vol
