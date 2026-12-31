module

public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Harmonic sum on units

For spacing of small-order ratios we want
h/φ(h) times the coprime harmonic sum ≪ log(2h).
Dominate h/φ(h) via products ∏ (1+1/p), and the enlarged
sum by an ordinary harmonic sum up to h².
-/

@[expose] public section

noncomputable section

open Function
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


namespace Harmonic
open Finset Real

def extra (n : ℕ) := ∏ p ∈ n.primeFactors, (1 + (p:ℝ)⁻¹)

private theorem telescope (n : ℕ) (hn : 1 ≤ n) :
    ∏ i ∈ Icc 2 n, (1 - ((i:ℝ)⁻¹)^2) = (n+1)/(2*(n:ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    rw [prod_Icc_succ_top (by omega),ih]
    push_cast
    have : 0 < (n:ℝ) := by exact_mod_cast h
    field_simp
    ring

variable {n : ℕ}

theorem pay (h : 0 < n) :
    (n : ℝ) / n.totient ≤ 2 * extra n := by
  have formula := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at formula
  have half : 1/2 ≤ ∏ i ∈ n.primeFactors, (1 - ((i:ℝ)⁻¹)^2) := by
    refine le_trans (b := ∏ i ∈ Icc 2 n, (1 - ((i:ℝ)⁻¹)^2)) ?_ ?_
    · rw [telescope _ h]
      field_simp
      linarith
    apply prod_le_prod_of_subset_of_le_one₀
    · intro i hi
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hi
      exact mem_Icc.mpr ⟨hp.two_le,Nat.le_of_dvd h hd⟩

    · intro i hi
      have hi' := (mem_Icc.mp hi).1
      have le : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
      exact sub_nonneg.mpr (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ le))
    · intro i _ _
      exact sub_le_self _ (sq_nonneg _)
  rw [div_le_iff₀ (by positivity),formula, mul_left_comm (2 * extra n),mul_assoc 2,
    extra,← prod_mul_distrib]
  simp_rw [← sq_sub_sq,one_pow]
  exact le_mul_of_one_le_right (by positivity) (by linarith)


private def factor (s : Finset ℕ) := ∏ p ∈ s, p

private theorem factor_dvd {s} (hs : s ⊆ n.primeFactors) : factor s ∣ n :=
  (prod_dvd_prod_of_subset _ _ (fun i => i) hs).trans (Nat.prod_primeFactors_dvd n)

private theorem sub {a b : ℕ} {s t} (hb : Nat.Coprime b n)
    (hs : s ⊆ n.primeFactors) (ht : t ⊆ n.primeFactors)
    (eq : a * factor s = b * factor t) : s ⊆ t := by
  intro p hp
  obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp (hs hp)
  have nb : ¬ p ∣ b := by
    intro pb
    have := Nat.dvd_gcd pb pn
    rw [hb] at this
    exact pp.ne_one (Nat.eq_one_of_dvd_one this)
  have dvd : p ∣ b * factor t := eq ▸ dvd_mul_of_dvd_right
    (dvd_prod_of_mem (fun i => i) hp) _
  have ft := (pp.dvd_mul.mp dvd).resolve_left nb
  obtain ⟨q,hq,pq⟩ := (pp.prime.dvd_finsetProd_iff (fun i => i)).mp ft
  rwa [(Nat.prime_dvd_prime_iff_eq pp (Nat.mem_primeFactors.mp (ht hq)).1).mp pq]

theorem bound (h : 0 < n) {J : Type} [Fintype J] (a : J → ℕ)
    (inj : Injective a) (pos : ∀ j, 0 < a j) (top : ∀ j, a j ≤ n)
    (cop : ∀ j, Nat.Coprime (a j) n) :
    (n : ℝ) / n.totient * ∑ j, (a j : ℝ)⁻¹ ≤ 2 * (1 + 2 * log n) := by
  let S := n.primeFactors.powerset ×ˢ (univ : Finset J)
  let f (p : Finset ℕ × J) := a p.2 * factor p.1
  have hf : Set.InjOn f ↑S := by
    rintro ⟨s,i⟩ hi ⟨t,j⟩ hj eq
    have hs := mem_powerset.mp (mem_product.mp hi).1
    have ht := mem_powerset.mp (mem_product.mp hj).1
    change a i * factor s = a j * factor t at eq
    obtain rfl := Subset.antisymm (sub (cop j) hs ht eq) (sub (cop i) ht hs eq.symm)
    have fp := Nat.pos_of_dvd_of_pos (factor_dvd hs) h
    rw [inj (Nat.eq_of_mul_eq_mul_right fp eq)]
  have small : S.image f ⊆ Icc 1 (n^2) := by
    intro k hk
    obtain ⟨⟨s,j⟩,hs,rfl⟩ := mem_image.mp hk
    have dvd := factor_dvd (mem_powerset.mp (mem_product.mp hs).1)
    rw [sq]
    exact mem_Icc.mpr ⟨Nat.mul_pos (pos j) (Nat.pos_of_dvd_of_pos dvd h),
      Nat.mul_le_mul (top j) (Nat.le_of_dvd h dvd)⟩

  have reduce : extra n * ∑ j, (a j : ℝ)⁻¹ =
      ∑ k ∈ S.image f, (k : ℝ)⁻¹ := by
    rw [extra,prod_one_add,sum_mul_sum,sum_image hf]
    unfold S
    rw [sum_product]
    simp [f,factor,prod_inv_distrib]
  refine (mul_le_mul_of_nonneg_right (pay h) (by positivity)).trans ?_
  rw [mul_assoc,reduce]
  gcongr
  have hib := harmonic_le_one_add_log (n^2)
  rw [harmonic_eq_sum_Icc] at hib
  push_cast at hib
  rw [Real.log_pow] at hib
  norm_num at hib
  exact (sum_le_sum_of_subset_of_nonneg small (by intros; positivity)).trans hib

theorem totient (h : 0 < n) :
    (n : ℝ) / n.totient ≤ 2 * (1 + 2 * log n) := by
  simpa using bound h (fun _ : Unit => 1) (fun _ _ _ => rfl)
    (fun _ => Nat.one_pos) (fun _ => h) (fun _ => Nat.coprime_one_left _)

end Harmonic

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
