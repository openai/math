module

public import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.Newton

/-! # Recover a matrix-twisted trace from a short block -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds

open Extensions

open Finset

variable {k G : Type} [Field k] [Group G]

private lemma roll {D : ℕ} (f : ℤ → k) (p : ℕ → k) (hl : p 0 ≠ 0) (hr : p D ≠ 0)
    (h : ∀ n : ℤ, ∑ i ∈ range (D+1), p i * f (n+i) = 0)
    (h0 : ∀ n : ℤ, 1 ≤ n → n ≤ D → f n = 0) (n : ℤ) : f n = 0 := by
  have L (m : ℤ) (hm : ∀ z, m < z → z ≤ m + D → f z = 0) : f m = 0 := by
    have eq := h m
    rw [sum_eq_single_of_mem 0 (by simp)] at eq
    · simpa [hl] using eq
    · intro i hi hi0
      rw [mem_range] at hi
      rw [hm _ (by omega) (by omega), mul_zero]
  have block (m : ℤ) : ∀ z, m ≤ z → z < m + D → f z = 0 := by
    induction m using Int.inductionOn' (b := 1) with
    | zero => exact fun z h₁ h₂ => h0 _ h₁ (by omega)
    | succ m _ ih =>
      intro z h₁ h₂
      obtain hz|rfl : z < m + D ∨ z = m + D := by omega
      · exact ih _ (by omega) hz
      · have eq := h m
        rw [sum_eq_single_of_mem D (by simp)] at eq
        · exact (mul_eq_zero.mp eq).resolve_left hr
        · intro i hi hiD
          rw [mem_range] at hi
          rw [ih _ (by omega) (by omega), mul_zero]

    | pred m _ ih =>
      intro z h₁ h₂
      rcases h₁.eq_or_lt with rfl|lt
      · apply L; intro z h₁ h₂; exact ih _ (by omega) (by omega)
      · exact ih _ (by omega) (by omega)
  exact L n fun z h₁ h₂ => block (n+1) z (by omega) (by omega)

private lemma trace_rec (V : FRep k G) (g a : G) (n : ℤ) :
    ∑ i ∈ range (V.dim+1), (V.charpoly g).coeff i * V.char (a * g ^ (n+i)) = 0 := by
  have H : Polynomial.aeval (V.ρ g) (V.charpoly g) = 0 :=
    LinearMap.aeval_self_charpoly (V.ρ g)
  rw [Polynomial.aeval_eq_sum_range, V.natDegree_charpoly] at H
  have := congrArg (fun x => LinearMap.trace k V (V.ρ (a*g^n) * x)) H
  simpa only [Finset.mul_sum, map_sum, mul_zero, map_zero, mul_smul_comm, map_smul,
    smul_eq_mul, FRep.char, zpow_add, zpow_natCast, ← mul_assoc, map_mul, map_pow] using this

variable [IsAlgClosed k] [CharZero k]

lemma recover (V W : FRep k G) (hd : V.dim = W.dim) (g a : G)
    (tr : ∀ m : ℤ, 1 ≤ m → m ≤ V.dim → V.char (g^m) = W.char (g^m))
    (tw : ∀ m : ℤ, 1 ≤ m → m ≤ V.dim → V.char (a*g^m) = W.char (a*g^m))
    (m : ℤ) : V.char (a*g^m) = W.char (a*g^m) := by
  have pol : V.charpoly g = W.charpoly g := by
    rw [V.charpoly_eq_iff]
    apply Multiset.eq_of_powerSum_eq
    · simpa
    · rw [V.card_roots]
      intro n h₁ h₂
      rw [V.powerSum_roots, W.powerSum_roots, ← zpow_natCast]
      apply tr <;> omega
  rw [← sub_eq_zero]
  refine roll (D := V.dim) (fun n => V.char (a*g^n) - W.char (a*g^n))
    (V.charpoly g).coeff (V.coeff_charpoly_zero_ne_zero _) ?_ ?_ ?_ m
  · rw [← V.natDegree_charpoly g, (V.charpoly_monic g).coeff_natDegree]
    exact one_ne_zero
  · intro n
    simp_rw [mul_sub]
    rw [sum_sub_distrib, trace_rec, hd, pol, trace_rec, sub_self]
  · exact fun n h₁ h₂ => sub_eq_zero.mpr (tw n h₁ h₂)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds
