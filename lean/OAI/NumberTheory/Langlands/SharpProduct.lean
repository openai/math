module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Clipping a product at p-adic depth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {U : Type*} [NormedField U] [IsUltrametricDist U]

namespace SharpProduct

open IsUltrametricDist

private theorem separation {p N : ℕ} {t : U} (ht : ‖t‖ = 1) (h : t ^ p ^ N = 1)
    (ne : t ≠ 1) : ‖(p : U)‖ ≤ ‖1 - t‖ := by
  induction N generalizing t with
  | zero => exact (ne (by simpa using h)).elim
  | succ N ih =>
    have le (i : ℕ) : ‖1 - t^i‖ ≤ ‖1 - t‖ := by
      induction i with
      | zero => simp
      | succ i u =>
        rw [pow_succ, show 1-t^i*t = (1-t^i)*t+(1-t) by ring]
        apply (norm_add_le_max ..).trans
        rwa [norm_mul,ht,mul_one,max_le_iff, and_iff_left le_rfl]
    rw [pow_succ',pow_mul] at h
    by_cases e : t ^ p = 1
    · simpa [Finset.sum_sub_distrib,geom_sum_eq ne,e] using
        (norm_sum_le_of_forall_le_of_nonneg (s := Finset.range p)
          (norm_nonneg _) (fun i _ ↦ le i))
    exact (ih (by rw [norm_pow,ht,one_pow]) h e).trans (le p)

private theorem bound {p N n : ℕ} (hn : 0 < n) (en : p^N = n)
    {ζ x y : U} (h : IsPrimitiveRoot ζ n) (hy : ‖y‖ ≤ 1) (i : Fin n)
    (hi : ‖x - ζ^i.val*y‖ ≤ ‖(p : U)‖) :
    (∏ j : Fin n, max ‖(p : U)‖ ‖x - ζ^j.val*y‖) ≤ ‖(p : U)‖ ^ (N+1) := by
  cases n with
  | zero => omega
  | succ n =>
    have hz : ‖ζ‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
      rw [← norm_pow,h.pow_eq_one,norm_one,one_pow]
    let a (j : Fin (n+1)) := max ‖(p : U)‖ ‖x - ζ^j.val*y‖
    have he : Function.Periodic (fun j : ℕ ↦ ζ^j) (n+1) := by
      intro j
      beta_reduce
      rw [pow_add,h.pow_eq_one,mul_one]
    rw [← Equiv.prod_comp (Equiv.addLeft i) a, Fin.prod_univ_succ]
    rw [pow_succ']
    apply mul_le_mul
    · simpa [a] using hi
    · calc
        _ ≤ ∏ j : Fin n, ‖1 - ζ^(j.val+1)‖ := ?_
        _ = ‖(p : U)‖ ^ N := by
          rw [← norm_prod, Fin.prod_univ_eq_prod_range (fun j ↦ 1 - ζ^(j+1)),
            h.prod_one_sub_pow_eq_order, ← Nat.cast_add_one, ← en, Nat.cast_pow,norm_pow]
      apply Finset.prod_le_prod₀
      · intro j _; exact le_max_of_le_left (norm_nonneg _)
      intro j _
      have hp : ‖(p : U)‖ ≤ ‖1 - ζ^(j.val+1)‖ :=
        separation (N := N) (by rw [norm_pow,hz,one_pow])
          (by rw [en,pow_right_comm,h.pow_eq_one,one_pow])
          (h.pow_ne_one_of_pos_of_lt (by omega) (by omega))
      apply max_le hp
      change ‖x - ζ^(i+j.succ).val*y‖ ≤ _
      rw [Fin.val_add,he.map_mod_nat,Fin.val_succ,pow_add,
        show x - ζ^i.val * ζ^(j.val+1)*y =
          (x-ζ^i.val*y) + (1-ζ^(j.val+1))*ζ^i.val*y by ring]
      apply (norm_add_le_max ..).trans
      rw [norm_mul,norm_mul,norm_pow,hz,one_pow,mul_one]
      exact max_le (hi.trans hp) (mul_le_of_le_one_right (norm_nonneg _) hy)
    · apply Finset.prod_nonneg
      intro j _; exact le_max_of_le_left (norm_nonneg _)
    · exact norm_nonneg _

open Polynomial

theorem max_pow_sub {p : ℕ} (hp : 0 < p) (N : ℕ)
    {ζ x y : U} (h : IsPrimitiveRoot ζ (p^N)) (hy : ‖y‖ ≤ 1)
    (a : Fin (p^N) → ℝ) (ha : ∀ i, 0 ≤ a i)
    (he : ∀ i, max ‖(p : U)‖ (a i) = max ‖(p : U)‖ ‖x - ζ^i.val * y‖) :
    max (‖(p : U)‖^(N+1)) ‖x^(p^N) - y^(p^N)‖ =
      max (‖(p : U)‖^(N+1)) (∏ i, a i) := by
  have hf := congrArg (eval x) (X_pow_sub_C_eq_prod h (pow_pos hp N)
    (show y^(p^N) = _ from rfl))
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at hf
  rw [hf, ← Fin.prod_univ_eq_prod_range, norm_prod]
  by_cases hh : ∃ i : Fin (p^N), ‖x - ζ^i.val*y‖ ≤ ‖(p : U)‖
  · obtain ⟨i,hi⟩ := hh
    have b := bound (pow_pos hp N) rfl h hy i hi
    rw [max_eq_left, max_eq_left]
    · exact (Finset.prod_le_prod₀ (fun i _ ↦ ha i)
        (fun i _ ↦ (le_max_right _ _).trans (he i).le)).trans b
    · exact (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
        (fun i _ ↦ le_max_right _ _)).trans b
  · push Not at hh
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    specialize he i
    specialize hh i
    rw [max_eq_right hh.le] at he
    rcases max_choice ‖(p : U)‖ (a i) with h | h
    · exact (hh.ne (h.symm.trans he)).elim
    · exact he.symm.trans h

end SharpProduct
end OAI.NumberTheory.Langlands
