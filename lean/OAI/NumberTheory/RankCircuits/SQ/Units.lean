/- Changed for OAI.NumberTheory.EllipticRank (dense dial removed). -/
module

public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import OAI.NumberTheory.RankCircuits.Square.Kit
public import OAI.NumberTheory.RankCircuits.Square.RowHt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Square Module Real NumberField
open scoped Classical

set_option synthInstance.maxSize 4096

theorem two_units {R : Type*} [CommRing R] [Finite R] (h : IsUnit (2 : R)) (a : R) :
    ∃ u v : Rˣ, (u : R) + (v : R) = a := by
  obtain ⟨n,m,lt,e⟩ : ∃ n m : ℕ, n < m ∧ (a-1)^n = (a-1)^m := by
    obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (a-1)^i)
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ⟨_,_,lt,e⟩
    · exact ⟨_,_,lt,e.symm⟩
  let u := 2 * (a-1) ^ (m-n) - 1
  have both : IsUnit (u * (a-u)) := by
    by_contra hu
    obtain ⟨I,hI,hx⟩ := exists_max_ideal_of_mem_nonunits hu
    let q := Ideal.Quotient.mk I
    have eq : q (u*(a-u)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have en := congrArg q e
    simp only [u, map_mul, map_sub, map_one, map_pow, map_ofNat] at eq en
    by_cases hz : q a = 1
    · have : (2 : R ⧸ I) ≠ 0 := by simpa only [map_ofNat] using (h.map q).ne_zero
      rw [hz, sub_self, zero_pow (by omega)] at eq
      apply this
      linear_combination -eq
    · have he : (q a-1) ^ (m-n) = 1 := by
        apply mul_right_cancel₀ (pow_ne_zero n (sub_ne_zero.mpr hz))
        rw [← pow_add, Nat.sub_add_cancel lt.le, one_mul, en]
      apply hz; rw [he] at eq; linear_combination eq
  obtain ⟨hu,hv⟩ := (Commute.all _ _).isUnit_mul_iff.mp both
  exact ⟨hu.unit,hv.unit,by simp⟩

variable (K : Type) [Field K] [NumberField K]

abbrev Trunc (N : ℕ) := 𝓞 K ⧸ Ideal.span {(N : 𝓞 K)}

abbrev trunc (N : ℕ) : 𝓞 K →+* Trunc K N := Ideal.Quotient.mk _

theorem finite_trunc {N : ℕ} (h : 0 < N) : Finite (Trunc K N) := by
  apply Ideal.finiteQuotientOfFreeOfNeBot
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact_mod_cast h.ne'

omit [NumberField K] in
theorem trunc_zero (N : ℕ) : trunc K N N = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem trunc_lift (k : Kit K) {N : ℕ} (hN : 0 < N) (a : Trunc K N) :
    ∃ b : 𝓞 K, trunc K N b = a ∧
      house (b : K) ≤ log (finrank ℚ K) + k.cost + log N := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  let f := k.b.equivFun
  let y := f.symm fun j => f x j / (N : ℤ)
  refine ⟨x - N • y, ?_, ?_⟩
  · rw [nsmul_eq_mul, map_sub, map_mul, trunc_zero, zero_mul, sub_zero]
  · have hd : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    refine house_le.mpr ⟨add_nonneg (add_nonneg (log_nonneg hd) k.nonneg) (log_nonneg hn),
      fun σ => ?_⟩
    rw [exp_add, exp_add, exp_log (by linarith), exp_log (by linarith), mul_assoc]
    apply k.arch_size
    intro j
    have e : f (x - N • y) j = f x j % N := by
      rw [map_sub, map_nsmul, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul,
          LinearEquiv.apply_symm_apply]
      exact (sub_eq_iff_eq_add.mpr (Int.emod_add_mul_ediv ..).symm)
    have n : (0 : ℤ) < N := by exact_mod_cast hN
    rw [← k.b.equivFun_apply, e]
    exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ n.ne')).le.trans (Int.emod_lt_of_pos _ n).le


/-- Congruence on field elements. -/
def Agrees (N : ℕ) (a b : K) : Prop :=
  ∃ t : K, IsIntegral ℤ t ∧ a-b = (N : K)*t

omit [NumberField K] in
theorem agrees_quo {N : ℕ} {x y : 𝓞 K} (h : trunc K N x = trunc K N y) :
    Agrees K N x y := by
  have h0 : trunc K N (x-y) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨t,e⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  refine ⟨t,t.2,?_⟩
  simpa using congrArg (fun z : 𝓞 K => (z : K)) e

end OAI.NumberTheory.RankCircuits.SQ
