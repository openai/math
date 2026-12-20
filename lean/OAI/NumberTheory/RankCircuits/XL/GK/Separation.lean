module

public import OAI.NumberTheory.RankCircuits.XL.GK.Canvas
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

section

open Polynomial IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]


private lemma trace_root [FiniteDimensional K E] {p : ℕ} (hp : p.Prime)
    {x : E} {a : K} (hx : x^p = algebraMap K E a)
    (ha : ∀ b : K, b^p ≠ a) :
    Algebra.trace K E x = 0 := by
  have m : X^p - C a = minpoly K x :=
    minpoly.eq_of_irreducible_of_monic
      ((X_pow_sub_C_irreducible_iff_of_prime hp).mpr ha)
      (by rw [map_sub,map_pow,aeval_X,aeval_C,hx,sub_self])
      (monic_X_pow_sub_C _ hp.ne_zero)
  have hb := hp.one_lt
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, ← m, nextCoeff_of_natDegree_pos,
    natDegree_X_pow_sub_C, coeff_sub, coeff_X_pow, coeff_C,
    ite_eq_right (by omega), ite_eq_right (by omega), sub_self, neg_zero, mul_zero]
  rw [natDegree_X_pow_sub_C]
  exact hp.pos

private lemma separate {p : ℕ} (hp : p.Prime) [CharZero K]
    {ι : Type*} [Fintype ι] (x : ι → E) (a : ι → K)
    (hne : ∀ i, x i ≠ 0) (hx : ∀ i, x i^p = algebraMap K E (a i))
    (ha : ∀ i j, i ≠ j → ∀ b : K, b^p ≠ a i / a j)
    (c : ι → K) (e : ∑ i, algebraMap K E (c i) * x i = 0)
    (j : ι) : c j = 0 := by
  let L := adjoin K (Set.range x)
  have : FiniteDimensional K L :=
    finiteDimensional_adjoin (by
      rintro _ ⟨i,rfl⟩
      exact IsIntegral.of_pow hp.pos (by rw [hx]; exact isIntegral_algebraMap))


  let X' (i : ι) : L := ⟨x i, subset_adjoin K _ (Set.mem_range_self _)⟩
  have hX (i) : (X' i)^p = algebraMap K L (a i) := Subtype.ext (hx i)
  have hXj : X' j ≠ 0 := fun h => hne j (congrArg L.val h)
  have h : Algebra.trace K L (∑ i, c i • (X' i / X' j)) = 0 := by
    refine Eq.trans ?_ (map_zero (Algebra.trace K L))
    congr 1
    apply L.val.injective
    simp only [Algebra.smul_def,map_sum,map_mul,map_div₀,map_zero,
      ← mul_div_assoc,← Finset.sum_div]
    exact (congrArg (· / x j) e).trans (zero_div _)
  rw [map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at h
  · rw [div_self hXj,Algebra.smul_def, mul_one,Algebra.trace_algebraMap,
      nsmul_eq_mul,mul_eq_zero] at h
    exact h.resolve_left (by exact_mod_cast Module.finrank_pos.ne')
  · intro i _ hn
    rw [map_smul, trace_root hp (ha:=ha i j hn), smul_zero]
    rw [div_pow,hX,hX,map_div₀]
end


open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

variable {N : ℕ} [NeZero N] {p : Primes}

private lemma powers {D : ℂ⟦X⟧} (hd : D ≠ 0) (hz : constantCoeff D = 0)
    {k : ℕ} (c : Fin k → ℤ) (e : ∑ i, (c i : ℂ⟦X⟧) * D^i.val = 0) :
    ∀ i, c i = 0 := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    rw [Fin.sum_univ_succ] at e
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,
      ← mul_assoc,← Finset.sum_mul] at e
    have e' := congrArg constantCoeff e
    rw [map_add,map_mul,hz,mul_zero,add_zero,map_intCast,map_zero] at e'
    have c₀ : c 0 = 0 := by exact_mod_cast e'
    rw [c₀,Int.cast_zero,zero_add,mul_eq_zero] at e
    exact Fin.cases c₀ (ih _ (e.resolve_right hd))

/-- Columns indexed by (class, j<k) are independent. -/
lemma separate_columns {ι : Type*} [Fintype ι] (w : ι → V p)
    (hw : Function.Injective w) (G : ι → ℂ⟦X⟧) (hg : ∀ i, Mark N (w i) (G i))
    {D : ℂ⟦X⟧} (hd : D ≠ 0) (hz : constantCoeff D = 0)
    (hx : ∃ x, qxp x = puff N D) (k : ℕ) (c : ι × Fin k → ℤ)
    (e : ∑ i, c i * (D^i.2.val * G i.1) = 0) : ∀ i, c i = 0 := by
  obtain ⟨x,hx⟩ := hx
  let : Algebra X Series := qxp.toRingHom.toAlgebra
  choose a ha ea using (fun i => hg i)
  let v (i) : X := ∑ j : Fin k, c (i,j) * x^j.val
  have hv : ∀ i, v i = 0 := by
    apply separate p.prop (fun i => puff N (G i)) a
    · exact fun i => (map_ne_zero_iff _ puff_inj).mpr ((hg i).ne)
    · exact fun i => (ea i).symm
    · exact fun i j h b e => h (hw (((ha i).eq_iff (ha j) p.prop.ne_zero).mpr ⟨b,e⟩))
    · change ∑ i, qxp (v i) * _ = 0
      rw [Fintype.sum_prod_type] at e
      simpa only [v,map_sum, map_mul,map_pow,map_intCast,hx,Finset.sum_mul,
        mul_assoc,map_zero] using congrArg (puff N) e
  rintro ⟨i,j⟩
  refine powers hd hz (fun j => c (i,j)) ?_ j
  apply puff_inj (N:=N)
  simpa only [v,map_sum,map_mul,map_pow,map_intCast,map_zero,hx] using congrArg qxp (hv i)

end OAI.NumberTheory.RankCircuits.XL.GK
