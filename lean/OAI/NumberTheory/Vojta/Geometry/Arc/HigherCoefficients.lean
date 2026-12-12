module

public import OAI.NumberTheory.Vojta.Geometry.Arc.PolynomialTrajectories
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The high coefficient barrier

A truncated trajectory with no high coefficients gives an honest
polynomial trajectory, by low-degree defining equations. Thus it is
constant or hits the boundary, by `primitive_constant`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

section Clear
open MvPolynomial
open scoped Polynomial RatFunc

-- Clearing denominators, in a form also compatible with truncated evaluation.
private def Clear (f : MvPolynomial ι k) (m : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (P : ι → K[X]) (o : ι) (d : ℕ),
  (∀ i, (P i).natDegree ≤ d) →
  ∃ g : K[X], g.natDegree ≤ m * d ∧
    ∀ (A : Type) [CommRing A] [Algebra k A] (q : K[X] →ₐ[k] A) (s : A) (y : ι → A),
    q (P o) = s → (∀ i, q (P i) = s * y i) → q g = s ^ m * aeval y f

private lemma clear (f : MvPolynomial ι k) : ∃ m, Clear f m := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun K _ _ P o d h => ⟨algebraMap k K[X] a, ?_, ?_⟩⟩
    · change (Polynomial.C _).natDegree ≤ _
      simp
    · intros; rw [AlgHom.commutes, pow_zero, one_mul, aeval_C]
  | add a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    refine ⟨m+n, fun K _ _ P o d h => ?_⟩
    obtain ⟨u, du, hu⟩ := hm K P o d h
    obtain ⟨v, dv, hv⟩ := hn K P o d h
    have dp (i) : (P o ^ i).natDegree ≤ i * d :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (h o))
    refine ⟨u * P o ^ n + P o ^ m * v, ?_, fun A _ _ q s y ho hy => ?_⟩
    · rw [add_mul]
      exact Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_mul_le_of_le du (dp n))
        (Polynomial.natDegree_mul_le_of_le (dp m) dv)
    · rw [map_add, map_mul, map_pow, map_mul, map_pow, ho, map_add, pow_add,
        hu A q s y ho hy, hv A q s y ho hy]
      ring
  | mul_X a i ha =>
    obtain ⟨m, hm⟩ := ha
    refine ⟨m+1, fun K _ _ P o d h => ?_⟩
    obtain ⟨u, du, hu⟩ := hm K P o d h
    refine ⟨u * P i, ?_, fun A _ _ q s y ho hy => ?_⟩
    · rw [add_mul, one_mul]
      exact Polynomial.natDegree_mul_le_of_le du (h i)
    · rw [map_mul, hy, hu A q s y ho hy, pow_succ, map_mul, aeval_X]
      ring

private lemma lift_field {E : Type} [Field E] [Algebra k E] (y : ι → E)
    (h : RingHom.ker (aeval (R := k) S.x) = RingHom.ker (aeval y)) :
    ∃ φ : F →ₐ[k] E, ∀ i, φ (S.x i) = y i := by
  let e := aeval (R := k) S.x
  -- Same argument as Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
  -- (IsFractionRing instance on the field adjoin).
  have : IsFractionRing e.range F := .of_field _ _ fun z => by
    have hz : z ∈ IntermediateField.adjoin k (Set.range S.x) := by rw [S.gen]; trivial
    rw [IntermediateField.mem_adjoin_iff_div, ← aeval_range] at hz
    obtain ⟨r, hr, s, hs, he⟩ := hz
    exact ⟨⟨r, hr⟩, ⟨s, hs⟩, he⟩
  let ψ := e.rangeRestrict.liftOfSurjective e.rangeRestrict_surjective (aeval y)
    (fun f hf => h.le (show e f = 0 from congrArg Subtype.val hf))
  have hψ f : ψ (e.rangeRestrict f) = aeval y f := AlgHom.liftOfSurjective_apply ..
  have hi : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro p
    obtain ⟨f, rfl⟩ := e.rangeRestrict_surjective p
    rw [hψ]
    exact fun hf => Subtype.ext (show e f = 0 from h.ge hf)
  refine ⟨IsFractionRing.liftAlgHom hi, fun i => ?_⟩
  rw [← aeval_X (R := k) S.x]
  change IsFractionRing.liftAlgHom hi (algebraMap e.range F (e.rangeRestrict (X i))) = _
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact (hψ _).trans (aeval_X ..)

-- Finite defining equations suffice; q will be the map to a truncated ring.
private lemma low_lift [Finite ι] :
    ∃ D : ℕ, 0 < D ∧
    ∀ (K : Type) [Field K] [Algebra k K]
      (A : Type) [CommRing A] [Algebra k A]
      (q : K[X] →ₐ[k] A) (P : ι → K[X]) (d : ℕ)
      (H : F →ₐ[k] A) (s : A),
      (∀ i, (P i).natDegree ≤ d) →
      (∀ g : K[X], g.natDegree ≤ D * d → q g = 0 → g = 0) →
      (∀ m : ℕ, s ^ m ≠ 0) →
      (∀ i, q (P i) = s * H (S.x i)) →
      ∃ φ : F →ₐ[k] K⟮X⟯, ∀ i,
        φ (S.x i) = algebraMap K[X] K⟮X⟯ (P i) / algebraMap K[X] K⟮X⟯ (P S.one) := by
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (RingHom.ker (aeval (R := k) S.x))
  choose m hm using fun f : MvPolynomial ι k => clear f
  refine ⟨t.sup m + 1, Nat.succ_pos _, ?_⟩
  intro K _ _ A _ _ q P d H s hd hq hs hx
  let j := IsScalarTower.toAlgHom k K[X] K⟮X⟯
  have hj : Function.Injective j := RatFunc.algebraMap_injective K
  let y i := j (P i) / j (P S.one)
  have hone : q (P S.one) = s := by rw [hx, S.x_one, map_one, mul_one]
  have hn : j (P S.one) ≠ 0 := by
    rw [map_ne_zero_iff _ hj]
    exact fun e => hs 1 (by rw [pow_one, ← hone, e, map_zero])
  have aux (f : MvPolynomial ι k) :
      (aeval y f = 0 → aeval S.x f = 0) ∧
      (f ∈ t → aeval S.x f = 0 → aeval y f = 0) := by
    obtain ⟨g, dg, hg⟩ := hm f K P S.one d hd
    have h := hg _ j _ y rfl (fun i => (mul_div_cancel₀ _ hn).symm)
    have e := hg A q s _ hone hx
    rw [← comp_aeval, AlgHom.comp_apply] at e
    have iff : aeval y f = 0 ↔ g = 0 := by
      rw [← map_eq_zero_iff j hj, h, mul_eq_zero, or_iff_right (pow_ne_zero _ hn)]
    rw [iff]
    constructor
    · intro h0
      rw [h0, map_zero] at e
      by_contra he
      exact hs (m f) ((((isUnit_iff_ne_zero.mpr he).map H).mul_left_eq_zero).mp e.symm)
    · intro hf he
      have hle := (Finset.le_sup (f := m) hf).trans (Nat.le_succ _)
      exact hq g (dg.trans (Nat.mul_le_mul_right d hle)) (by rw [e, he, map_zero, mul_zero])
  apply S.lift_field y
  refine le_antisymm ?_ (fun f => (aux f).1)
  rw [← ht, Submodule.span_le]
  intro f hf
  exact (aux f).2 hf (show f ∈ RingHom.ker (aeval S.x) from ht ▸ Submodule.subset_span hf)

end Clear

open PowerSeries
open scoped Polynomial

/-- Barrier with parameter D. If the coordinate series have only low terms up
to truncation, they either are constant or have a common boundary root. -/
@[expose]
def Barrier (D : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] (H : F →ₐ[k] K⟦X⟧)
    (_ : ∀ z, constantCoeff (H z) = algebraMap F K z)
    (s : K⟦X⟧) (_ : constantCoeff s = 1) (N : ℕ),
    (∀ i j, j ≤ N → N < D * j → coeff j (s * H (S.x i)) = 0) →
    (∀ i j, 0 < j → j ≤ N → coeff j (s * H (S.x i)) = 0) ∨
    ∃ a : K, ∀ i ∈ S.B,
      ∑ j ∈ Finset.range (N+1), coeff j (s * H (S.x i)) * a ^ j = 0

lemma barrier [Finite ι] (hN : 0 < S.N) : ∃ D, S.Barrier D := by
  obtain ⟨D, hD, hlift⟩ := S.low_lift
  use D
  intro K _ _ _ _ _ _ H hH s hs N hhigh
  let P i := trunc (N+1) (s * H (S.x i))
  have h0 i : (P i).eval 0 = algebraMap F K (S.x i) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_trunc, ite_eq_left (Nat.succ_pos _),
      coeff_zero_eq_constantCoeff, map_mul, hs, one_mul, hH]
  by_cases hprim : ∃ a : K, ∀ i ∈ S.B, (P i).eval a = 0
  · right
    simpa only [P, trunc_apply, Finset.range_eq_Ico, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial] using hprim
  have hd i : (P i).natDegree ≤ N / D := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [Nat.div_lt_iff_lt_mul hD, mul_comm] at hj
    rw [coeff_trunc]
    split
    · exact hhigh i j (by omega) hj
    · rfl
  let q := Ideal.Quotient.mkₐ k (Ideal.span {(X : K⟦X⟧) ^ (N+1)})
  have hq (z) : q z = 0 ↔ ∀ j < N+1, coeff j z = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.trans (Ideal.mem_span_singleton.trans X_pow_dvd_iff)
  let toPS : K[X] →ₐ[k] K⟦X⟧ :=
    { Polynomial.coeToPowerSeries.ringHom with
      commutes' := fun a => by
        rw [PowerSeries.algebraMap_apply]
        exact Polynomial.coe_C (algebraMap k K a) }
  have hi (g : K[X]) (dg : g.natDegree ≤ D * (N / D)) (hg : q g = 0) : g = 0 := by
    have dg' : g.natDegree ≤ N := dg.trans (Nat.mul_div_le _ _)
    ext j
    rw [Polynomial.coeff_zero]
    rcases le_or_gt j N with hj | hj
    · rw [← Polynomial.coeff_coe]
      exact (hq _).mp hg j (by omega)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (dg'.trans_lt hj)
  have hn (m : ℕ) : q s ^ m ≠ 0 := by
    intro he
    rw [← map_pow, hq] at he
    specialize he 0 (Nat.succ_pos _)
    rw [coeff_zero_eq_constantCoeff, map_pow, hs, one_pow] at he
    exact one_ne_zero he
  have hP i : q (P i) = q s * q (H (S.x i)) := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub, hq]
    intro j hj
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, ite_eq_left hj, sub_self]
  obtain ⟨φ, hφ⟩ := hlift K _ (q.comp toPS) P _ (q.comp H) (q s) hd hi hn hP
  left
  intro i j hj hj'
  have h := congrArg (fun p : K[X] => p.coeff j)
    (S.primitive_constant φ P h0 hφ hprim hN i)
  simpa [P, coeff_trunc, Nat.lt_succ_of_le hj', Polynomial.coeff_C, hj.ne, hj.ne'] using h

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
