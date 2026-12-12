module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.GeneratedExpressions
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.Valuation.IsTrivialOn
import OAI.NumberTheory.Vojta.Unbounded.BelyiPolynomial
import OAI.NumberTheory.Vojta.Unbounded.Switch.AlgebraicIndependence

/-!
# Separated expressions: change of variables by Belyi polynomial

Compare the proof of the separated case in Main (l.3189ff).
Given finitely many translated charts of a generic tuple, take a
Belyi map per-variable (we even use the same polynomial `R`),
sending all the translation marks into `{0,1}`. Get a new tuple
`z` for use with the joint-radical bound. Pull back the entire
`{0,1}` fiber (polynomial `E`), and set `e = ∏ i, E(x i)`.
As a function of `x`, this is akin to the section cutting out
the marked divisor after enlarging the marks.

Record how the pullback factor interacts with valuations: `j * e`
is controlled by the local height of `z`; where all the `x` are
integral, `e` earns a gain if the joint radical incurs a cost.
These comparisons replace some of Main's height counting
and are statements over value groups rather than ℝ.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Separated

open Polynomial

variable {K I : Type} [Field K] [CharZero K] [Fintype I]

/-- A change of variables certified by its valuative properties. -/
public structure Linkage (x : I → K) (J : Finset K) (z : I → K) (e : K) : Prop where
  nonzero : e ≠ 0
  coeff : ∀ j ∈ J, j ≠ 0
  independent : AlgebraicIndependent ℚ z
  chart (O : ValuationSubring K) (hQ : ∀ q, algebraMap ℚ K q ∈ O) :
    ∃ T : Finset I, ∀ j ∈ J, O.valuation (j * e) ≤ O.valuation (∏ i ∈ T, z i)
  outside (O : ValuationSubring K) (hQ : ∀ q, algebraMap ℚ K q ∈ O)
      (hx : ∀ i, O.valuation (x i) ≤ 1) :
    O.valuation e < 1 ∨
      O.valuation e ≤ 1 ∧ ∀ i, O.valuation (z i) = 1 ∧ O.valuation (1 - z i) = 1

section
variable (O : ValuationSubring K) (hQ : ∀ q, algebraMap ℚ K q ∈ O)
include hQ

private lemma small {x : K} (hx : O.valuation x ≤ 1) (R : ℚ[X]) :
    O.valuation (aeval x R) ≤ 1 := by
  rw [O.valuation_le_one_iff] at *
  let A : Subalgebra ℚ K := { O.toSubring with algebraMap_mem' := hQ }
  have h : Algebra.adjoin ℚ ({x} : Set K) ≤ A :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)
  exact h (aeval_mem_adjoin_singleton ℚ x)

private lemma divides {x : K} (hx : O.valuation x ≤ 1)
    {E P : ℚ[X]} (hE : O.valuation (aeval x E) = 1)
    {n : ℕ} (hd : P ∣ E ^ n) : O.valuation (aeval x P) = 1 := by
  apply le_antisymm (small O hQ hx P)
  obtain ⟨Q, hQ'⟩ := hd
  calc
    _ = O.valuation (aeval x (E ^ n)) := by rw [map_pow, map_pow, hE, one_pow]
    _ ≤ O.valuation (aeval x P) := by
        rw [hQ', map_mul, map_mul]
        exact mul_le_of_le_one_right' (small O hQ hx Q)

private lemma single {x : K} {a : ℚ} (hx : x ≠ (a : K))
    {R E : ℚ[X]} (hR : 0 < R.natDegree) (hE : E.natDegree = R.natDegree + 1)
    (ha : E.IsRoot a) :
    O.valuation ((x - a)⁻¹ * aeval x E) ≤
      if 1 < O.valuation x then O.valuation (aeval x R) else 1 := by
  obtain ⟨Q, h⟩ := dvd_iff_isRoot.mpr ha
  have he : E ≠ 0 := ne_zero_of_natDegree_gt (show 0 < E.natDegree by omega)
  have hq : Q ≠ 0 := right_ne_zero_of_mul (h ▸ he)
  have hd : Q.natDegree = R.natDegree := by
    rw [h, natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C] at hE
    omega
  rw [h, map_mul (aeval x), map_sub, aeval_X, aeval_C, show algebraMap ℚ K a = a from rfl,
    inv_mul_cancel_left₀ (sub_ne_zero.mpr hx)]
  split_ifs with hx'
  · have : O.valuation.IsTrivialOn ℚ :=
      .of_le_one _ (fun a => (O.valuation_le_one_iff _).mpr (hQ a))
    simp only
      [valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hx' hq,
       valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hx'
         (ne_zero_of_natDegree_gt hR),
       hd, le_rfl]
  · exact small O hQ (not_lt.mp hx') Q

end

/-- The change of variables for any finite set of separated expressions. -/
public theorem exists_linkage {x : I → K} (hx : AlgebraicIndependent ℚ x)
    {J : Finset K} (hs : ∀ j ∈ J, Separated x j) :
    ∃ z e, Linkage x J z e := by
  classical
  choose a ha using fun j : J => hs j.val j.property
  let S := Finset.univ.image (fun p : J × I =>
    algebraMap ℚ (AlgebraicClosure ℚ) (a p.1 p.2))
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  obtain ⟨R, E, hR, hE, -, hd, hS⟩ := exists_belyi S
  have hr (j : J) (i : I) : E.IsRoot (a j i) := by
    have := hS _ (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)
    rw [aeval_algebraMap_apply, map_eq_zero] at this
    exact this
  have he : E ≠ 0 := ne_zero_of_natDegree_gt (show 0 < E.natDegree by omega)
  have hRt : Transcendental ℚ R := by
    apply R.transcendental hR.ne'
    rw [mem_nonZeroDivisors_iff_ne_zero, leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt hR
  refine ⟨fun i => aeval (x i) R, ∏ i, aeval (x i) E, ?_, fun j hj => (hs j hj).ne_zero hx,
    hx.polynomial_aeval_of_transcendental (fun _ => hRt), ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ h => hx.transcendental i ⟨E, he, h⟩
  · intro O hQ
    refine ⟨Finset.univ.filter (fun i => 1 < O.valuation (x i)), fun j hj => ?_⟩
    have hj' : j = _ := ha ⟨j, hj⟩
    rw [hj', ← Finset.prod_mul_distrib, map_prod, map_prod, Finset.prod_filter]
    exact Finset.prod_le_prod fun i _ => single O hQ (ne_rat hx _ _) hR hE (hr _ _)
  · intro O hQ hv
    rw [map_prod]
    have h1 := fun i (_ : i ∈ Finset.univ) => small O hQ (hv i) E
    rcases (Finset.prod_le_one h1).lt_or_eq with h | h
    · exact .inl h
    refine .inr ⟨h.le, fun i => ?_⟩
    have he' := (Finset.prod_eq_one_iff_of_le_one h1).mp h i (Finset.mem_univ i)
    refine ⟨divides O hQ (hv i) he' (dvd_trans (dvd_mul_right ..) hd), ?_⟩
    rw [O.valuation.map_sub_swap, ← map_one (aeval (R := ℚ) (x i)), ← map_sub]
    exact divides O hQ (hv i) he' (dvd_trans (dvd_mul_left ..) hd)

end OAI.NumberTheory.Vojta.Unbounded.Switch.Separated
