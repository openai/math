module

public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower
public import Mathlib.Algebra.Algebra.Rat
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
import OAI.NumberTheory.Transcendence.Shared.LinearNormalization
import OAI.NumberTheory.ABC.Curve.HomogeneousEvaluation

/-!
# Reduction to monic polynomials

Given integral log differentials supported on certain variables,
we shear and generate them integrally using dlogs of polynomials
monic in the distinguished variable.

The integral reduction to the subfield in fewer variables uses
`OAI.NumberTheory.Vojta.Geometry.dlogIsometry` from the bounded-degree library. The shear
follows Main lines 3790–3797; we reuse
`LinearNormalization` (which notes ports under
Apache License 2.0; see its header). In particular our restriction
and scaling along a line are adapted from the proofs of
`base_shear` and `isIntegral_of_line_root` there.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Fields

variable {I K : Type} [Field K] [CharZero K]

section Restrict

open MvPolynomial

-- The dlog isometry lets us restrict the field while retaining
-- integrality. Write the resulting dlogs as differences of polynomial dlogs.
private lemma to_poly (O : ValuationSubring K) (hQ : ∀ q, algebraMap ℚ K q ∈ O)
    (x : I → K) (ω : Ω[K⁄ℚ]) (hint : ω ∈ logLattice ℚ O)
    (hhor : ω ∈ dSpan ℚ (Set.range x)) :
    ω ∈ Submodule.span O
      ((fun p : MvPolynomial I ℚ => dlog ℚ (aeval x p)) '' {p | p ≠ 0}) := by
  let E := IntermediateField.adjoin ℚ (Set.range x)
  have h : ω ∈ Submodule.span O (dlog ℚ '' (E : Set K)) := by
    have e : Set.range (fun z => dlog ℚ (algebraMap E K z)) =
        dlog ℚ '' (E : Set K) := by
      change Set.range (dlog ℚ ∘ (Subtype.val : ↥(E : Set K) → K)) = _
      rw [Set.range_comp, Subtype.range_coe]
    rw [← e]
    refine dlogIsometry.restrict ℚ E O hQ ω hint ?_
    rwa [e, span_dlog_eq, dSpan_adjoin]
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨z, hz, rfl⟩
  by_cases hz0 : z = 0
  · rw [hz0, dlog_zero]
    exact zero_mem _
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).mp hz
  obtain ⟨hp, hq⟩ := div_ne_zero_iff.mp hz0
  rw [dlog_div _ hp hq]
  exact sub_mem
    (Submodule.subset_span ⟨p, ne_zero_of_map hp, rfl⟩)
    (Submodule.subset_span ⟨q, ne_zero_of_map hq, rfl⟩)

private lemma finite_span {R M α : Type} [Semiring R] [AddCommMonoid M] [Module R M]
    {T : Finset M} {f : α → M} {φ : α → Prop}
    (h : (T : Set M) ⊆ Submodule.span R (f '' {a | φ a})) :
    ∃ P : Finset α, (∀ p ∈ P, φ p) ∧ (T : Set M) ⊆ Submodule.span R (f '' (P : Set α)) := by
  obtain ⟨S, hS, hT⟩ := Submodule.subset_span_finite_of_subset_span h
  obtain ⟨P, hP, hfin, he⟩ := S.finite_toSet.exists_subset_finite_image_eq hS
  exact ⟨hfin.toFinset, fun _ hp => hP (hfin.mem_toFinset.mp hp),
    by rwa [hfin.coe_toFinset, he]⟩

end Restrict

section Direction

open MvPolynomial OAI.NumberTheory.Transcendence.Shared.LinearNormalization

-- Avoid the zero loci of all top components, normalizing to
-- keep the distinguished coordinate fixed in the shear.
private lemma direction (i : I) (P : Finset (MvPolynomial I ℚ))
    (hP : ∀ p ∈ P, p ≠ 0) :
    ∃ v : I → ℚ, v i = 1 ∧
      ∀ p ∈ P, eval v (homogeneousComponent p.totalDegree p) ≠ 0 := by
  have h : X i * (∏ p ∈ P, homogeneousComponent p.totalDegree p) ≠ 0 :=
    mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.mpr
      (fun p hp => topComponent_ne_zero (hP p hp)))
  obtain ⟨w₀, hw⟩ := exists_base_nonzero ℚ h
  set w := algebraMap ℚ ℚ ∘ w₀
  rw [map_mul, eval_X, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hw
  refine ⟨(w i)⁻¹ • w, inv_mul_cancel₀ hw.1, fun p hp => ?_⟩
  rw [OAI.NumberTheory.ABC.Curve.eval_smul (homogeneousComponent_isHomogeneous _ _)]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hw.1)) (hw.2 p hp)

end Direction

open OAI.NumberTheory.Transcendence.Shared.LinearNormalization Polynomial

private lemma eval_line (B : Subalgebra ℚ K)
    (p : MvPolynomial I ℚ) (w : I → B) (v : I → ℚ)
    (x : I → K) (t : K)
    (h : ∀ j, algebraMap B K (w j) + algebraMap ℚ K (v j) * t = x j) :
    aeval t (line p w v) = MvPolynomial.aeval x p := by
  let f : B[X] →ₐ[ℚ] K := (aeval t).restrictScalars ℚ
  change f (line p w v) = _
  have e : (fun j => f (C (w j) + C (algebraMap ℚ B (v j)) * X)) = x := by
    funext j
    simpa only [f, AlgHom.restrictScalars_apply, map_add, map_mul, aeval_C, aeval_X,
      ← IsScalarTower.algebraMap_apply ℚ B K] using h j
  rw [line, MvPolynomial.comp_aeval_apply, e]

private lemma dlog_scale (a : ℚ) (ha : a ≠ 0) (z : K) :
    dlog ℚ z = dlog ℚ (algebraMap ℚ K a * z) := by
  by_cases hz : z = 0
  · rw [hz, mul_zero]
  have e : dlog ℚ (algebraMap ℚ K a) = 0 := by
    rw [dlog, Derivation.map_algebraMap, smul_zero]
  rw [dlog_mul _ ((_root_.map_ne_zero _).mpr ha) hz, e, zero_add]

-- Restrict to the chosen line direction. The leading coefficient
-- is a nonzero rational number, so monic normalization does not
-- change dlog and retains coefficients in the subalgebra.
private lemma as_monic (B : Subalgebra ℚ K)
    (p : MvPolynomial I ℚ) (x : I → K) (v : I → ℚ) (t : K)
    (hw : ∀ j, x j - algebraMap ℚ K (v j) * t ∈ B)
    (htop : MvPolynomial.eval v
      (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0) :
    ∃ q : K[X], (q.Monic ∧ ∀ n, q.coeff n ∈ B) ∧
      dlog ℚ (MvPolynomial.aeval x p) = dlog ℚ (q.eval t) := by
  let w : I → B := fun j => ⟨_, hw j⟩
  set c := MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p)
  let q := C (algebraMap ℚ B c⁻¹) * line p w v
  refine ⟨q.map (algebraMap B K), ⟨Monic.map _ ?_, fun n => ?_⟩, ?_⟩
  · have hd := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_line_le p w v) (by
      rw [coeff_line_totalDegree]
      exact (_root_.map_ne_zero _).mpr htop)
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff, hd,
      coeff_line_totalDegree, ← map_mul, inv_mul_cancel₀ htop, map_one]
  · rw [coeff_map]
    exact (q.coeff n).property
  · rw [eval_map_algebraMap]
    unfold q
    rw [map_mul, aeval_C, eval_line B p w v x t (fun _ => sub_add_cancel _ _),
      ← IsScalarTower.algebraMap_apply]
    exact dlog_scale _ (inv_ne_zero htop) _

variable [DecidableEq I]

/-- Simultaneously shear entries in `s` along entry `i` (used with `i ∉ s`). -/
@[expose] public def shear (x : I → K) (i : I) (s : Finset I) (c : I → ℚ) : I → K :=
  fun j => if j ∈ s then x j - algebraMap ℚ K (c j) * x i else x j

private lemma shifted_mem (x : I → K) (i : I) (s : Finset I) (hi : i ∉ s)
    (c : I → ℚ) (hc : c i = 1) (j : I) (hj : j ∈ insert i s) :
    x j - algebraMap ℚ K (c j) * shear x i s c i ∈
      Algebra.adjoin ℚ (shear x i s c '' (s : Set I)) := by
  rw [show shear x i s c i = x i from ite_eq_right hi]
  rcases Finset.mem_insert.mp hj with h | h
  · rw [h, hc, map_one, one_mul, sub_self]
    exact zero_mem _
  · exact Algebra.subset_adjoin ⟨j, h, ite_eq_left h⟩

/--
Reduce a finite list of integral forms supported on the variables indexed
by `insert i s` to dlogs of monic polynomials in the distinguished variable,
after a shear. The coefficients are polynomial in the sheared `s`-variables.
-/
public theorem reduce_monic
    (O : ValuationSubring K) (hQ : ∀ q, algebraMap ℚ K q ∈ O)
    (x : I → K) (i : I) (s : Finset I) (hi : i ∉ s)
    (T : Finset Ω[K⁄ℚ]) (hint : (T : Set Ω[K⁄ℚ]) ⊆ logLattice ℚ O)
    (hhor : (T : Set Ω[K⁄ℚ]) ⊆ dSpan ℚ (x '' (↑(insert i s) : Set I))) :
    ∃ c : I → ℚ, ∃ Q : Finset K[X],
      let z := shear x i s c
      (∀ q ∈ Q, q.Monic ∧ ∀ n, q.coeff n ∈ Algebra.adjoin ℚ (z '' (s : Set I))) ∧
      (T : Set Ω[K⁄ℚ]) ⊆ Submodule.span O
        ((fun q : K[X] => dlog ℚ (q.eval (z i))) '' (Q : Set K[X])) := by
  let A := insert i s
  let x₀ := x ∘ (Subtype.val : A → I)
  have e : Set.range x₀ = x '' (A : Set I) := by
    rw [Set.range_comp, Subtype.range_coe]
  obtain ⟨P, hP, hspan⟩ := finite_span (T := T)
    (fun ω hω => to_poly O hQ x₀ ω (hint hω) (by rw [e]; exact hhor hω))
  obtain ⟨v, hvi, htop⟩ := direction (⟨i, Finset.mem_insert_self ..⟩ : A) P hP
  let c (j : I) := if h : j ∈ A then v ⟨j, h⟩ else 0
  have ec (j : A) : c j = v j := dite_eq_left j.property
  have hc : c i = 1 := (ec ⟨i, Finset.mem_insert_self ..⟩).trans hvi
  let z := shear x i s c
  let B := Algebra.adjoin ℚ (z '' (s : Set I))
  have hw (j : A) : x₀ j - algebraMap ℚ K (v j) * z i ∈ B := by
    rw [← ec]
    exact shifted_mem x i s hi c hc j j.property
  refine ⟨c, ?_⟩
  dsimp only
  apply finite_span
  intro ω hω
  refine Submodule.span_mono ?_ (hspan hω)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, eq⟩ := as_monic B p x₀ v (z i) hw (htop p hp)
  exact ⟨q, hq, eq.symm⟩

end OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination
