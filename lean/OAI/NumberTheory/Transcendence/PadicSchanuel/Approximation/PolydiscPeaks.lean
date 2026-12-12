module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Transcendence.Arith.Local.Adic

/-!
# Maximal polynomial norms on a nonarchimedean polydisc

Reduction modulo the maximal ideal gives simultaneous maximizers of the evaluation
norms of finitely many polynomials on the closed unit polydisc. In particular,
the maximum bounds every coefficient. The result also compares evaluations of two
polynomials to an evaluation of their product on a smaller ball.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation
open MvPolynomial IsLocalRing

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {ι : Type*}

open Arith.Local in
/-- Reduction, nonvanishing of which guarantees the maximum. -/
lemma detector (P : MvPolynomial ι K) :
    ∃ R : MvPolynomial ι (res K), R ≠ 0 ∧
      ∀ x : ι → integers K, eval (residue _ ∘ x) R ≠ 0 →
        (∀ d, ‖P.coeff d‖ ≤ ‖eval (Subtype.val ∘ x) P‖) ∧
        (∀ y : ι → K, (∀ i, ‖y i‖ ≤ 1) → ‖eval y P‖ ≤ ‖eval (Subtype.val ∘ x) P‖) := by
  by_cases h : P = 0
  · exact ⟨1, one_ne_zero, by simp [h]⟩
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d ↦ ‖P.coeff d‖) (support_nonempty.mpr h)
  let c := P.coeff d
  have hc : c ≠ 0 := mem_support_iff.mp hd
  have bd e : ‖P.coeff e‖ ≤ ‖c‖ := by
    by_cases he : P.coeff e = 0
    · simp [he]
    exact hmax _ (mem_support_iff.mpr he)
  let j := algebraMap (integers K) K
  obtain ⟨Q, hQ⟩ : C c⁻¹ * P ∈ Set.range (map j) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro b hb
    obtain ⟨e, _, rfl⟩ := mem_coeffs_iff.mp hb
    rw [coeff_C_mul]
    refine ⟨⟨c⁻¹ * P.coeff e, mem_integers.mpr ?_⟩, rfl⟩
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hc), mul_one]
    exact bd e
  have value (x : ι → integers K) :
      ‖eval (Subtype.val ∘ x) P‖ = ‖c‖ * ‖eval x Q‖ := by
    change ‖eval (j ∘ x) P‖ = ‖c‖ * ‖j (eval x Q)‖
    rw [map_eval, hQ, map_mul, eval_C, ← norm_mul, mul_inv_cancel_left₀ hc]
  refine ⟨map (residue _) Q, ?_, fun x hx ↦ ?_⟩
  · have hdQ : Q.coeff d = 1 := by
      apply Subtype.ext
      change j (Q.coeff d) = 1
      rw [← coeff_map, hQ, coeff_C_mul]
      exact inv_mul_cancel₀ hc
    intro hz
    replace hz := congrArg (fun p => p.coeff d) hz
    rw [coeff_map, hdQ, map_one] at hz
    exact one_ne_zero (hz.trans (by simp))
  · rw [← map_eval, Ne, residue_eq_zero_iff_norm, not_lt] at hx
    have hbound : ‖(eval x) Q‖ ≤ 1 := mem_integers.mp (eval x Q).property
    rw [value, le_antisymm hbound hx, mul_one]
    refine ⟨bd, fun y hy ↦ ?_⟩
    let Y : ι → integers K := fun i ↦ ⟨_, mem_integers.mpr (hy i)⟩
    exact (value Y).le.trans (mul_le_of_le_one_right (norm_nonneg _) (mem_integers.mp (eval Y Q).property))

variable [IsAlgClosed K]

open Arith.Local in
public lemma peaks {J : Type*} [Fintype J] (P : J → MvPolynomial ι K) :
    ∃ x : ι → K, (∀ i, ‖x i‖ ≤ 1) ∧
      ∀ j, (∀ d, ‖(P j).coeff d‖ ≤ ‖eval x (P j)‖) ∧
        (∀ y : ι → K, (∀ i, ‖y i‖ ≤ 1) → ‖eval y (P j)‖ ≤ ‖eval x (P j)‖) := by
  choose D nz gd using fun j ↦ detector (P j)
  have h : ∏ j, D j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ nz _)
  rw [Ne, MvPolynomial.funext_iff, not_forall] at h
  obtain ⟨y, hy⟩ := h
  choose x hx using fun i ↦ residue_surjective (y i)
  rw [← show residue _ ∘ x = y from funext hx, map_prod, map_zero] at hy
  exact ⟨_, fun i ↦ mem_integers.mp (x i).property,
    fun j ↦ gd j x (Finset.prod_ne_zero_iff.mp hy j (Finset.mem_univ _))⟩

public lemma peak (P : MvPolynomial ι K) :
    ∃ x : ι → K, (∀ i, ‖x i‖ ≤ 1) ∧ ∀ d, ‖P.coeff d‖ ≤ ‖eval x P‖ := by
  obtain ⟨x, b, h⟩ := peaks (fun _ : Unit ↦ P)
  exact ⟨x, b, (h ()).1⟩

public lemma merge {R : Type*} [CommSemiring R] [Algebra R K]
    (P Q : MvPolynomial ι R) {x y a : ι → K} {r : ℝ}
    (hx : ∀ i, ‖x i - a i‖ < r) (hy : ∀ i, ‖y i - a i‖ < r) :
    ∃ z : ι → K, (∀ i, ‖z i - a i‖ < r) ∧
      ‖aeval x P‖ * ‖aeval y Q‖ ≤ ‖aeval z (P * Q)‖ := by
  let w (t : Unit → K) (i : ι) := x i + t () * (y i - x i)
  let u := eval₂Hom (C.comp (algebraMap R K))
    (fun i ↦ C (x i) + X () * C (y i - x i))
  have eq (t) (p : MvPolynomial ι R) : eval t (u p) = aeval (w t) p := by
    have eval_comp_C : (eval t).comp C = RingHom.id _ := RingHom.ext (fun _ ↦ eval_C ..)
    simp only [u, map_eval₂Hom, map_add, map_mul, eval_C, eval_X,
      ← RingHom.comp_assoc, eval_comp_C, RingHom.id_comp]
    rfl
  obtain ⟨t, b, h⟩ := peaks (fun i : Bool ↦ if i then u Q else u P)
  refine ⟨w t, fun i ↦ ?_, ?_⟩
  · have hdist : ‖y i - x i‖ < r := by
      rw [← dist_eq_norm]
      apply lt_of_le_of_lt (IsUltrametricDist.dist_triangle_max _ (a i) _)
      rw [dist_comm (a i), dist_eq_norm, dist_eq_norm]
      exact max_lt (hy i) (hx i)
    unfold w; rw [add_sub_right_comm]
    refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (hx i) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (b ())).trans_lt hdist
  · rw [map_mul, norm_mul]
    apply mul_le_mul _ _ (norm_nonneg _) (norm_nonneg _)
    · rw [← show w 0 = x by ext; simp [w], ← eq, ← eq]
      exact (h false).2 0 (by simp)
    · rw [← show w 1 = y by ext; simp [w], ← eq, ← eq]
      exact (h true).2 1 (by simp)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation
