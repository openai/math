module

public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.HeightInequality
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Transcendence.Geo.Proj.Chart

public section
namespace OAI.NumberTheory.Vojta.Unbounded
open MvPolynomial

lemma ratioField_smul (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E]
    (a : ι → E) {t : E} (ht : t ≠ 0) :
    ratioField F (t • a) = ratioField F a := by
  simp only [ratioField, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]

namespace HigherAbc

variable {n : ℕ}

/-- Any proposed exceptional equation as in B can be avoided
(even by a rational point with all coordinates nonzero). -/
lemma avoiding (hn : 2 ≤ n) {P : MvPolynomial (Fin n) ℚ} (hP : P ≠ 0) :
    ∃ a : Fin (n + 1) → ℚ, ∑ i, a i = 0 ∧ (∀ i, a i ≠ 0) ∧ aeval (a ∘ Fin.castSucc) P ≠ 0 := by
  rw [Ne, funext_set_iff (fun _ => Set.Ioi 0) (fun _ => Set.Ioi_infinite _)] at hP
  push Not at hP
  obtain ⟨x, hx, hP⟩ := hP
  rw [map_zero] at hP
  have xpos (i) : 0 < x i := hx _ trivial
  have : NeZero n := ⟨by omega⟩
  refine ⟨Fin.snoc x (-(∑ i, x i)), ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_castSucc]
  · refine Fin.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last, neg_ne_zero]
      exact (Finset.sum_pos (fun i _ => xpos i) Finset.univ_nonempty).ne'
    · rw [Fin.snoc_castSucc]
      exact (xpos i).ne'
  · rw [aeval_eq_eval]
    simpa [Function.comp_def] using hP

lemma aeval_scale {ι R : Type} [CommRing R] [Algebra ℚ R] {P : MvPolynomial ι ℚ} {d : ℕ}
    (hp : P.IsHomogeneous d) (x : ι → R) (t : R) :
    aeval (t • x) P = t ^ d * aeval x P :=
  AlgebraicGeometry.PSpace.hom_eval_scale hp (aeval _).toRingHom (aeval _).toRingHom t
    (by simp) (by simp)

lemma avoid_smul_iff {E : Type} [Field E] [CharZero E] {P : MvPolynomial (Fin n) ℚ} {d : ℕ}
    (hp : P.IsHomogeneous d) (a : Fin (n + 1) → E) {t : E} (ht : t ≠ 0) :
    aeval ((t • a) ∘ Fin.castSucc) P ≠ 0 ↔ aeval (a ∘ Fin.castSucc) P ≠ 0 := by
  change aeval (t • (a ∘ Fin.castSucc)) P ≠ 0 ↔ _
  rw [aeval_scale hp, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ ht)]

end HigherAbc
end OAI.NumberTheory.Vojta.Unbounded
