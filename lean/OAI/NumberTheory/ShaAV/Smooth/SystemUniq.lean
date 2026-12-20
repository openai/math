module

public import OAI.NumberTheory.ShaAV.Smooth.System

/-!
# Uniqueness for implicit systems

A square polynomial system with identity Jacobian at the origin is injective on
tuples reducing to the origin, over any augmented local algebra. Factor differences
using a matrix reducing to the identity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV

open MvPolynomial

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R] [Aug R]
  {v w : ι → R}

lemma exists_divided_row [DecidableEq ι]
    (hv : ∀ i, Aug.res (v i) = 0) (hw : ∀ i, Aug.res (w i) = 0)
    (f : MvPolynomial ι ℂ) :
    ∃ L : ι → R,
      (∀ j, Aug.res (L j) = dPol f 0 (Pi.single j 1)) ∧
      aeval v f - aeval w f = ∑ j, L j * (v j - w j) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp [dPol_C], by simp⟩
  | add f g ihf ihg =>
    obtain ⟨L, hL, eL⟩ := ihf
    obtain ⟨M, hM, eM⟩ := ihg
    refine ⟨L+M, by simp [hL, hM, dPol_add], ?_⟩
    rw [map_add, map_add, add_sub_add_comm, eL, eM]
    simp [add_mul, Finset.sum_add_distrib]
  | mul_X f i ih =>
    obtain ⟨L, _, eL⟩ := ih
    refine ⟨fun j => v i * L j + if j = i then aeval w f else 0, ?_, ?_⟩
    · intro j
      have hf : Aug.res (aeval w f) = f.eval 0 := by
        rw [comp_aeval_apply, show (fun j => Aug.res (w j)) = 0 from funext hw]
        simp
      by_cases h : j = i
      · subst j
        simp [hv, hf, dPol_mul, dPol_X]
      · simp [h, hv, dPol_mul, dPol_X, Ne.symm h]
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← eL,
        map_mul, aeval_X]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring

lemma implicit_unique
    (q : ι → MvPolynomial ι ℂ)
    (hjac : ∀ i z, dPol (q i) 0 z = z i)
    (hv : ∀ i, Aug.res (v i) = 0) (hw : ∀ i, Aug.res (w i) = 0)
    (heq : ∀ i, aeval v (q i) = aeval w (q i)) :
    v = w := by
  classical
  choose L hL eL using fun i => exists_divided_row hv hw (q i)
  let M := Matrix.of L
  have hres : (Aug.res (R := R)).mapMatrix M = 1 := by
    ext i j
    change Aug.res (L i j) = _
    rw [hL, hjac, Matrix.one_apply, Pi.single_apply]
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply Aug.unit
    rw [AlgHom.map_det, hres, Matrix.det_one]
    exact one_ne_zero
  apply sub_eq_zero.mp
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [Matrix.mulVec_zero]
  funext i
  change (∑ j, L i j * (v j - w j)) = 0
  rw [← eL, heq, sub_self]

end SAV
