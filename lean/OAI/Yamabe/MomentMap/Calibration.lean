module

public import OAI.Yamabe.MomentMap.StabilizerDiagonal

namespace OAI

@[expose] public section

/-!
# Moment constraints in the companion calibration lemma

This module encodes the moment constraints m_H = n = 0 from the
companion paper. It proves invariance of the constraints and of the
squared B-moment under the special unitary basis changes used below.
-/

namespace Yamabe.MomentMap.Calibration

open Stabilizer Complex Finset
open scoped ComplexConjugate
noncomputable section

def isB (i : Axis) : Prop := ∃ h, i = .inl (1, h)

def constrained (v : CoefficientSpace) : Prop :=
  (∀ i, ¬isB i → realMoment v i = 0) ∧ ∀ i, complexMoment v i = 0

def bNormSq (v : CoefficientSpace) : ℝ := ∑ h, realMoment v (.inl (1, h)) ^ 2

/-- Complex-linear coefficients against the diagonal, raising and lowering
basis (as opposed to the orthonormal Hermitian basis). -/
def value (v : CoefficientSpace) (i : Axis) : ℂ := pairing v (act (direction i) v)

theorem pairing_expansion (v : CoefficientSpace) (T : LieCoordinates) :
    pairing v (act T v) = ∑ i, T i * value v i := by
  let F := (pairingLinear v).comp (infinitesimal v)
  change F T = ∑ i, T i * F (direction i)
  have he : (∑ i, T i • direction i) = T := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, direction, mul_ite, mul_one, mul_zero,
      Fintype.sum_ite_eq']
  rw [← he, map_sum, he]
  simp only [map_smul, smul_eq_mul]

theorem m_complex (v : CoefficientSpace) (i : Axis) :
    (realMoment v i : ℂ) = pairing v (act (generator i) v) :=
  conj_eq_iff_re.mp (pairing_hermitian (adj_generator i) v)

theorem m_coeff (v : CoefficientSpace) (k : Fin 3) :
    (realMoment v (.inl (k, 0)) : ℂ) = value v (.inl (k, 0)) ∧
    (realMoment v (.inl (k, 1)) : ℂ) = value v (.inl (k, 1)) + value v (.inl (k, 2)) ∧
    (realMoment v (.inl (k, 2)) : ℂ) = I * (value v (.inl (k, 2)) - value v (.inl (k, 1))) := by
  let F := (pairingLinear v).comp (infinitesimal v)
  simp only [m_complex]
  refine ⟨rfl, F.map_add _ _, ?_⟩
  change F (I • (direction _ - direction _)) = I * (F _ - F _)
  simp

theorem bNormSq_complex (v : CoefficientSpace) :
    (bNormSq v : ℂ) = value v (.inl (1, 0)) ^ 2 +
      4 * value v (.inl (1, 1)) * value v (.inl (1, 2)) := by
  obtain ⟨hz,hp,hm⟩ := m_coeff v 1
  simp only [bNormSq, Fin.sum_univ_three, ofReal_add, ofReal_pow, hz, hp, hm, mul_pow, I_sq]
  ring

theorem value_vanish {v : CoefficientSpace} (hv : constrained v) (i : Axis) (hi : ¬ isB i) :
    value v i = 0 := by
  rcases i with ⟨k, h⟩ | ⟨⟩
  · have hk : k ≠ 1 := by rintro rfl; exact hi ⟨h, rfl⟩
    have hm (j : Fin 3) : realMoment v (.inl (k, j)) = 0 := hv.1 _ (by simp [isB, hk])
    obtain ⟨hz,hp,hn⟩ := m_coeff v k
    simp only [hm, ofReal_zero] at hz hp hn
    have hd := (mul_eq_zero.mp hn.symm).resolve_left I_ne_zero
    fin_cases h
    · exact hz.symm
    · change value v (.inl (k, 1)) = 0
      linear_combination -(hp + hd) / 2
    · change value v (.inl (k, 2)) = 0
      linear_combination (hd - hp) / 2
  · change pairing v (act (generator (.inr ())) v) = 0
    rw [← m_complex, hv.1 _ hi, ofReal_zero]

theorem pairing_constrained {v : CoefficientSpace} (hv : constrained v) (T : LieCoordinates) :
    pairing v (act T v) = diagonalCoefficient T 1 * value v (.inl (1,0)) +
      raise T 1 * value v (.inl (1,1)) + lower T 1 * value v (.inl (1,2)) := by
  have hA h := value_vanish hv (.inl (0,h)) (by simp [isB])
  have hC h := value_vanish hv (.inl (2,h)) (by simp [isB])
  have hD := value_vanish hv (.inr ()) (by simp [isB])
  simp [pairing_expansion, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three,
    diagonalCoefficient, raise, lower, hA, hC, hD]

theorem omega_constrained {v : CoefficientSpace} (hv : constrained v) (T : LieCoordinates) :
    omega v (act T v) = 0 := by
  apply vanish_generators ((pairingLinear (J v)).comp (infinitesimal v)) _ T
  intro i
  change omega v (act (generator i) v) = 0
  simpa [complexMoment] using hv.2 i

theorem pairing_turn (k : Fin 3) (g : SpecialUnitaryRotation) (T : LieCoordinates)
    (v : CoefficientSpace) :
    pairing (turn k g v) (act T (turn k g v)) =
      pairing v (act (conjugate k g.inv T) v) := by
  rw [turn_adjoint, ← conjugate_act, turn_inv]

theorem normSq_turn (k : Fin 3) (g : SpecialUnitaryRotation) (v : CoefficientSpace) :
    normSq (turn k g v) = normSq v := by
  apply ofReal_injective
  rw [← pairing_self, ← pairing_self, turn_pairing]

theorem constrained_turn (k : Fin 3) (g : SpecialUnitaryRotation) {v : CoefficientSpace}
    (hv : constrained v) :
    constrained (turn k g v) := by
  constructor
  · intro i hi
    rw [realMoment, pairing_turn, pairing_constrained hv]
    rcases i with ⟨l,h⟩ | ⟨⟩
    · have hl : l ≠ 1 := by rintro rfl; exact hi ⟨h, rfl⟩
      by_cases he : 1 = k
      · subst k
        fin_cases h <;>
          simp [diagonalCoefficient, raise, lower, conjugate, conjugateBlock, generator, direction, hl]
      · fin_cases h <;> simp [diagonalCoefficient, raise, lower, conjugate, generator, direction, he, hl]
    · simp [diagonalCoefficient, raise, lower, conjugate, conjugateBlock, generator, direction]
  · intro i
    have he := omega_constrained hv (conjugate k g.inv (generator i))
    simp only [omega] at he
    rw [complexMoment, omega, turn_J, turn_adjoint, ← conjugate_act, turn_inv, he]
    simp

theorem bNormSq_turn (k : Fin 3) (g : SpecialUnitaryRotation) {v : CoefficientSpace}
    (hv : constrained v) :
    bNormSq (turn k g v) = bNormSq v := by
  apply ofReal_injective
  rw [bNormSq_complex, bNormSq_complex]
  have he (i : Axis) := pairing_turn k g (direction i) v
  change ∀ i, value (turn k g v) i = _ at he
  simp only [he, pairing_constrained hv]
  by_cases hk : 1 = k
  · subst k
    simp [diagonalCoefficient, raise, lower, conjugate, conjugateBlock, direction, SpecialUnitaryRotation.inv]
    linear_combination
      (value v (.inl (1, 0)) ^ 2 + 4 * value v (.inl (1, 1)) * value v (.inl (1, 2))) *
        ((g.a : ℂ) ^ 2 + g.b * conj g.b + 1) * g.det_eq_one
  · simp [diagonalCoefficient, raise, lower, conjugate, hk, direction]

end
end Yamabe.MomentMap.Calibration

end

end OAI
