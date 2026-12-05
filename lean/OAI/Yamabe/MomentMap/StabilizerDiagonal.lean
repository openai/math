module

public import OAI.Yamabe.MomentMap.StabilizerRotation

namespace OAI

@[expose] public section

/-!
# Equivariance of the companion moment equations

A basis rotation conjugates the chosen simple generator and acts trivially
on the other three factors. The formulas apply to all complex generators.
-/

namespace Yamabe.MomentMap.Stabilizer

open Complex
open scoped ComplexConjugate
noncomputable section

/-- Conjugation in the defining representation. -/
def conjugateBlock (k : Fin 3) (g : SpecialUnitaryRotation) (T : LieCoordinates) (h : Fin 3) : ℂ :=
  let a : ℂ := g.a
  let b := g.b
  if h = 0 then (a ^ 2 - b * conj b) * diagonalCoefficient T k + a * conj b * raise T k + a * b * lower T k
  else if h = 1 then a ^ 2 * raise T k - 2 * a * b * diagonalCoefficient T k - b ^ 2 * lower T k
  else a ^ 2 * lower T k - 2 * a * conj b * diagonalCoefficient T k - conj b ^ 2 * raise T k

def conjugate (k : Fin 3) (g : SpecialUnitaryRotation) (T : LieCoordinates) : LieCoordinates
  | .inl (l, h) => if l = k then conjugateBlock k g T h else T (.inl (l, h))
  | .inr _ => circle T

/-- Homogenize the polynomial identities to keep the determinant explicit. -/
def raw (k : Fin 3) (g : SpecialUnitaryRotation) (T : LieCoordinates) : LieCoordinates
  | .inl (l, h) => if l = k then conjugateBlock k g T h
      else ((g.a : ℂ) ^ 2 + g.b * conj g.b) * T (.inl (l, h))
  | .inr _ => ((g.a : ℂ) ^ 2 + g.b * conj g.b) * circle T

theorem raw_eq (k) (g : SpecialUnitaryRotation) (T) : raw k g T = conjugate k g T := by
  funext i
  rcases i with ⟨l, h⟩ | ⟨⟩ <;> simp only [raw, conjugate, g.det_eq_one, one_mul]

set_option maxHeartbeats 12000000 in
theorem raw_act (k : Fin 3) (g : SpecialUnitaryRotation) (T : LieCoordinates)
    (v : CoefficientSpace) (w : Weight) :
    act (raw k g T) (turn k g v) w =
      ((g.a : ℂ) ^ 2 + g.b * conj g.b) * turn k g (act T v) w := by
  rcases w with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [act, raw, conjugateBlock, turn, doublet, triplet, diagonalCoefficient, raise, lower, circle, sign,
      spin2, spin3] <;> ring_nf <;> rw [sqrt2_sq] <;> ring

theorem conjugate_act (k : Fin 3) (g : SpecialUnitaryRotation) (T : LieCoordinates)
    (v : CoefficientSpace) :
    act (conjugate k g T) (turn k g v) = turn k g (act T v) := by
  funext w
  simpa only [raw_eq, g.det_eq_one, one_mul] using raw_act k g T v w

theorem turn_nonzero (k : Fin 3) (g : SpecialUnitaryRotation) {v : CoefficientSpace}
    (h : v ≠ 0) : turn k g v ≠ 0 := by
  intro he
  have h' := turn_inv k g v
  rw [he, turn_zero] at h'
  exact h h'.symm

theorem turn_moment_zero (k : Fin 3) (g : SpecialUnitaryRotation) {v : CoefficientSpace}
    (h : moment v = 0) :
    moment (turn k g v) = 0 := by
  apply (moment_zero_iff _).mpr
  intro T
  have hw := conjugate_act k g.inv T (turn k g v)
  rw [turn_inv] at hw
  have hz := (moment_zero_iff _).mp h (conjugate k g.inv T)
  rw [hw] at hz
  constructor
  · rw [turn_adjoint]
    exact hz.1
  · rw [omega, turn_J, turn_adjoint]
    exact hz.2

end
end Yamabe.MomentMap.Stabilizer

end
end OAI

namespace OAI

@[expose] public section

/-!
# Diagonalizing a nonzero off-diagonal stabilizer component

A Hermitian generator with nonzero off-diagonal entry has positive
eigenvalue λ. The row (x + λ, y), normalized to length one, is a left
eigenvector. Rotation by this row preserves every former diagonal
stabilizer with zero coordinate in the rotated factor.
-/

namespace Yamabe.MomentMap.Stabilizer

open Complex Function
open scoped ComplexConjugate
noncomputable section

theorem eigenrow (x : ℝ) (y : ℂ) (hy : y ≠ 0) :
    ∃ (r : ℝ) (g : SpecialUnitaryRotation), 0 < r ∧
      (g.a : ℂ) * x + g.b * conj y = r * (g.a : ℂ) ∧
      (g.a : ℂ) * y - g.b * x = r * g.b := by
  have hy' := Complex.normSq_pos.mpr hy
  let r := Real.sqrt (x ^ 2 + y.normSq)
  let t := Real.sqrt ((x + r) ^ 2 + y.normSq)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr' : r ^ 2 = x ^ 2 + y.normSq := Real.sq_sqrt (by positivity)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht' : t ^ 2 = (x + r) ^ 2 + y.normSq := Real.sq_sqrt (by positivity)
  have htt : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : ((x + r) / t) ^ 2 + Complex.normSq (y / t) = 1 := by
    rw [div_pow, Complex.normSq_div, Complex.normSq_ofReal, ← pow_two, ← add_div, ← ht']
    exact div_self (pow_ne_zero _ ht.ne')
  let g : SpecialUnitaryRotation := ⟨(x + r) / t, y / t, he⟩
  have hr'' : (r : ℂ) ^ 2 = (x : ℂ) ^ 2 + y * conj y := by
    rw [Complex.mul_conj]
    exact_mod_cast hr'
  refine ⟨r, g, hr, ?_, ?_⟩ <;> simp only [g, ofReal_div, ofReal_add]
  · field_simp
    linear_combination -hr''
  · ring

/-- Diagonalize exactly one Hermitian component, leaving all others unchanged. -/
theorem diagonalize (z : Diagonal) (u : OffDiagonal) (k : Fin 3) (hk : u k ≠ 0) :
    ∃ (r : ℝ) (g : SpecialUnitaryRotation), 0 < r ∧
      conjugate k g (hermitian z u) =
        hermitian (update z k.castSucc r) (update u k 0) := by
  obtain ⟨r, g, hr, h₁, h₂⟩ := eigenrow (z k.castSucc) (u k) hk
  have h₃ := congrArg (starRingEnd ℂ) h₁
  have h₄ := congrArg (starRingEnd ℂ) h₂
  simp only [map_add, map_sub, map_mul, conj_conj, conj_ofReal] at h₃ h₄
  refine ⟨r, g, hr, ?_⟩
  funext i
  rcases i with ⟨l,h⟩ | ⟨⟩
  · by_cases hl : l = k
    · subst l
      fin_cases h <;> simp [conjugate, conjugateBlock, hermitian, diagonalCoefficient, raise, lower]
      · linear_combination (g.a : ℂ) * h₁ + conj g.b * h₂ + (r : ℂ) * g.det_eq_one
      · linear_combination (g.a : ℂ) * h₂ - g.b * h₁
      · linear_combination (g.a : ℂ) * h₄ - conj g.b * h₃
    · have hn : l.castSucc ≠ k.castSucc := (Fin.castSucc_injective 3).ne hl
      simp [conjugate, hermitian, hl, hn]
  · have hn : (3 : Fin 4) ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
    simp [conjugate, circle, hermitian, hn]

theorem conjugate_fixed (k : Fin 3) (g : SpecialUnitaryRotation) (x : Diagonal)
    (hx : x k.castSucc = 0) :
    conjugate k g (diagonalLieCoordinates x) = diagonalLieCoordinates x := by
  funext i
  rcases i with ⟨l,h⟩ | ⟨⟩
  · by_cases hl : l = k
    · subst l
      simp [conjugate, conjugateBlock, diagonalLieCoordinates, diagonalCoefficient, raise, lower, hx]
    · simp [conjugate, hl]
  · rfl

theorem turn_stabilizer (k : Fin 3) (g : SpecialUnitaryRotation) (v : CoefficientSpace)
    (t : DiagonalSpace)
    (hk : k ∈ freeFactors t) (ht : t ≤ stabilizer v) : t ≤ stabilizer (turn k g v) := by
  classical
  intro x hx
  rw [mem_stabilizer, ← conjugate_fixed k g x ((Finset.mem_filter.mp hk).2 x hx),
    conjugate_act, (mem_stabilizer v x).mp (ht hx), turn_zero]

end
end Yamabe.MomentMap.Stabilizer

end

end OAI
