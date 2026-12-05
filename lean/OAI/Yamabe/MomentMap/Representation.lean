module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

namespace OAI

@[expose] public section

/-!
# The coefficient representation for the companion filling X(3,4,0)

We use the matter representation and moment equations of the companion paper.
Weights are ordered from highest to lowest. Tensor coefficients refer to
orthonormal weight bases. We use conjugate-linearity in the first argument.
-/

namespace Yamabe.MomentMap

open Complex Finset
open scoped ComplexConjugate
noncomputable section

/-- The trilinear A,B,C summand and the charged A,Sym²B,D± summand. -/
abbrev Weight := (Fin 2 × Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 3 × Fin 2)
abbrev CoefficientSpace := Weight → ℂ

/-- Three generators in each of A,B,C and one in D. -/
abbrev Axis := (Fin 3 × Fin 3) ⊕ Unit

/-- The complexified Lie algebra algebra in diagonal, raising and lowering coordinates. -/
abbrev LieCoordinates := Axis → ℂ

def diagonalCoefficient (T : LieCoordinates) (k : Fin 3) : ℂ := T (.inl (k, 0))
def raise (T : LieCoordinates) (k : Fin 3) : ℂ := T (.inl (k, 1))
def lower (T : LieCoordinates) (k : Fin 3) : ℂ := T (.inl (k, 2))
def circle (T : LieCoordinates) : ℂ := T (.inr ())

def sign (i : Fin 2) : ℂ := if i = 0 then 1 else -1

/-- Complexification of the Hermitian action on a defining doublet. -/
def doublet (T : LieCoordinates) (k : Fin 3) (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![diagonalCoefficient T k * u 0 + raise T k * u 1, lower T k * u 0 - diagonalCoefficient T k * u 1]

/-- The symmetric-square action in an orthonormal basis. -/
def triplet (T : LieCoordinates) (u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![2 * diagonalCoefficient T 1 * u 0 + Real.sqrt 2 * raise T 1 * u 1,
    Real.sqrt 2 * (lower T 1 * u 0 + raise T 1 * u 2),
    Real.sqrt 2 * lower T 1 * u 1 - 2 * diagonalCoefficient T 1 * u 2]

/-- Action on the direct sum, extended complex linearly in the generator. -/
def act (T : LieCoordinates) (v : CoefficientSpace) : CoefficientSpace
  | .inl (a, b, c) =>
      doublet T 0 (fun i => v (.inl (i, b, c))) a +
      doublet T 1 (fun i => v (.inl (a, i, c))) b +
      doublet T 2 (fun i => v (.inl (a, b, i))) c
  | .inr (a, s, d) =>
      doublet T 0 (fun i => v (.inr (i, s, d))) a +
      triplet T (fun i => v (.inr (a, i, d))) s +
      sign d * circle T * v (.inr (a, s, d))

/-- Tensor product quaternionic structure. On the charged summand it exchanges
the two characters and negates the middle symmetric-square basis vector. -/
def J (v : CoefficientSpace) : CoefficientSpace
  | .inl (a, b, c) => -sign a * sign b * sign c * conj (v (.inl (1 - a, 1 - b, 1 - c)))
  | .inr (a, s, d) =>
      -sign a * (if s = 1 then -1 else 1) * conj (v (.inr (1 - a, 2 - s, 1 - d)))

def pairing (v w : CoefficientSpace) : ℂ := ∑ i, conj (v i) * w i

def omega (v w : CoefficientSpace) : ℂ := pairing (J v) w

def normSq (v : CoefficientSpace) : ℝ := ∑ i, Complex.normSq (v i)

def direction (i : Axis) : LieCoordinates := fun k => if i = k then 1 else 0

/-- Orthonormal Hermitian generators, with axes ordered Z, X, Y. -/
def generator : Axis → LieCoordinates
  | .inl (k, h) =>
      let e := direction (.inl (k, 1))
      let f := direction (.inl (k, 2))
      ![direction (.inl (k, 0)), e + f, Complex.I • (f - e)] h
  | .inr _ => direction (.inr ())

def realMoment (v : CoefficientSpace) (i : Axis) : ℝ := (pairing v (act (generator i) v)).re

def complexMoment (v : CoefficientSpace) (i : Axis) : ℂ := conj (I * omega v (act (generator i) v))

def momentSq (v : CoefficientSpace) : ℝ :=
    ∑ i, ((realMoment v i) ^ 2 + Complex.normSq (complexMoment v i))

/-- Six occupied weights on the regular equality orbit in an adapted frame. -/
def regular (f g u s l t : ℂ) : CoefficientSpace
  | .inl (a, b, c) => if a = 0 ∧ b = 1 ∧ c = 0 then f
      else if a = 0 ∧ b = 0 ∧ c = 1 then g else 0
  | .inr (a, b, d) => if a = 0 ∧ b = 1 then (if d = 0 then u else l)
      else if a = 1 ∧ b = 0 then (if d = 0 then s else t) else 0

theorem J_square (v : CoefficientSpace) : J (J v) = -v := by
  funext i
  rcases i with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [J, sign]

theorem regular_norm (f g u s l t : ℂ) :
    normSq (regular f g u s l t) =
      f.normSq + g.normSq + u.normSq + s.normSq + l.normSq + t.normSq := by
  simp [normSq, regular, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

/-- All off-diagonal real moment components vanish in this support. -/
theorem regular_pairing (f g u s l t : ℂ) (T : LieCoordinates) :
    pairing (regular f g u s l t) (act T (regular f g u s l t)) =
      diagonalCoefficient T 0 * (f.normSq + g.normSq + u.normSq + l.normSq - s.normSq - t.normSq : ℝ) +
      diagonalCoefficient T 1 * (-f.normSq + g.normSq + 2 * s.normSq + 2 * t.normSq : ℝ) +
      diagonalCoefficient T 2 * (f.normSq - g.normSq : ℝ) +
      circle T * (u.normSq + s.normSq - l.normSq - t.normSq : ℝ) := by
  simp [pairing, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ,
    act, doublet, triplet, regular, sign, ← Complex.mul_conj]
  ring

/-- The complete complex moment reduces to two bilinear residuals. -/
theorem regular_omega (f g u s l t : ℂ) (T : LieCoordinates) :
    omega (regular f g u s l t) (act T (regular f g u s l t)) =
      -2 * (lower T 0 * (f * g + u * l) + Real.sqrt 2 * lower T 1 * (u * t + l * s)) := by
  simp [omega, pairing, J, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ,
    act, doublet, triplet, regular, sign]
  ring

/-- The moment value at a unit calibrated spinor in an adapted weight basis. -/
def calibrated (v : CoefficientSpace) : Prop :=
  normSq v = 1 ∧ (∀ i, realMoment v i = if i = .inl (1, 0) then 1 else 0) ∧ ∀ i, complexMoment v i = 0

theorem generator_diag (i : Axis) : diagonalCoefficient (generator i) 1 = if i = .inl
    (1, 0) then 1 else 0 := by
  rcases i with ⟨k, h⟩ | ⟨⟩
  · fin_cases h <;> simp [diagonalCoefficient, generator, direction]
  · simp [diagonalCoefficient, generator, direction]

theorem n_eq_zero (v : CoefficientSpace) (i : Axis) : complexMoment v i = 0 ↔ omega v
    (act (generator i) v) = 0 := by
  simp [complexMoment]

/-- The equations on the six-weight support fix every modulus and the last
two phases. No nonzero-coordinate hypothesis is required. -/
theorem regular_iff (f g u s l t : ℂ) :
    calibrated (regular f g u s l t) ↔
      f * g + u * l = 0 ∧ u * t + l * s = 0 ∧
      f.normSq = 1/8 ∧ g.normSq = 1/8 ∧ u.normSq = 1/8 ∧
      s.normSq = 1/4 ∧ l.normSq = 1/8 ∧ t.normSq = 1/4 := by
  constructor
  · rintro ⟨hv, hm, hn⟩
    have hA := hm (.inl (0, 0))
    have hC := hm (.inl (2, 0))
    have hD := hm (.inr ())
    simp [realMoment, regular_pairing, diagonalCoefficient, circle, generator, direction] at hA hC hD
    rw [regular_norm] at hv
    have hfg := (n_eq_zero _ _).mp (hn (.inl (0, 1)))
    have hut := (n_eq_zero _ _).mp (hn (.inl (1, 1)))
    have hr : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
    simp [regular_omega, lower, generator, direction, hr] at hfg hut
    refine ⟨hfg, hut, ?_⟩
    have hprod := congrArg Complex.normSq (eq_neg_of_add_eq_zero_left hfg)
    have hprod' := congrArg Complex.normSq (eq_neg_of_add_eq_zero_left hut)
    simp only [Complex.normSq_neg, map_mul] at hprod hprod'
    have hU : u.normSq = l.normSq := by
      have heq : (u.normSq - l.normSq) * (u.normSq + s.normSq) = 0 := by
        calc
          _ = u.normSq * (u.normSq + s.normSq - l.normSq - t.normSq) +
              (u.normSq * t.normSq - l.normSq * s.normSq) := by ring
          _ = 0 := by rw [hD, hprod']; ring
      rcases mul_eq_zero.mp heq with h | h
      · exact sub_eq_zero.mp h
      · linarith only [h, hD, normSq_nonneg u, normSq_nonneg l, normSq_nonneg s, normSq_nonneg t]
    have hF : f.normSq = u.normSq := by
      rw [← sub_eq_zero.mp hC, ← hU] at hprod
      nlinarith only [hprod, normSq_nonneg f, normSq_nonneg u]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hv, hA, hC, hD, hU, hF]
  · rintro ⟨hfg, hut, hf, hg, hu, hs, hl, ht⟩
    refine ⟨?_, ?_, fun i => (n_eq_zero _ _).2 ?_⟩
    · rw [regular_norm, hf, hg, hu, hs, hl, ht]
      norm_num
    · intro i
      rw [realMoment, regular_pairing, hf, hg, hu, hs, hl, ht, generator_diag]
      split_ifs <;> norm_num
    · rw [regular_omega, hfg, hut]
      ring

/-- The regular representative in the companion paper. -/
def kappa : ℂ := (Real.sqrt 2 : ℂ) / 4

def referenceVector : CoefficientSpace := regular kappa kappa kappa (1/2) (-kappa) (1/2)

theorem kappa_normSq : kappa.normSq = 1/8 := by
  simp [kappa, Complex.normSq_apply]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem calibrated_star : calibrated referenceVector := by
  rw [referenceVector, regular_iff, Complex.normSq_neg, kappa_normSq]
  norm_num [Complex.normSq_apply]

end
end Yamabe.MomentMap

end

end OAI
