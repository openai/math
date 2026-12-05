module
public import OAI.Yamabe.MomentMap.Calibration
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

namespace OAI

/-!
Equality in the sharp moment inequality reduces to three possible supports for the spinor. The
proof splits its coordinates into two matrices and four triplets and analyzes the constraints
using cross products.
-/

@[expose] public noncomputable section
namespace Yamabe.Monopole.Orbit

open Yamabe.MomentMap
open Yamabe.MomentMap.Stabilizer
open Yamabe.MomentMap.Calibration
open scoped ComplexConjugate

/-!
Three-dimensional linear algebra for symmetric-square coordinates.
The bilinear pairing has matrix with antidiagonal entries `+1, -1, +1`.
The cross product uses the same pairing.
-/

section

abbrev S := Fin 3 → ℂ

def sym (x y : S) : ℂ := x 0 * y 2 - x 1 * y 1 + x 2 * y 0

def cross (x y : S) : S := ![
  x 0 * y 1 - x 1 * y 0,
  x 0 * y 2 - x 2 * y 0,
  x 1 * y 2 - x 2 * y 1
]

def sqS (x : S) : ℝ := (x 0).normSq + (x 1).normSq + (x 2).normSq

def high (x : S) : Prop := x 1 = 0 ∧ x 2 = 0

theorem sqS_nonneg (x : S) : 0 ≤ sqS x :=
  add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)

theorem cross_triple (x y z : S) :
    cross (cross x y) z = sym x z • y - sym y z • x := by
  funext i
  fin_cases i <;> simp [cross, sym] <;> ring

theorem sym_comm (x y : S) : sym x y = sym y x := by unfold sym; ring

theorem sym_smul_left (a : ℂ) (x y : S) : sym (a • x) y = a * sym x y := by
  simp [sym]
  ring

theorem cross_orth_left (x y : S) : sym (cross x y) x = 0 := by
  simp [sym, cross]
  ring

theorem cross_orth_right (x y : S) : sym (cross x y) y = 0 := by
  simp [sym, cross]
  ring

theorem cross_zero_left (x : S) : cross 0 x = 0 := by funext i; fin_cases i <;> simp [cross]

theorem sym_nondeg {x : S} (hx : x ≠ 0) : ∃ y, sym x y ≠ 0 := by
  by_contra! h
  have h0 := h ![0, 0, 1]
  have h1 := h ![0, -1, 0]
  have h2 := h ![1, 0, 0]
  simp [sym] at h0 h1 h2
  exact hx (by funext i; fin_cases i <;> simp [h0, h1, h2])

theorem dependent {x y : S} (hx : x ≠ 0) (h : cross x y = 0) : ∃ a : ℂ, y = a • x := by
  obtain ⟨z, hz⟩ := sym_nondeg hx
  have ht := cross_triple x y z
  rw [h, cross_zero_left] at ht
  refine ⟨(sym x z)⁻¹ * sym y z, ?_⟩
  rw [mul_smul, ← sub_eq_zero.mp ht.symm, inv_smul_smul₀ hz]

theorem rank_alternative {x u y v : S}
    (hxy : sym x y = 0) (hxv : sym x v = 0) (huy : sym u y = 0) (huv : sym u v = 0) :
    cross x u = 0 ∨ cross y v = 0 := by
  by_cases h : cross x u = 0
  · exact .inl h
  obtain ⟨a, rfl⟩ := dependent (y := y) h (by rw [cross_triple, hxy, huy]; simp)
  obtain ⟨b, rfl⟩ := dependent (y := v) h (by rw [cross_triple, hxv, huv]; simp)
  right
  generalize cross x u = z
  funext i
  fin_cases i <;> simp [cross] <;> ring

theorem isotropicA {x u y v : S}
    (hxy : sym x y ≠ 0) (hxv : sym x v = 0)
    (huy : sym u y = 0) (huv : sym u v = 0) (hu : u ≠ 0)
    (hc : cross x v = cross u y) : sym v v = 0 ∧ sym y v = 0 := by
  have ht := congrArg (fun z => cross z v) hc
  rw [cross_triple, cross_triple, hxv, huv, zero_smul, zero_smul, sub_right_inj] at ht
  have he := congrArg (fun z => sym z y) ht
  rw [sym_smul_left, sym_smul_left, huy, mul_zero] at he
  have h0 := (mul_eq_zero.mp he).resolve_right hxy
  rw [h0, zero_smul] at ht
  exact ⟨h0, (smul_eq_zero.mp ht.symm).resolve_right hu⟩

theorem high_perp {x v : S} (hv : high v) (h0 : v ≠ 0) (hx : sym x v = 0) :
    x 2 = 0 := by
  have hn : v 0 ≠ 0 := fun h => h0 (by funext i; fin_cases i <;> simp [h, hv.1, hv.2])
  simpa [sym, hv.1, hv.2, hn] using hx

theorem isotropicB {x v : S} (hx : x ≠ 0) (hxv : sym x v = 0) (hc : cross x v = 0) :
    sym v v = 0 := by
  obtain ⟨a, rfl⟩ := dependent hx hc
  rw [sym_smul_left, hxv, mul_zero]

theorem highB {x v : S} (hxv : sym x v = 0)
    (hc : high (cross x v)) (h0 : cross x v ≠ 0) :
    x 2 = 0 ∧ v 2 = 0 ∧ (high x ∨ high v) := by
  have hx := high_perp hc h0 (by rw [sym_comm]; exact cross_orth_left x v)
  have hv := high_perp hc h0 (by rw [sym_comm]; exact cross_orth_right x v)
  refine ⟨hx, hv, ?_⟩
  simpa [high, hx, hv] using (show x 1 = 0 ∨ v 1 = 0 by simpa [sym, hx, hv] using hxv)

theorem sqS_eq_zero {x : S} : sqS x = 0 ↔ x = 0 := by
  rw [sqS, add_eq_zero_iff_of_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (Complex.normSq_nonneg _), add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)]
  simp only [Complex.normSq_eq_zero]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    funext i; fin_cases i <;> simp [h0, h1, h2]
  · rintro rfl; simp

end

/-! Weight coordinates, and expansion of the moment coefficients. -/

section

def P (z : CoefficientSpace) (a b : Fin 2) := z (.inl (a, b, 0))
def Q (z : CoefficientSpace) (a b : Fin 2) := z (.inl (a, b, 1))

def x (z : CoefficientSpace) : S := fun i => z (.inr (0, i, 0))
def u (z : CoefficientSpace) : S := fun i => z (.inr (1, i, 0))
def y (z : CoefficientSpace) : S := fun i => z (.inr (0, i, 1))
def v (z : CoefficientSpace) : S := fun i => z (.inr (1, i, 1))

def triA (z : CoefficientSpace) (a b c : Fin 2) := z (.inl (a, b, c))
def triB (z : CoefficientSpace) (b a c : Fin 2) := z (.inl (a, b, c))

def det (p : Fin 2 → Fin 2 → ℂ) := p 0 0 * p 1 1 - p 0 1 * p 1 0

def mixed (p q : Fin 2 → Fin 2 → ℂ) :=
  p 0 0 * q 1 1 - p 0 1 * q 1 0 - p 1 0 * q 0 1 + p 1 1 * q 0 0

def wedge (z : CoefficientSpace) := cross (x z) (v z) - cross (u z) (y z)

set_option maxHeartbeats 4000000 in
theorem omega_expansion (z : CoefficientSpace) (T : LieCoordinates) :
    omega z (act T z) = 2 * (
      lower T 0 * (det (triA z 0) + sym (x z) (y z)) -
      raise T 0 * (det (triA z 1) + sym (u z) (v z)) -
      diagonalCoefficient T 0 * (mixed (triA z 0) (triA z 1) + sym (x z) (v z) + sym (u z) (y z)) +
      circle T * (sym (u z) (y z) - sym (x z) (v z)) +
      lower T 1 * (det (triB z 0) + Real.sqrt 2 * wedge z 0) -
      raise T 1 * (det (triB z 1) + Real.sqrt 2 * wedge z 2) -
      diagonalCoefficient T 1 * (mixed (triB z 0) (triB z 1) + 2 * wedge z 1) +
      lower T 2 * det (P z) - raise T 2 * det (Q z) - diagonalCoefficient T 2 * mixed (P z) (Q z)) := by
  simp [omega, pairing, act, J, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_three, Fin.sum_univ_two,
    sign, doublet, triplet, P, Q, triA, triB, det, mixed, sym, wedge, cross, x, u, y, v]
  ring

def sqP (p : Fin 2 → Fin 2 → ℂ) :=
  (p 0 0).normSq + (p 0 1).normSq + (p 1 0).normSq + (p 1 1).normSq

def gap (s : S) := 2 * ((s 0).normSq - (s 2).normSq)

theorem norm_expansion (z : CoefficientSpace) :
    normSq z = sqP (P z) + sqP (Q z) + sqS (x z) + sqS (u z) + sqS (y z) + sqS (v z) := by
  simp [normSq, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_three, Fin.sum_univ_two, sqP, sqS, P, Q, x, u, y, v]
  ring

private theorem realPart {z : ℂ} {a : ℝ} (h : z = a) : z.re = a := by rw [h, Complex.ofReal_re]

local macro "coordinates" : tactic =>
  `(tactic| (simp [pairing, act, doublet, triplet, sign, generator, direction, diagonalCoefficient, raise, lower, circle,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      sqP, sqS, gap, triA, triB, P, Q, x, u, y, v, ← Complex.mul_conj]; ring))

theorem mA (z : CoefficientSpace) : realMoment z (.inl (0, 0)) =
    sqP (triA z 0) - sqP (triA z 1) + sqS (x z) - sqS (u z) + sqS (y z) - sqS (v z) := by
  apply realPart; coordinates

theorem mD (z : CoefficientSpace) : realMoment z (.inr ()) =
    sqS (x z) + sqS (u z) - sqS (y z) - sqS (v z) := by
  apply realPart; coordinates

theorem mC (z : CoefficientSpace) : realMoment z (.inl (2, 0)) = sqP (P z) - sqP (Q z) := by
  apply realPart; coordinates

theorem mB (z : CoefficientSpace) : realMoment z (.inl (1, 0)) =
    sqP (triB z 0) - sqP (triB z 1) + gap (x z) + gap (u z) + gap (y z) + gap (v z) := by
  apply realPart; coordinates

theorem pairingC (z : CoefficientSpace) : pairing z (act (direction (.inl (2, 2))) z) =
    conj (Q z 0 0) * P z 0 0 + conj (Q z 0 1) * P z 0 1 +
    conj (Q z 1 0) * P z 1 0 + conj (Q z 1 1) * P z 1 1 := by
  coordinates

end

/-! Rotating a dependent pair of triplets, and rotating an isotropic line to highest weight. -/

section

private theorem unit_ratio (c : ℂ) : ∃ g : SpecialUnitaryRotation, g.b = g.a * c := by
  have hp : 0 < 1 + c.normSq := add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)
  set a := Real.sqrt (1 + c.normSq)⁻¹
  refine ⟨⟨a, a * c, ?_⟩, rfl⟩
  rw [map_mul, Complex.normSq_ofReal, ← sq, ← mul_one_add, Real.sq_sqrt (by positivity)]
  exact inv_mul_cancel₀ hp.ne'

theorem zeroLow (p q : ℂ) : ∃ g : SpecialUnitaryRotation, -conj g.b * p + g.a * q = 0 := by
  by_cases h : p = 0
  · exact ⟨⟨0, 1, by norm_num⟩, by simp [h]⟩
  obtain ⟨g, hg⟩ := unit_ratio (conj (q / p))
  refine ⟨g, ?_⟩
  rw [hg, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, neg_mul, mul_assoc, div_mul_cancel₀ _ h]
  simp

theorem zeroHigh (p q : ℂ) : ∃ g : SpecialUnitaryRotation, g.a * p + g.b * q = 0 := by
  by_cases h : q = 0
  · exact ⟨⟨0, 1, by norm_num⟩, by simp [h]⟩
  obtain ⟨g, hg⟩ := unit_ratio (-p / q)
  refine ⟨g, ?_⟩
  rw [hg, mul_assoc, div_mul_cancel₀ _ h]
  simp

theorem zeroLowS {x u : S} (hc : cross x u = 0) :
    ∃ g : SpecialUnitaryRotation, ∀ i, -conj g.b * x i + g.a * u i = 0 := by
  by_cases h : x = 0
  · exact ⟨⟨0, 1, by norm_num⟩, by simp [h]⟩
  obtain ⟨a, rfl⟩ := dependent h hc
  obtain ⟨g, hg⟩ := zeroLow 1 a
  refine ⟨g, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination (x i)*hg

theorem zeroHighS {x u : S} (hc : cross x u = 0) :
    ∃ g : SpecialUnitaryRotation, ∀ i, g.a * x i + g.b * u i = 0 := by
  by_cases h : x = 0
  · exact ⟨⟨1, 0, by norm_num⟩, by simp [h]⟩
  obtain ⟨a, rfl⟩ := dependent h hc
  obtain ⟨g, hg⟩ := zeroHigh 1 a
  refine ⟨g, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination (x i)*hg

theorem isotropicHigh {x : S} (hs : sym x x = 0) : ∃ g : SpecialUnitaryRotation, high
    (spin3 g x) := by
  unfold sym at hs
  by_cases h : x 0 = 0
  · simp [h] at hs
    exact ⟨⟨0, 1, by norm_num⟩, by simp [high, spin3, h, hs]⟩
  set r := (Real.sqrt 2 : ℂ)
  have hr : r ≠ 0 := by unfold r; exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have hr2 : r^2 = 2 := sqrt2_sq
  set t := x 1 / (r*x 0)
  have hx : x 1 = r*t*x 0 := by linear_combination - div_mul_cancel₀ (x 1) (mul_ne_zero hr h)
  rw [hx] at hs
  have hz : x 2 = t^2*x 0 := by
    apply mul_left_cancel₀ h
    linear_combination hs/2 + (t*x 0)^2/2 * hr2
  obtain ⟨g, hg⟩ := zeroLow 1 t
  have hb : conj g.b = g.a * t := by linear_combination -hg
  refine ⟨g, ?_, ?_⟩
  · simp [spin3, hx, hz, hb]
    ring
  · simp [spin3, hx, hz, hb]
    linear_combination -(g.a*t)^2 * x 0 * hr2

end

/-! Canonical trilinear shape from the vanishing C-moments. -/

section

/-- Each canonical shape has only three possibly occupied trilinear coordinates:
a in (+, -, +), b in (-, +, +), c in (+, +, -), with `a*b=0`. -/
abbrev a (z : CoefficientSpace) := P z 0 1
abbrev b (z : CoefficientSpace) := P z 1 0
abbrev c (z : CoefficientSpace) := Q z 0 0

structure CoordinateNormalForm (z : CoefficientSpace) : Prop where
  constrained : constrained z
  p00 : P z 0 0 = 0
  p11 : P z 1 1 = 0
  q01 : Q z 0 1 = 0
  q10 : Q z 1 0 = 0
  q11 : Q z 1 1 = 0
  or_eq : a z = 0 ∨ b z = 0
  sq : (c z).normSq = (a z).normSq + (b z).normSq

private theorem detQ {z : CoefficientSpace} (hz : constrained z) : det (Q z) = 0 := by
  simpa [omega_expansion, diagonalCoefficient, raise, lower, circle, direction] using
    omega_constrained hz (direction (.inl (2, 1)))

private theorem sqP_zero {p : Fin 2 → Fin 2 → ℂ} (h : sqP p = 0) : ∀ i j, p i j = 0 := by
  simp (disch := repeat' first | apply Complex.normSq_nonneg | apply add_nonneg) [sqP, add_eq_zero_iff_of_nonneg] at h
  intro i j
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  fin_cases i <;> fin_cases j <;> assumption

private theorem shape_of_Q {z : CoefficientSpace} (hz : constrained z)
    (h₁ : Q z 0 1 = 0) (h₂ : Q z 1 0 = 0) (h₃ : Q z 1 1 = 0) : CoordinateNormalForm z := by
  have hm := hz.1 (.inl (2, 0)) (by simp [isB])
  rw [mC, sub_eq_zero] at hm
  have h : P z 0 0 = 0 ∧ P z 1 1 = 0 := by
    by_cases h : Q z 0 0 = 0
    · have := sqP_zero (hm.trans (by simp [sqP, h₁, h₂, h₃, h]))
      exact ⟨this _ _, this _ _⟩
    constructor
    · simpa [value, pairingC, h₁, h₂, h₃, h] using value_vanish hz (.inl (2, 2)) (by simp [isB])
    · simpa [omega_expansion, diagonalCoefficient, raise, lower, circle, direction, mixed, h₁, h₂, h₃, h] using
        omega_constrained hz (direction (.inl (2, 0)))
  refine ⟨hz, h.1, h.2, h₁, h₂, h₃, ?_, ?_⟩
  · simpa [omega_expansion, diagonalCoefficient, raise, lower, circle, direction, det, h.1] using
      omega_constrained hz (direction (.inl (2, 2)))
  · simpa [sqP, h₁, h₂, h₃, h.1, h.2] using hm.symm

/-- Any nonempty turn-closed family of constrained spinors. -/
structure RotationInvariantFamily where
  mem : CoefficientSpace → Prop
  exists_mem : ∃ z, mem z
  closure : ∀ k g {z}, mem z → mem (turn k g z)
  constrained : ∀ {z}, mem z → constrained z

theorem RotationInvariantFamily.exists_shape (F : RotationInvariantFamily) :
    ∃ z, F.mem z ∧ CoordinateNormalForm z := by
  obtain ⟨z, hz⟩ := F.exists_mem
  obtain ⟨g, hg⟩ := zeroLow (Q z 0 0) (Q z 1 0)
  change Q (turn 0 g z) 1 0 = 0 at hg
  replace hz := F.closure 0 g hz
  generalize turn 0 g z = z₁ at hg hz
  obtain ⟨w, hw, h1, h2⟩ : ∃ w, F.mem w ∧ Q w 1 0 = 0 ∧ Q w 1 1 = 0 := by
    have hd := detQ (F.constrained hz)
    simp [det, hg] at hd
    rcases hd with h | h
    · obtain ⟨r, hr⟩ := zeroLow (Q z₁ 0 1) (Q z₁ 1 1)
      refine ⟨_, F.closure 0 r hz, ?_, hr⟩
      simp [Q, turn, spin2] at *; simp [h, hg]
    exact ⟨_, hz, hg, h⟩
  obtain ⟨r, hr⟩ := zeroLow (Q w 0 0) (Q w 0 1)
  have h := F.closure 1 r hw
  unfold Q at h1 h2
  exact ⟨_, h, shape_of_Q (F.constrained h) hr (by simp [Q, turn, spin2, h1, h2])
    (by simp [Q, turn, spin2, h1, h2])⟩

/-- In ruling A (`b=0`), a B turn can be compensated by a C turn. -/
theorem CoordinateNormalForm.turnB {z : CoefficientSpace} (s : CoordinateNormalForm z)
    (g : SpecialUnitaryRotation) (hb : b z = 0) :
    ∃ h, CoordinateNormalForm (turn 2 h (turn 1 g z)) ∧ b (turn 2 h (turn 1 g z)) = 0 := by
  obtain ⟨h, hh⟩ := zeroLow (P (turn 1 g z) 0 1) (Q (turn 1 g z) 0 1)
  have hz : ∀ i j : Fin 2, z (.inl (1, i, j)) = 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    exact hb
    exact s.q10
    exact s.p11
    exact s.q11
  have hc := constrained_turn 2 h (constrained_turn 1 g s.constrained)
  refine ⟨h, shape_of_Q hc hh ?_ ?_, ?_⟩ <;> simp [b, P, Q, turn, spin2, hz]

/-- In ruling B (`a=0`), an A turn can be compensated by a C turn. -/
theorem CoordinateNormalForm.turnA {z : CoefficientSpace} (s : CoordinateNormalForm z)
    (g : SpecialUnitaryRotation) (ha : a z = 0) :
    ∃ h, CoordinateNormalForm (turn 2 h (turn 0 g z)) ∧ a (turn 2 h (turn 0 g z)) = 0 := by
  obtain ⟨h, hh⟩ := zeroLow (P (turn 0 g z) 1 0) (Q (turn 0 g z) 1 0)
  have hz : ∀ i j : Fin 2, z (.inl (i, 1, j)) = 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    exact ha
    exact s.q01
    exact s.p11
    exact s.q11
  have hc := constrained_turn 2 h (constrained_turn 0 g s.constrained)
  refine ⟨h, shape_of_Q hc ?_ hh ?_, ?_⟩ <;> simp [a, P, Q, turn, spin2, hz]

def triZero (z : CoefficientSpace) : Prop := ∀ i j k : Fin 2, z (.inl (i, j, k)) = 0

theorem triZero_turn {z : CoefficientSpace} {k : Fin 3} {g : SpecialUnitaryRotation} :
    triZero (turn k g z) ↔ triZero z := by
  have h {w : CoefficientSpace} {k : Fin 3} {g : SpecialUnitaryRotation} (hw : triZero w) : triZero (turn k g w) := by
    have h₂ : ∀ i : Fin 2, ![(0:ℂ), 0] i = 0 := by intro i; fin_cases i <;> rfl
    intro i j l
    unfold triZero at hw
    simp [turn, spin2, hw, h₂]
  refine ⟨fun ht => ?_, h⟩
  rw [← turn_inv k g z]
  exact h ht

theorem CoordinateNormalForm.c_ne {z : CoefficientSpace} (s : CoordinateNormalForm z)
    (ha : a z ≠ 0 ∨ b z ≠ 0) : c z ≠ 0 := by
  intro hc
  have h := s.sq.symm
  rw [hc, map_zero, add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)] at h
  simp at h
  exact ha.elim (· h.1) (· h.2)

theorem CoordinateNormalForm.tri_zero {z : CoefficientSpace} (s : CoordinateNormalForm z)
    (ha : a z = 0) (hb : b z = 0) : triZero z := by
  have hc := s.sq
  simp [ha, hb] at hc
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k
  exact s.p00
  exact hc
  exact ha
  exact s.q01
  exact hb
  exact s.q10
  exact s.p11
  exact s.q11

end

/-! The remaining moments in canonical trilinear shape. -/

section

variable {z : CoefficientSpace}

private theorem ta0 (i j : Fin 2) : triA z i j 0 = P z i j := rfl
private theorem ta1 (i j : Fin 2) : triA z i j 1 = Q z i j := rfl
private theorem tb0 (i j : Fin 2) : triB z j i 0 = P z i j := rfl
private theorem tb1 (i j : Fin 2) : triB z j i 1 = Q z i j := rfl

private theorem CoordinateNormalForm.mixA (s : CoordinateNormalForm z) : mixed (triA z 0)
    (triA z 1) = 0 := by
  simp [mixed, ta0, ta1, s.p11, s.q01, s.q10, s.q11]

namespace CoordinateNormalForm

theorem sym_xy (s : CoordinateNormalForm z) : sym (x z) (y z) = a z * c z := by
  have h := omega_constrained s.constrained (direction (.inl (0, 2)))
  simp [omega_expansion, diagonalCoefficient, raise, lower, circle, direction, det, ta0, ta1, s.p00] at h
  unfold a c
  linear_combination h

theorem sym_uv (s : CoordinateNormalForm z) : sym (u z) (v z) = 0 := by
  simpa [omega_expansion, diagonalCoefficient, raise, lower, circle, direction, det, ta1, s.q10, s.q11] using
    omega_constrained s.constrained (direction (.inl (0, 1)))

theorem sym_xv_uy (s : CoordinateNormalForm z) : sym (x z) (v z) = 0 ∧ sym (u z) (y z) = 0 := by
  have h := omega_constrained s.constrained (direction (.inl (0, 0)))
  have d := omega_constrained s.constrained (direction (.inr ()))
  simp [omega_expansion, diagonalCoefficient, raise, lower, circle, direction, s.mixA] at h d
  constructor
  · linear_combination (-h-d)/2
  · linear_combination (-h+d)/2

theorem wedge0 (s : CoordinateNormalForm z) : Real.sqrt 2 * wedge z 0 = b z * c z := by
  have h := omega_constrained s.constrained (direction (.inl (1, 2)))
  simp [omega_expansion, diagonalCoefficient, raise, lower, circle, direction, det, tb0, tb1, s.p00] at h
  unfold b c
  linear_combination h

private theorem root_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)

theorem wedge_high (s : CoordinateNormalForm z) : high (wedge z) := by
  constructor
  · simpa [omega_expansion, diagonalCoefficient, raise, lower, circle, direction, mixed, tb0, tb1,
      s.p11, s.q01, s.q10, s.q11] using omega_constrained s.constrained (direction (.inl (1, 0)))
  · simpa [omega_expansion, diagonalCoefficient, raise, lower, circle, direction, det, tb1, s.q01, s.q11, root_ne] using
      omega_constrained s.constrained (direction (.inl (1, 1)))

theorem wedge_zero (s : CoordinateNormalForm z) (hb : b z = 0) : wedge z = 0 := by
  have h := s.wedge0
  simp [hb] at h
  funext i
  fin_cases i
  exact h
  exact s.wedge_high.1
  exact s.wedge_high.2

theorem charges (s : CoordinateNormalForm z) :
    sqS (u z) = sqS (y z) + (a z).normSq ∧ sqS (v z) = sqS (x z) + (a z).normSq := by
  have h := s.constrained.1 (.inl (0, 0)) (by simp [isB])
  have d := s.constrained.1 (.inr ()) (by simp [isB])
  rw [mD] at d
  have w := s.sq
  unfold a b c at w
  simp [mA, sqP, ta0, ta1, s.p00, s.p11, s.q01, s.q10, s.q11, w] at h
  unfold a
  constructor <;> linarith only [h, d]

theorem norm (s : CoordinateNormalForm z) :
    normSq z = 2*((a z).normSq + (b z).normSq) +
      sqS (x z) + sqS (u z) + sqS (y z) + sqS (v z) := by
  have w := s.sq
  unfold a b c at w
  simp [norm_expansion, sqP, s.p00, s.p11, s.q01, s.q10, s.q11, w, a, b]
  ring

theorem B (s : CoordinateNormalForm z) : realMoment z (.inl (1, 0)) =
    2*(b z).normSq + gap (x z) + gap (u z) + gap (y z) + gap (v z) := by
  have w := s.sq
  unfold a b c at w
  simp [mB, sqP, tb0, tb1, s.p00, s.p11, s.q01, s.q10, s.q11, w, b]
  ring

end CoordinateNormalForm

end

/-! Rotation to normal forms. -/

section

structure NonzeroLeadingCoefficient (z : CoefficientSpace) : Prop extends CoordinateNormalForm z where
  a_ne : a z ≠ 0
  x_low : x z 2 = 0
  y_low : y z 2 = 0
  u_high : high (u z)
  v_high : high (v z)

structure ZeroLeadingCoefficient (z : CoefficientSpace) : Prop extends CoordinateNormalForm z where
  a_zero : a z = 0
  u_zero : u z = 0
  y_zero : y z = 0
  x_low : x z 2 = 0
  v_low : v z 2 = 0
  high_or : high (x z) ∨ high (v z)

namespace CoordinateNormalForm

variable {z : CoefficientSpace}

private theorem sym_xy_ne (s : CoordinateNormalForm z) (ha : a z ≠ 0) : sym (x z) (y z) ≠ 0 := by
  rw [s.sym_xy]
  exact mul_ne_zero ha (s.c_ne (.inl ha))

private theorem uv_ne (s : CoordinateNormalForm z) (ha : a z ≠ 0) : u z ≠ 0 ∧ v z ≠ 0 := by
  have h : 0 < (a z).normSq := Complex.normSq_pos.mpr ha
  unfold Ne
  rw [← sqS_eq_zero, ← sqS_eq_zero, s.charges.1, s.charges.2]
  exact ⟨(add_pos_of_nonneg_of_pos (sqS_nonneg _) h).ne', (add_pos_of_nonneg_of_pos (sqS_nonneg _) h).ne'⟩

private theorem isotropic (s : CoordinateNormalForm z) (ha : a z ≠ 0) :
    sym (v z) (v z) = 0 ∧ sym (y z) (v z) = 0 := by
  have hb := s.or_eq.resolve_left ha
  exact isotropicA (s.sym_xy_ne ha) s.sym_xv_uy.1 s.sym_xv_uy.2 s.sym_uv
    (s.uv_ne ha).1 (sub_eq_zero.mp (s.wedge_zero hb))

private theorem formA (s : CoordinateNormalForm z) (ha : a z ≠ 0) (hv : high (v z)) :
    NonzeroLeadingCoefficient z := by
  have hn := (s.uv_ne ha).2
  have hx := high_perp hv hn s.sym_xv_uy.1
  have hy := high_perp hv hn (s.isotropic ha).2
  have hu := high_perp hv hn s.sym_uv
  refine ⟨s, ha, hx, hy, ⟨?_, hu⟩, hv⟩
  have e := s.sym_xy_ne ha
  have h := s.sym_xv_uy.2
  simp [sym, hx, hy, hu] at e h
  exact h.resolve_right e.2

private theorem exists_formA (s : CoordinateNormalForm z) (ha : a z ≠ 0)
    (F : RotationInvariantFamily) (hz : F.mem z) :
    ∃ z', F.mem z' ∧ NonzeroLeadingCoefficient z' := by
  obtain ⟨g, hg⟩ := isotropicHigh (s.isotropic ha).1
  obtain ⟨h, t, hb⟩ := s.turnB g (s.or_eq.resolve_left ha)
  refine ⟨_, F.closure 2 h (F.closure 1 g hz), t.formA ?_ hg⟩
  intro hn
  have ht := t.tri_zero hn hb
  rw [triZero_turn, triZero_turn] at ht
  exact ha (ht 0 1 0)

private theorem uy_zero_iff (s : CoordinateNormalForm z) (ha : a z = 0) : u z = 0 ↔ y z = 0 := by
  rw [← sqS_eq_zero, s.charges.1, ha]
  simp [sqS_eq_zero]

private theorem reduce_B (s : CoordinateNormalForm z) (ha : a z = 0)
    (F : RotationInvariantFamily) (hz : F.mem z) :
    ∃ w, F.mem w ∧ CoordinateNormalForm w ∧ a w = 0 ∧ u w = 0 ∧ y w = 0 := by
  have hxy : sym (x z) (y z) = 0 := by rw [s.sym_xy, ha, zero_mul]
  rcases rank_alternative hxy s.sym_xv_uy.1 s.sym_xv_uy.2 s.sym_uv with h | h
  · obtain ⟨g, hg⟩ := zeroLowS h
    obtain ⟨r, t, ht⟩ := s.turnA g ha
    exact ⟨_, F.closure 2 r (F.closure 0 g hz), t, ht, funext hg,
      (t.uy_zero_iff ht).mp (funext hg)⟩
  · obtain ⟨g, hg⟩ := zeroHighS h
    obtain ⟨r, t, ht⟩ := s.turnA g ha
    exact ⟨_, F.closure 2 r (F.closure 0 g hz), t, ht,
      (t.uy_zero_iff ht).mpr (funext hg), funext hg⟩

private theorem xv_zero_iff (s : CoordinateNormalForm z) (ha : a z = 0) : v z = 0 ↔ x z = 0 := by
  rw [← sqS_eq_zero, s.charges.2, ha]
  simp [sqS_eq_zero]

private theorem isotropic_B (s : CoordinateNormalForm z) (ha : a z = 0) (hc : cross (x z) (v z) = 0) :
    sym (v z) (v z) = 0 := by
  by_cases hx : x z = 0
  · simp [sym, (s.xv_zero_iff ha).mpr hx]
  exact isotropicB hx s.sym_xv_uy.1 hc

private theorem spin_zero (g : SpecialUnitaryRotation) : spin3 g 0 = 0 := by
  funext i
  fin_cases i <;> simp [spin3]

private theorem formB (s : CoordinateNormalForm z) (ha : a z = 0) (hu : u z = 0) (hv : high (v z)) :
    ZeroLeadingCoefficient z := by
  refine ⟨s, ha, hu, (s.uy_zero_iff ha).mp hu, ?_, hv.2, .inr hv⟩
  by_cases h0 : v z = 0
  · rw [(s.xv_zero_iff ha).mp h0]
    rfl
  exact high_perp hv h0 s.sym_xv_uy.1

private theorem exists_formB (s₀ : CoordinateNormalForm z) (ha₀ : a z = 0)
    (F : RotationInvariantFamily) (hz : F.mem z) :
    ∃ z', F.mem z' ∧ ZeroLeadingCoefficient z' := by
  obtain ⟨w, hw, s, ha, hu, hy⟩ := s₀.reduce_B ha₀ F hz
  have hc : wedge w = cross (x w) (v w) := by rw [wedge, hu, cross_zero_left, sub_zero]
  by_cases h : wedge w = 0
  · have hb : b w = 0 := by
      by_contra hne
      have hp := s.wedge0
      simp [h, hne, s.c_ne (.inr hne)] at hp
    obtain ⟨g, hg⟩ := isotropicHigh (s.isotropic_B ha (hc.symm.trans h))
    obtain ⟨r, t, ht⟩ := s.turnB g hb
    refine ⟨_, F.closure 2 r (F.closure 1 g hw), t.formB ?_ ?_ hg⟩
    · exact triZero_turn.mpr (triZero_turn.mpr (s.tri_zero ha hb)) 0 1 0
    · change spin3 g (u w) = 0
      rw [hu, spin_zero]
  have hh := s.wedge_high
  rw [hc] at h hh
  obtain ⟨hx, hv, hor⟩ := highB s.sym_xv_uy.1 hh h
  exact ⟨w, hw, s, ha, hu, hy, hx, hv, hor⟩

end CoordinateNormalForm

theorem RotationInvariantFamily.normal (F : RotationInvariantFamily) : ∃ z, F.mem z ∧
    (NonzeroLeadingCoefficient z ∨ ZeroLeadingCoefficient z) := by
  obtain ⟨z, hz, s⟩ := F.exists_shape
  by_cases ha : a z = 0
  · obtain ⟨w, hw, t⟩ := s.exists_formB ha F hz
    exact ⟨w, hw, .inr t⟩
  · obtain ⟨w, hw, t⟩ := s.exists_formA ha F hz
    exact ⟨w, hw, .inl t⟩

end

/-! Sharp constrained B-moment inequality and equality support. -/

section

abbrev mz (z : CoefficientSpace) := realMoment z (.inl (1, 0))

variable {z : CoefficientSpace}

theorem NonzeroLeadingCoefficient.b_zero (s : NonzeroLeadingCoefficient z) : b z = 0 :=
    s.or_eq.resolve_left s.a_ne

private theorem gap_high {t : S} (h : high t) : gap t = 2*sqS t := by
  simp [sqS, gap, h.1, h.2]

theorem NonzeroLeadingCoefficient.defect (s : NonzeroLeadingCoefficient z) :
    mz z = normSq z + 2*((x z 0).normSq + (y z 0).normSq) := by
  obtain ⟨hu, hv⟩ := s.toCoordinateNormalForm.charges
  rw [mz, s.toCoordinateNormalForm.B, s.toCoordinateNormalForm.norm, s.b_zero, gap_high s.u_high, gap_high s.v_high, hu, hv]
  simp [gap, s.x_low, s.y_low]
  ring

theorem ZeroLeadingCoefficient.defect (s : ZeroLeadingCoefficient z) :
    (high (x z) → mz z = normSq z + 2*(v z 0).normSq) ∧
    (high (v z) → mz z = normSq z + 2*(x z 0).normSq) := by
  have hv := s.toCoordinateNormalForm.charges.2
  simp [s.a_zero] at hv
  have gs : gap 0 = 0 := by simp [gap]
  have ss : sqS 0 = 0 := by simp [sqS]
  rw [mz, s.toCoordinateNormalForm.B, s.toCoordinateNormalForm.norm, s.a_zero, s.u_zero, s.y_zero, gs, ss]
  constructor <;> intro h <;> rw [gap_high h, hv]
  · simp [gap, s.v_low]; ring
  · simp [gap, s.x_low]; ring

theorem normal_ineq (s : NonzeroLeadingCoefficient z ∨ ZeroLeadingCoefficient z) :
    normSq z ≤ mz z := by
  rcases s with s|s
  · rw [s.defect]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
  rcases s.high_or with h|h
  · rw [s.defect.1 h]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
  · rw [s.defect.2 h]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))

private theorem bnorm (z : CoefficientSpace) : mz z ^ 2 ≤ bNormSq z := by
  rw [bNormSq, Fin.sum_univ_three]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

theorem calibrated_of (hc : constrained z) (hn : normSq z = 1)
    (hb : bNormSq z = 1) (hm : 1 ≤ mz z) : calibrated z := by
  refine ⟨hn, ?_, hc.2⟩
  have he : realMoment z (.inl (1, 0)) = 1 := by
    have w := bnorm z
    rw [hb] at w
    change mz z = 1
    nlinarith
  rw [bNormSq, Fin.sum_univ_three, he, one_pow, add_assoc, add_eq_left, add_eq_zero_iff_of_nonneg
    (sq_nonneg _) (sq_nonneg _)] at hb
  simp at hb
  intro i
  by_cases hi : isB i
  · rcases hi with ⟨k, rfl⟩
    fin_cases k <;> simp [he, hb.1, hb.2]
  · have : i ≠ .inl (1, 0) := fun h => hi ⟨0, h⟩
    rw [ite_eq_right this]
    exact hc.1 i hi

inductive RotationEquivalent (z : CoefficientSpace) : CoefficientSpace → Prop where
  | refl : RotationEquivalent z z
  | step {w} : RotationEquivalent z w → (k : Fin 3) → (g : SpecialUnitaryRotation) → RotationEquivalent z (turn k g w)

variable {w : CoefficientSpace}

theorem RotationEquivalent.norm (h : RotationEquivalent z w) : normSq w = normSq z := by
  induction h with
  | refl => rfl
  | step _ _ _ ih => rw [normSq_turn, ih]

theorem RotationEquivalent.moments (h : RotationEquivalent z w) (hz : constrained z) :
    constrained w ∧ bNormSq w = bNormSq z := by
  induction h with
  | refl => exact ⟨hz, rfl⟩
  | step _ _ _ ih =>
    exact ⟨constrained_turn _ _ ih.1, (bNormSq_turn _ _ ih.1).trans ih.2⟩

theorem reach_normal (hz : constrained z) : ∃ w, RotationEquivalent z w ∧
    (NonzeroLeadingCoefficient w ∨ ZeroLeadingCoefficient w) :=
  RotationInvariantFamily.normal {
    mem := RotationEquivalent z
    exists_mem := ⟨z, .refl⟩
    closure := fun k g _ h => h.step k g
    constrained := fun h => (h.moments hz).1
  }

/-- Sharp inequality for the moment map. -/
theorem sharp (hz : constrained z) : normSq z ^ 2 ≤ bNormSq z := by
  obtain ⟨w, h, t⟩ := reach_normal hz
  rw [← h.norm, ← (h.moments hz).2]
  exact le_trans (pow_le_pow_left₀ (normSq_nonneg w) (normal_ineq t) _) (bnorm w)

/-- `k` selects whether the +, + slot carries positive or negative D weight. -/
def singular (k : Fin 2) (f g h l : ℂ) : CoefficientSpace
 | .inl (a, b, c) => if b=0 ∧ a=0 ∧ c=1 then f else if b=0 ∧ a=1 ∧ c=0 then g else 0
 | .inr (a, b, d) =>
   if d=k then (if a=0 ∧ b=0 then h else 0)
   else (if a=1 ∧ b=1 then l else 0)

theorem NonzeroLeadingCoefficient.regular_support (s : NonzeroLeadingCoefficient z)
    (h : mz z = normSq z) :
    z = regular (a z) (c z) (x z 1) (u z 0) (y z 1) (v z 0) := by
  rw [s.defect, add_eq_left] at h
  replace h := (mul_eq_zero.mp h).resolve_left (by norm_num)
  rw [add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)] at h
  simp at h
  funext i
  rcases i with ⟨a, b, c⟩|⟨a, b, d⟩
  · fin_cases a <;> fin_cases b <;> fin_cases c
    exact s.p00
    rfl
    rfl
    exact s.q01
    exact s.b_zero
    exact s.q10
    exact s.p11
    exact s.q11
  · fin_cases a <;> fin_cases b <;> fin_cases d
    exact h.1
    exact h.2
    rfl
    rfl
    exact s.x_low
    exact s.y_low
    rfl
    rfl
    exact s.u_high.1
    exact s.v_high.1
    exact s.u_high.2
    exact s.v_high.2

private theorem support_plus (s : ZeroLeadingCoefficient z) (h : mz z = normSq z) (hx : high (x z)) :
    z = singular 0 (c z) (b z) (x z 0) (v z 1) := by
  rw [s.defect.1 hx, add_eq_left] at h
  simp at h
  funext i
  rcases i with ⟨a, b, c⟩|⟨a, b, d⟩
  · fin_cases a <;> fin_cases b <;> fin_cases c
    exact s.p00
    rfl
    exact s.a_zero
    exact s.q01
    rfl
    exact s.q10
    exact s.p11
    exact s.q11
  · fin_cases a <;> fin_cases b <;> fin_cases d
    rfl
    exact congrFun s.y_zero 0
    exact hx.1
    exact congrFun s.y_zero 1
    exact hx.2
    exact congrFun s.y_zero 2
    exact congrFun s.u_zero 0
    exact h
    exact congrFun s.u_zero 1
    rfl
    exact congrFun s.u_zero 2
    exact s.v_low

private def flip : SpecialUnitaryRotation := ⟨0, 1, by norm_num⟩

private theorem support_minus (s : ZeroLeadingCoefficient z) (h : mz z = normSq z) (hv : high (v z)) :
    turn 2 flip (turn 0 flip z) = singular 1 (-b z) (-c z) (v z 0) (-x z 1) := by
  rw [s.defect.2 hv, add_eq_left] at h
  simp at h
  have e := s.toCoordinateNormalForm
  rcases e with ⟨_, p00, p11, q01, q10, q11, _⟩
  have a0 := s.a_zero
  have x₂ := s.x_low
  have u0 : ∀ i, u z i = 0 := fun i => congrFun s.u_zero i
  have y0 : ∀ i, y z i = 0 := fun i => congrFun s.y_zero i
  rcases hv with ⟨v1, v2⟩
  unfold a b c P Q x u v y at *
  funext i
  rcases i with ⟨a, b, d⟩|⟨a, b, d⟩ <;>
    fin_cases a <;> fin_cases b <;> fin_cases d <;>
      simp [turn, spin2, flip, singular, p00, p11, q01, q10, q11, a0, x₂, u0, y0, v1, v2, h]

theorem equality_support (hz : constrained z) (hn : normSq z = 1) (hb : bNormSq z = 1) :
    ∃ w, RotationEquivalent z w ∧
      ((calibrated w ∧ ∃ f g p q r s, w = regular f g p q r s) ∨
       (∃ k f g h l, w = singular k f g h l)) := by
  obtain ⟨w, t, s⟩ := reach_normal hz
  have hd := normal_ineq s
  have nw := t.norm.trans hn
  rw [nw] at hd
  have he := t.moments hz
  have hc := calibrated_of he.1 nw (he.2.trans hb) hd
  have hm : mz w = normSq w := by rw [mz, hc.2.1, nw, ite_eq_left rfl]
  rcases s with s|s
  · exact ⟨_, t, .inl ⟨hc, _, _, _, _, _, _, s.regular_support hm⟩⟩
  rcases s.high_or with hx|hv
  · exact ⟨_, t, .inr ⟨_, _, _, _, _, support_plus s hm hx⟩⟩
  · exact ⟨_, (t.step _ _).step _ _, .inr ⟨_, _, _, _, _, support_minus s hm hv⟩⟩

end

end Yamabe.Monopole.Orbit
end

end OAI
