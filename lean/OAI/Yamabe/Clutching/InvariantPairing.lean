module

public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Module

namespace OAI

/-!
Algebra for the two transgression identities.

* Simpson's rule exactly integrates a quadratic: edge CS can be
  written as a linear combination of endpoint and midpoint pairings.
* Cyclic averaging of the expression for the derivative of corner CS
  at each vertex of a triangle expresses this derivative as the sum
  of edge CS forms.
-/

public section

namespace Yamabe.Clutching.CharacteristicForms

variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Simpson formula for edge CS itself. -/
theorem edge_simpson (pair : U →L[ℝ] V →L[ℝ] W)
    (a : U) {F G c M : V}
    (hM : M = (2⁻¹ : ℝ) • (F + G) - (4⁻¹ : ℝ) • c) :
    (2 : ℝ) • pair a (F + G - (3⁻¹ : ℝ) • c) =
      (2/3 : ℝ) • (pair a F + (4 : ℝ) • pair a M + pair a G) := by
  simp only [hM, map_sub, map_add, map_smul]
  module

/-- Algebraic identity for derivative via Simpson formula. -/
theorem trans_simpson (pair : V →L[ℝ] V →L[ℝ] W)
    (hs : ∀ x y, pair x y = pair y x)
    {F G c M : V}
    (hM : M = (2⁻¹ : ℝ) • (F + G) - (4⁻¹ : ℝ) • c) :
    (2/3 : ℝ) • (pair (G-F-c) F + (4 : ℝ) • pair (G-F) M + pair (G-F+c) G) =
      (2 : ℝ) • pair G G - (2 : ℝ) • pair F F := by
  simp only [hM, map_sub, map_add, map_smul, sub_apply, add_apply]
  rw [hs c F, hs c G, hs G F]
  module

/-- Recover the corner derivative from the three expressions at
the three vertices of a triangle, by cyclic averaging. -/
theorem triangle_derivative (pair : U →L[ℝ] V →L[ℝ] W)
    {a b c : U} (h : c = -(a+b))
    {F G H qa qb qc : V} {D : W}
    (hG : D = (2 : ℝ) • (pair b (G-F+qa) - pair a (H-G-qb)))
    (hH : D = (2 : ℝ) • (pair c (H-G+qb) - pair b (F-H-qc)))
    (hF : D = (2 : ℝ) • (pair a (F-H+qc) - pair c (G-F-qa))) :
    D =
      (2 : ℝ) • pair a (F+G-(3⁻¹ : ℝ) • qa) +
      (2 : ℝ) • pair b (G+H-(3⁻¹ : ℝ) • qb) +
      (2 : ℝ) • pair c (H+F-(3⁻¹ : ℝ) • qc) := by
  calc
    D = (3⁻¹ : ℝ) • (D + D + D) := by module
    _ = _ := by
      conv_lhs =>
        arg 2
        lhs
        lhs
        rw [hG]
      conv_lhs =>
        arg 2
        lhs
        rhs
        rw [hH]
      rw [hF]
      simp only [h, map_add, map_neg, map_sub, map_smul, add_apply, neg_apply]
      module

/-- From expanding endpoint curvatures around the midpoint, recover
both midpoint curvature and covariant derivative there. -/
theorem solve_mid {F G c M D : V}
    (hF : F = M + (-(2⁻¹) : ℝ) • D + ((-(2⁻¹))^2 : ℝ) • c)
    (hG : G = M + (2⁻¹ : ℝ) • D + ((2⁻¹)^2 : ℝ) • c) :
    M = (2⁻¹ : ℝ) • (F + G) - (4⁻¹ : ℝ) • c ∧ D = G-F := by
  rw [hF, hG]
  constructor <;> module

end Yamabe.Clutching.CharacteristicForms

end

end OAI
