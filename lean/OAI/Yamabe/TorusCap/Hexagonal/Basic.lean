module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Determinant

/-!
The hexagonal coframe determines the flat metric and orthonormal frame on the boundary three-
torus.
-/

namespace OAI

/-!
A specific (hexagonal × orthogonal) marked flat 3-torus.
Cycle basis x,y,z = axial, short1, short2.
Old meridian m=(2,-1,0), new meridian n=(3,-1,0).
-/

@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.Hexagonal

/-- Co-frame, mapping (x,y,z) coordinates of a vector to orthonormal coordinates. -/
def hex : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun v := ![v 0 / 2, Real.sqrt 3 * (v 1 + v 0 / 2), 2 * v 2 / Real.sqrt 3]
    invFun w := ![2 * w 0, w 1 / Real.sqrt 3 - w 0, Real.sqrt 3 * w 2 / 2]
    left_inv := by intro v; ext i; fin_cases i <;> simp; all_goals field_simp
    right_inv := by intro v; ext i; fin_cases i <;> simp; all_goals field_simp
    map_add' := by intros; ext i; fin_cases i <;> simp <;> ring
    map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring }

lemma hex_apply (v) :
    hex v = ![v 0 / 2, Real.sqrt 3 * (v 1 + v 0 / 2), 2 * v 2 / Real.sqrt 3] := rfl

lemma hex_symm_apply (w) :
    hex.symm w = ![2 * w 0, w 1 / Real.sqrt 3 - w 0, Real.sqrt 3 * w 2 / 2] := rfl

lemma det_hex : hex.toLinearEquiv.toLinearMap.det = 1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, hex_apply]
  field_simp

/-- Torus orthonormal basis. -/
def e (i : Fin 3) : Fin 3 → ℝ := hex.symm (Pi.single i 1)

lemma hex_e (i) : hex (e i) = Pi.single i 1 := hex.apply_symm_apply _

lemma e_zero : e 0 = ![2, -1, 0] := by simp [e, hex_symm_apply]
lemma e_one : e 1 = ![0, 1 / Real.sqrt 3, 0] := by simp [e, hex_symm_apply]
lemma e_two : e 2 = ![0, 0, Real.sqrt 3 / 2] := by simp [e, hex_symm_apply]

/-- Collar orthonormal basis, collar coordinate increasing from exterior to filling. -/
def col : Fin 4 → ℝ × (Fin 3 → ℝ) :=
  Fin.cons (1,0) fun i => (0,e i)

lemma col_zero : col 0 = (1,0) := rfl
lemma col_succ (i : Fin 3) : col i.succ = (0,e i) := by simp [col]

end Yamabe.TorusCap.Hexagonal

end

end

end OAI
