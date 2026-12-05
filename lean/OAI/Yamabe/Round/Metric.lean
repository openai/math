module

public import OAI.Yamabe.FourSphere
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

namespace OAI

@[expose] public section

/-!
# The Euclidean metric induced on the unit four-sphere

In Mathlib's standard chart at `p`, the pole of stereographic projection is
`-p`. The equatorial plane is identified isometrically with coordinate space.
The factors of four come from the normalization of Mathlib's projection.
-/

namespace Yamabe.Round

open scoped ContDiff InnerProductSpace

noncomputable section

abbrev Ambient := EuclideanSpace ℝ (Fin (4 + 1))
abbrev CoordMetric := Coord4 → Matrix (Fin 4) (Fin 4) ℝ

/-- Standard coordinate directions. -/
def axis (i : Fin 4) : Coord4 := EuclideanSpace.single i 1

/-- Ambient coordinates of a point specified in the standard chart at `p`. -/
def invChart (p : Sphere4) (x : Coord4) : Ambient :=
  ((chartAt Coord4 p).symm x : Sphere4).val

/-- The coordinate metric is the pullback of the Euclidean inner product
by the actual inverse chart of the unit sphere followed by its inclusion. -/
def roundMetric (p : Sphere4) : CoordMetric := fun x i j =>
  ⟪fderiv ℝ (invChart p) x (axis i), fderiv ℝ (invChart p) x (axis j)⟫_ℝ

local instance : Fact (Module.finrank ℝ Ambient = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem chart_center (p : Sphere4) : chartAt Coord4 p p = 0 := by
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 4
    (ne_zero_of_mem_unit_sphere (-p))).repr
  change e (stereographic (norm_eq_of_mem_sphere (-p)) p) = 0
  rw [stereographic_neg_apply, map_zero]

def equator (p : Sphere4) : Coord4 →ₗᵢ[ℝ] Ambient :=
  (ℝ ∙ (↑(-p) : Ambient))ᗮ.subtypeₗᵢ.comp
    (OrthonormalBasis.fromOrthogonalSpanSingleton 4
      (ne_zero_of_mem_unit_sphere (-p))).repr.symm.toLinearIsometry

theorem equator_orthogonal (p : Sphere4) (x : Coord4) :
    ⟪equator p x, (↑(-p) : Ambient)⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    ((OrthonormalBasis.fromOrthogonalSpanSingleton 4
      (ne_zero_of_mem_unit_sphere (-p))).repr.symm x).property

/-- Reciprocal of the stereographic denominator. -/
def radial (x : Coord4) : ℝ := (‖x‖ ^ 2 + 4)⁻¹

theorem radial_pos (x : Coord4) : 0 < radial x := by
  unfold radial
  positivity

theorem radial_hasFDerivAt (x : Coord4) :
    HasFDerivAt radial ((-2 * radial x ^ 2) • innerSL ℝ x) x := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hs : ‖x‖ ^ 2 + 4 ≠ 0 := by positivity
  have h := (hasFDerivAt_inv hs).comp x (hn.add_const 4)
  apply h.congr_fderiv
  ext y
  simp [radial, innerSL_apply_apply, smul_eq_mul, inv_pow]
  ring

theorem invChart_eq (p : Sphere4) :
    invChart p = fun x =>
      radial x • ((4 : ℝ) • equator p x + (‖x‖ ^ 2 - 4) • (↑(-p) : Ambient)) := by
  funext x
  change ((stereographic' 4 (-p)).symm x : Ambient) = _
  rw [stereographic'_symm_apply]
  change (‖equator p x‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • equator p x +
    (‖equator p x‖ ^ 2 + 4)⁻¹ • (‖equator p x‖ ^ 2 - 4) • (↑(-p) : Ambient) = _
  rw [(equator p).norm_map, smul_add, radial]

theorem invChart_fderiv (p : Sphere4) (x h : Coord4) :
    fderiv ℝ (invChart p) x h =
      radial x • ((4 : ℝ) • equator p h + (2 * ⟪x, h⟫_ℝ) • (↑(-p) : Ambient)) +
      (-2 * radial x ^ 2 * ⟪x, h⟫_ℝ) •
        ((4 : ℝ) • equator p x + (‖x‖ ^ 2 - 4) • (↑(-p) : Ambient)) := by
  have he := (equator p).toContinuousLinearMap.hasFDerivAt (x := x)
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 4
  have hd := (radial_hasFDerivAt x).fun_smul
    ((he.const_smul (4 : ℝ)).add (hn.smul_const (↑(-p) : Ambient)))
  rw [invChart_eq]
  simpa [innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul] using
    congrArg (fun f : Coord4 →L[ℝ] Ambient => f h) hd.fderiv

/-- The inverse chart is conformal, with squared length factor
`16 / (‖x‖² + 4)²`. This holds for all directions. -/
theorem invChart_conformal (p : Sphere4) (x h k : Coord4) :
    ⟪fderiv ℝ (invChart p) x h, fderiv ℝ (invChart p) x k⟫_ℝ =
      16 * radial x ^ 2 * ⟪h, k⟫_ℝ := by
  have ortho (w : Coord4) : ⟪(↑(-p) : Ambient), equator p w⟫_ℝ = 0 := by
    rw [real_inner_comm, equator_orthogonal]
  rw [invChart_fderiv, invChart_fderiv]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    equator_orthogonal, ortho, LinearIsometry.inner_map_map, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere, one_pow, mul_zero, zero_add, add_zero, real_inner_comm h x]
  unfold radial
  field_simp
  ring

theorem roundMetric_eq (p : Sphere4) :
    roundMetric p = fun x => (16 * radial x ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  funext x i j
  rw [roundMetric, invChart_conformal]
  simp [axis, EuclideanSpace.inner_single_left, Matrix.one_apply]

theorem roundMetric_posDef (p : Sphere4) (x : Coord4) : (roundMetric p x).PosDef := by
  rw [roundMetric_eq]
  have h := radial_pos x
  exact Matrix.PosDef.one.smul (by positivity)

theorem roundMetric_smooth (p : Sphere4) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun x => roundMetric p x i j) := by
  have hr : ContDiff ℝ ∞ radial :=
    ((contDiff_norm_sq ℝ).add contDiff_const).inv (fun x => by positivity)
  rw [roundMetric_eq]
  exact (contDiff_const.mul (hr.pow 2)).mul contDiff_const

end
end Yamabe.Round

end

end OAI
