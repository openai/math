module

public import OAI.NumberTheory.Langlands.HilbRep.Isotypic
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Orthogonality and evaluation for intertwiners. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] {H : HilbRep G} {X Y : URep G}

private def pairLin (u : H.From X) (v : H.From Y) : Y.Space →ₗ[ℂ] X.Space :=
  (u.toLinearMap.toContinuousLinearMap.adjoint.toLinearMap).comp v.toLinearMap

private theorem inner_pair (u : H.From X) (v : H.From Y) (x y) :
    ⟪x, pairLin u v y⟫_ℂ = ⟪u x, v y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right u.toLinearMap.toContinuousLinearMap x (v y)

private def pairHom (h : H.Unitary) (u : H.From X) (v : H.From Y) : Y.rep.Hom X.rep :=
  ⟨pairLin u v, fun g => LinearMap.ext fun y => by
    change pairLin u v (Y.act g y) = X.act g (pairLin u v y)
    apply ext_inner_left ℂ
    intro x
    erw [inner_pair, v.apply_act, h.inner_right, ← u.apply_act, ← inner_pair, X.inner_act,
      inv_inv]⟩

@[expose] public section

theorem Unitary.orthogonal_isotypic (h : H.Unitary) (hx : X.rep.Simple) (hy : Y.rep.Simple)
    (hne : ¬X.rep.Iso Y.rep) : H.Isotypic X ⟂ H.Isotypic Y := by
  rw [Isotypic, Isotypic, Submodule.isOrtho_iSup_left]
  intro u
  rw [Submodule.isOrtho_iSup_right]
  rintro v _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  have h0 : pairLin v u x = 0 :=
    DFunLike.congr_fun (hx.hom_eq_zero hy hne (pairHom h v u)) x
  exact (inner_pair v u y x).symm.trans (by rw [h0, inner_zero_right])

theorem Unitary.inner_from (h : H.Unitary) (hx : X.rep.Simple)
    (u v : H.From X) {e : X.Space} (he : ‖e‖ = 1) (x y : X.Space) :
    ⟪u x, v y⟫_ℂ = ⟪u e, v e⟫_ℂ * ⟪x,y⟫_ℂ := by
  obtain ⟨a, ha⟩ := hx.exists_smul (pairHom h u v)
  have hh (z : X.Space) : pairLin u v z = a • z := DFunLike.congr_fun ha z
  simp only [← inner_pair, hh, inner_smul_right, inner_self_eq_norm_sq_to_K, he]
  simp

/-- Evaluate intertwiners on a given vector. -/
def evalFrom (H : HilbRep G) (X : URep G) (e : X.Space) : H.From X →ₗ[ℂ] H where
  toFun u := u e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Unitary.evalFrom_injective (h : H.Unitary) (hx : X.rep.Simple)
    {e : X.Space} (he : ‖e‖ = 1) : Function.Injective (H.evalFrom X e) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro u hu
  apply DFunLike.ext
  intro x
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [h.inner_from hx u u he, show u e = 0 from hu, inner_zero_right, zero_mul]

end
end OAI.NumberTheory.Langlands.HilbRep
