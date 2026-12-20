module

public import OAI.NumberTheory.RankCircuits.XL.Auto.QGroup
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty

/-!
# The positive rational group at infinity

Real matrix and scoped action on upper half plane. For conversion to
the action of SL₂(ℤ) use `sgQ_smul`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto UpperHalfPlane MatrixGroups
open scoped Manifold

def atReal : QG →* GL (Fin 2) ℝ :=
  GL2.toGL.toMonoidHom.comp ((GL2.map (Rat.castHom ℝ)).comp QG.toGL2)

lemma atReal_00 (g : QG) : atReal g 0 0 = g.m.a := rfl
lemma atReal_01 (g : QG) : atReal g 0 1 = g.m.b := rfl
lemma atReal_10 (g : QG) : atReal g 1 0 = g.m.c := rfl
lemma atReal_11 (g : QG) : atReal g 1 1 = g.m.d := rfl

lemma atReal_det (g : QG) : (atReal g).det.val = ((g.m.det : ℚ) : ℝ) := by
  simp [atReal]

lemma atReal_pos (g : QG) : 0 < (atReal g).det.val := by
  rw [atReal_det]
  exact_mod_cast g.pos

lemma atReal_sgQ (γ : SG) : atReal (sgQ γ) = γ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [atReal_00, atReal_01, atReal_10, atReal_11]

scoped instance : MulAction QG ℍ := MulAction.compHom _ atReal

lemma smul_atReal (g : QG) (τ : ℍ) : g • τ = atReal g • τ := rfl

lemma sgQ_smul (γ : SG) (τ : ℍ) : sgQ γ • τ = γ • τ := by
  rw [smul_atReal, atReal_sgQ]; rfl

lemma coe_QG_smul (g : QG) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) =
      (g.m.a * (τ : ℂ) + (g.m.b : ℂ)) / (g.m.c * (τ : ℂ) + (g.m.d : ℂ)) := by
  rw [smul_atReal, coe_smul_of_det_pos (atReal_pos g)]
  simp [num, denom, atReal_00, atReal_01, atReal_10, atReal_11]

lemma mdiff_QG_smul (g : QG) : MDiff (fun τ : ℍ => g • τ) :=
  UpperHalfPlane.mdifferentiable_smul (atReal_pos g)

lemma tendsto_QG_smul {g : QG} (h : g.m.c = 0) :
    Filter.Tendsto (fun τ : ℍ => g • τ) atImInfty atImInfty :=
  tendsto_smul_atImInfty (g := atReal g) (by rw [atReal_10, h, Rat.cast_zero])

lemma scalar_QG_smul (u : ℚˣ) (τ : ℍ) : QG.scalar u • τ = τ := by
  have h : ((u : ℚ) : ℂ) ≠ 0 := by exact_mod_cast u.ne_zero
  ext
  simp [coe_QG_smul, mul_div_cancel_left₀ _ h]

end OAI.NumberTheory.RankCircuits.XL.Analytic
