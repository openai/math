module

public import OAI.NumberTheory.Langlands.ArchAdmissibility
public import OAI.NumberTheory.Langlands.HilbRep.Corner
import OAI.NumberTheory.Langlands.HilbRep.PI.Triangular
import OAI.NumberTheory.Langlands.HilbRep.PeterWeyl
import OAI.NumberTheory.Langlands.LocalIwasawa
import OAI.NumberTheory.Langlands.RCLike

/-! # The polynomial identity for archimedean GL -/

namespace OAI.NumberTheory.Langlands.HilbRep
open MGL

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] (n : ℕ)

private theorem arch_rich : PI.Rich (maxK n K) := by
  let := archRCLike K
  let r : MGL n K →* Matrix (Fin n) (Fin n) ℂ :=
    (archEmb K).mapMatrix.toMonoidHom.comp (Units.coeHom _)
  let T : PI.Triangular (borel n K : Set (MGL n K)) star := {
    I := Fin n
    r := r
    cont i j := (continuous_archEmb K).comp (Units.continuous_val.matrix_elem i j)
    star_apply g i j := archEmb_archStar K (g.val j i)
    upper hb hn := not_lt.mp fun h => hn
      ((congrArg (archEmb K) (mem_borel.mp hb h)).trans (map_zero _)) }
  refine T.rich _ ?_ ?_
  · intro g
    obtain ⟨b,k,rfl⟩ := iwasawa_borel g
    exact ⟨_, b.prop, k, rfl⟩
  · intro g h he
    exact Units.ext (Matrix.ext fun i j =>
      (archEmb K).injective (congrArg (fun A => A i j) he))

variable {K n}

public theorem arch_corner (π : HilbRep (MGL n K)) [Nontrivial π] :
    ∃ e, Corner π e ∧ e ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_ne (0 : π)
  obtain ⟨τ,hτ⟩ := (π.res (maxK n K)).exists_proj_ne_zero hx
  exact ⟨_, (arch_rich K n).corner π τ, fun h => hτ (DFunLike.congr_fun h _)⟩

public theorem arch_theory : HasArchAdmissibility where
  admissible hu hi τ := ((arch_rich _ _).corner _ τ).finite_range hi hu

end OAI.NumberTheory.Langlands.HilbRep
