module
public import OAI.Yamabe.Monopole.SpinGauge
public import OAI.Yamabe.Monopole.GaugeGroupLie
public import OAI.Yamabe.Monopole.SpinLie

namespace OAI

public section
noncomputable section

namespace Yamabe.Monopole.SpinGaugeGroup
open Yamabe.Manifolds

@[reducible] instance : LieGroup SpinGaugeGroup := proj_smoothCover.lGroup

@[simp] theorem dLie_proj : proj.dLie = ContinuousLinearMap.id ℝ (Lie Spin4 × GaugeAlgebra) :=
  proj_smoothCover.dLie

@[simp] theorem dLie_spin : spin.dLie = ContinuousLinearMap.inl ℝ (Lie Spin4) GaugeAlgebra := by
  have : spin = proj.comp (SmoothGroupHom.inl _ _) := by apply SmoothGroupHom.ext; intro; simp
  simp [this]

@[simp] theorem dLie_gauge : gauge.dLie = ContinuousLinearMap.inr ℝ (Lie Spin4) GaugeAlgebra := by
  have : gauge = proj.comp (SmoothGroupHom.inr _ _) := by apply SmoothGroupHom.ext; intro; simp
  simp [this]

@[simp] theorem dLie_rot : rot.dLie = ContinuousLinearMap.fst ℝ (Lie Spin4) GaugeAlgebra := by
  have : rot.comp proj = Spin4.rot.comp (SmoothGroupHom.fst _ _) := by apply SmoothGroupHom.ext; intro; simp
  simpa [Spin4.dLie_rot] using congrArg SmoothGroupHom.dLie this

@[simp] theorem dLie_adj : adj.dLie = ContinuousLinearMap.snd ℝ (Lie Spin4) GaugeAlgebra := by
  have : adj.comp proj = AdjointGaugeGroup.proj.comp (SmoothGroupHom.snd _ _) := by apply SmoothGroupHom.ext; intro; simp
  simpa using congrArg SmoothGroupHom.dLie this

theorem dLie_splitWith (u : CoveringGaugeGroup) (X : Lie SO4) :
    (splitWith u).dLie X = (X,(diagonal u).dLie X) := by
  have : (splitWith u).comp Spin4.rot =
      proj.comp ((SmoothGroupHom.id _).prod (GaugeGroup.proj.comp (diagonal u))) := by apply SmoothGroupHom.ext; intro; simp
  simpa [Spin4.dLie_rot] using! DFunLike.congr_fun (congrArg SmoothGroupHom.dLie this) X

@[simp] theorem dLie_split (X : Lie SO4) :
    split.dLie X = (X,GaugeAlgebra.mk (fun _ => X.1) 0) := by
  rw [← splitWith_one, dLie_splitWith]
  congr 1
  apply GaugeAlgebra.ext_pr
  · intro i
    have : (CoveringGaugeGroup.prG i).comp (diagonal 1) = SmoothGroupHom.fst _ _ := by apply SmoothGroupHom.ext; intro; simp
    simpa using! DFunLike.congr_fun (congrArg SmoothGroupHom.dLie this) X
  · have : CoveringGaugeGroup.lastG.comp (diagonal 1) = 1 := by apply SmoothGroupHom.ext; intro; simp
    simpa using! DFunLike.congr_fun (congrArg SmoothGroupHom.dLie this) X

end Yamabe.Monopole.SpinGaugeGroup

end

end

end OAI
