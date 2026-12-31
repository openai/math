module

public import OAI.NumberTheory.Langlands.TransverseStable
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.WireSys.Promote
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Ascent of attainment to a measured abelian realization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TFun.Compresses

open scoped Ac


universe u

theorem attained {C D : Ac.{u}} [Tensor C] [Abel D] [Tensor D]
    [Measured D] [TensorMeasured D]
    {F : TFun C D} [F.wireSys.Attained]
    {r : C → ℝ} (h : F.Compresses r) (d : F.SubquotDense) :
    (WireSys.ofCategory D).Attained := by
  have : ((WireSys.ofCategory D).pull F).Attained :=
    inferInstanceAs F.wireSys.Attained
  refine WireSys.attained_of_pull _ F (fun X => ?_) (fun Y => ?_)
  · obtain ⟨B,U,i,q,hi,hq⟩ := d X
    exact ⟨B,U,i,q,i.pull_bot.trans hi.ker,q.push_top.trans hq.range⟩
  · have := h.neBot
    obtain ⟨W,hw,X,e⟩ := ((batteryFilter.mass r).and (h.iso_some (d Y))).exists
    refine ⟨F W,X,?_,e⟩
    rw [WireSys.mass_ofCategory, h.mass, hw]
    exact zero_lt_one

end OAI.NumberTheory.Langlands.TFun.Compresses
