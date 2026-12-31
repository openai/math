module

public import OAI.NumberTheory.Langlands.WireSys.Model.Intervals
public import OAI.NumberTheory.Langlands.WireSys.Compact
import OAI.NumberTheory.Langlands.PropagationOfSplitting
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Splitting on all intervals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


universe u

theorem Model.intervals_allSplit
    {C : Ac.{u}} [Tensor C] {S : WireSys C} [S.Attained] [S.Independent]
    (M : S.Model) (h : UniversalTransverse S.mass) (hs : S.AllSplit) :
    (ofCategory M.cat).AllSplit := by
  have := M.intervals_attained h
  refine allSplit_of_pull M.wire (fun Y _ => ?_) (hs.transfer _ M.surjective)
  have H := M.compresses h
  have := H.neBot
  obtain ⟨W,hw,X,i⟩ := ((batteryFilter.mass _).and (H.iso_some (M.dense Y))).exists
  refine ⟨M.wire W,X,?_,i⟩
  rw [mass_ofCategory,H.mass,hw]
  exact zero_lt_one

end OAI.NumberTheory.Langlands.WireSys
