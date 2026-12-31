module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.IntervalClassification
public import OAI.NumberTheory.Langlands.WireSys.RightAct.ClassificationBuild
public import OAI.NumberTheory.Langlands.WireSys.Model.IntervalSplit
import OAI.NumberTheory.Langlands.Over
import OAI.NumberTheory.Langlands.WireSys.PullAttained

/-!
# Deriving interval classification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


universe u

variable {C : Ac.{u}} [Tensor C] {R S : WireSys C} {X : C}

variable {K : Type} [Group K] [TopologicalSpace K]

namespace RightAct

variable {a : S.RightAct K} {e : R.Emb S}
  [MeasurableSpace K] [BorelSpace K] {m : S.Label X K}

theorem intervalClassification [S.Independent] [S.Attained] [R.Attained]
    [HasWireExtensions.{u}] (h : UniversalTransverse S.mass)
    (hr : e.range = a.fix Set.univ) (ha : a.IsContinuous) (hs : S.AllSplit)
    (hm : a.Covariant m) :
    a.IntervalClassification e where
  toClassification := classification hr ha hs hm
  intervals N := by
    obtain ⟨b,hb⟩ := N.exists_moves hr.le
    have := N.base.intervals_attained ((funext e.mass_eq) ▸ h)
    have := N.ambient.intervals_attained h
    refine ⟨b,hb,classification (hb.rise_range hr) (hb.continuous ha)
      ((N.ambient.intervals_allSplit h hs).pull N.square.emb) (m := N.beam.label m)
      ⟨(N.beam.mass_eq X) ▸ hm.pos, fun k D => ?_⟩⟩
    exact (hb k _).symm.trans (congrArg _ (hm.cell k D))

end RightAct
end OAI.NumberTheory.Langlands.WireSys
