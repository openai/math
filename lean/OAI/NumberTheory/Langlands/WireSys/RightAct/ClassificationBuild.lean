module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.Classification
public import OAI.NumberTheory.Langlands.WireSys.OrbitTag
public import OAI.NumberTheory.Langlands.WireSys.Compact
import OAI.NumberTheory.Langlands.WireSys.AllSplitCompact

/-!
# Classification from covariant label and absolute splitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


universe u

variable {C : Ac.{u}} [Tensor C] {R S : WireSys C} {X : C}

variable {K : Type} [Group K] [TopologicalSpace K]

namespace RightAct

open MeasureTheory.Langlands

attribute [local instance 90] polishSpace_of_lc

variable {a : S.RightAct K} {e : R.Emb S}
  [MeasurableSpace K] [BorelSpace K]
  {m : S.Label X K}

theorem classification [S.Independent] [S.Attained] [R.Attained]
    (hr : e.range = a.fix Set.univ) (ha : a.IsContinuous) (hs : S.AllSplit)
    (hm : a.Covariant m) :
    a.Classification e where
  range := hr
  continuous := ha
  independent := inferInstance
  attained := inferInstance
  attained_src := inferInstance
  classes := by
    intro G _ _ _ _ _ _ _ _
    refine a.classifies e hr ha (fun h => hs.split_compact (h.emb e)) fun φ => ?_
    refine ⟨X,m.map φ φ.continuous.measurable,hm.pos,fun k => ?_⟩
    refine Meter.ext fun D hD => ?_
    change a.act k (Meter.cell _ D) = Meter.cell (Meter.map _ _ _) D
    rw [Meter.cell_map _ hD, Meter.cell_map _ hD, hm.cell, Meter.cell_map]
    · congr 1
      ext
      simp only [Set.mem_preimage, map_mul, map_inv]
    · exact (continuous_id.mul continuous_const).measurable hD

end RightAct
end OAI.NumberTheory.Langlands.WireSys
