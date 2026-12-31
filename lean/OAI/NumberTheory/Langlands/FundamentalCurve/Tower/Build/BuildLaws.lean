module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Build.BuildAction
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Build.BuildConst
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StagesProof
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Eliminate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts

/-!
# Product laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Build

variable [Backdrop] [B.Valid] [T.Valid] (e : T.Active y) [e.Valid]

variable [TowerCompletionAPI] [RankQuotients.{0}] [T.Realizable]

theorem productLaws (h : T.KernelLabels) : T.ProductLaws where
  product_valid := inferInstance
  continuous := T.product.continuous T.complete.continuous
  mass J _ X := (T.product.mass _).trans (Sb.rk_top (B.R.ofN X).gen)
  axis_singleton := by
    have := T.complete.attained
    intro J _ _
    exact fun j _ p => T.product.axis_surjective j p
  axis_stage j L _ p := axis_stage_iff_part L j p
  stages_generated := h.stages
  reindex_iff f _ p := by
    have := T.complete.attained
    refine ⟨?_,eliminate f⟩
    rintro ⟨q,rfl⟩ y hy
    exact T.mem_const.mpr fun z => T.actAt_reindex_of_notMem f hy z q
  d_axis y _ p := by
    obtain ⟨e,v⟩ := Realizable.active (T := T) y
    rw [← d_cut e,e.axis]
    exact e.strong.d _ _
  d_reindex f i _ p := by
    obtain ⟨e,v⟩ := Realizable.active (T := T) (f i)
    exact transport_d e _ (fun _ _ _ => (T.actAt_reindex ..).symm) (T.reindex_axis f i) p
  d_act z y _ p := by
    obtain ⟨e,v⟩ := Realizable.active (T := T) y
    exact d_act e z p
  d_nonpos y _ p := by
    obtain ⟨e,v⟩ := Realizable.active (T := T) y
    rw [← d_cut e]
    exact (e.neutral_bundle _).nonpos _
  d_eq_zero y _ p := by
    obtain ⟨e,v⟩ := Realizable.active (T := T) y
    rw [← d_cut e]
    exact clear e _
  fixed y z _ p := by
    obtain ⟨e,v⟩ := Realizable.active (T := T) y
    exact fixed e z p
  sections_greatest A _ _ _ y _ hw _ p := by
    obtain ⟨e,v⟩ := Realizable.active (T := T) y
    exact e.sections_greatest ..
  sections_const A _ _ _ y _ hw _ p := by
    obtain ⟨e,v⟩ := Realizable.active (T := T) y
    exact sections_const e A hw p
  sections_reindex A _ _ _ _ _ f i _ hw _ p := by
    obtain ⟨e,v⟩ := Realizable.active (T := T) (f i)
    exact transport_sections e _ (fun _ _ _ => (T.actAt_reindex ..).symm)
      (T.reindex_axis f i) A hw p

end Build
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
