module

public import OAI.NumberTheory.Langlands.WireSys.Dense
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActInclusion
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActContinuous
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed

/-! Metric closure of an action. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

variable {C : Ac} [Tensor C] {S T U : WireSys C} {G : Type*} [Monoid G]

namespace Emb.MetricDense

variable {e : S.Emb T}

/-- Push an action along a dense embedding. -/
def action [T.Complete] (he : e.MetricDense) (a : S.RightAct G) : T.RightAct G where
  act g := he.embed (e.comp (a.act g))
  act_one := he.comp_inj (by simp)
  act_mul g h := he.comp_inj (by
    rw [comp_assoc, embed_comp, embed_comp, ← comp_assoc, embed_comp, comp_assoc, a.act_mul])

theorem act_comp [T.Complete] (he : e.MetricDense) (a : S.RightAct G) (g : G) :
    ((he.action a).act g).comp e = e.comp (a.act g) :=
  embed_comp ..

theorem isContinuous [TopologicalSpace G] (he : e.MetricDense)
    {a : S.RightAct G} {b : T.RightAct G}
    (h : ∀ g, (b.act g).comp e = e.comp (a.act g)) (ha : a.IsContinuous) : b.IsContinuous := by
  have hd := e.metricDense_iff.mp he
  apply RightAct.isContinuous_of_attain_top
    (top_unique (le_trans (top_le_iff.mpr hd) e.range.metricClosure_le_attain))
  rintro X _ ⟨p, rfl⟩
  change Continuous (fun g => ((b.act g).comp e) p)
  simp only [h]
  exact e.continuous.comp (ha p)

end Emb.MetricDense

namespace SubRightAct

variable {a b c : S.SubRightAct G}

theorem IsContinuous.of_dense [TopologicalSpace G]
    (ha : a.IsContinuous) (h : a ≤ b) (hd : b.sub ≤ a.sub.metricClosure) : b.IsContinuous :=
  (Sub.metricDense_inclusion h.1 hd).isContinuous (act_inclusion h) ha

theorem le_of_dense (hab : a ≤ b) (hd : b.sub ≤ a.sub.metricClosure)
    (hac : a ≤ c) (hbc : b.sub ≤ c.sub) : b ≤ c := by
  apply le_of_act_inclusion hbc
  intro g
  have e : (Sub.inclusion hbc).comp (Sub.inclusion hab.1) = Sub.inclusion hac.1 := rfl
  apply (Sub.metricDense_inclusion hab.1 hd).comp_inj
  rw [Emb.comp_assoc, Emb.comp_assoc, e, act_inclusion hac, act_inclusion hab,
    ← Emb.comp_assoc, e]

variable [S.Complete]

/-- Extend an action to metric closure. -/
@[instance_reducible] def metricClosure (a : S.SubRightAct G) : S.SubRightAct G :=
  ⟨a.sub.metricClosure, a.sub.metricDense_metricClosure.action a.action⟩

@[simp] theorem sub_metricClosure (a : S.SubRightAct G) :
    a.metricClosure.sub = a.sub.metricClosure := rfl

theorem le_metricClosure (a : S.SubRightAct G) : a ≤ a.metricClosure :=
  le_of_act_inclusion a.sub.le_metricClosure (a.sub.metricDense_metricClosure.act_comp a.action)

theorem IsContinuous.metricClosure [TopologicalSpace G] (ha : a.IsContinuous) :
    a.metricClosure.IsContinuous :=
  ha.of_dense a.le_metricClosure le_rfl

theorem metricClosure_le (h : a ≤ b) (hb : b.sub.MetricClosed) : a.metricClosure ≤ b :=
  le_of_dense a.le_metricClosure le_rfl h (Sub.metricClosure_le h.1 hb)

theorem metricClosure_mono (h : a ≤ b) : a.metricClosure ≤ b.metricClosure :=
  metricClosure_le (h.trans b.le_metricClosure) b.sub.metricClosed_metricClosure

theorem metricClosure_eq : a.metricClosure = a ↔ a.sub.MetricClosed := by
  rw [← Sub.metricClosure_eq, ← sub_metricClosure]
  exact ⟨congrArg _, fun h => (eq_of_le a.le_metricClosure h.le).symm⟩

@[simp] theorem metricClosure_metricClosure (a : S.SubRightAct G) :
    a.metricClosure.metricClosure = a.metricClosure :=
  metricClosure_eq.mpr a.sub.metricClosed_metricClosure

end SubRightAct
end OAI.NumberTheory.Langlands.WireSys
