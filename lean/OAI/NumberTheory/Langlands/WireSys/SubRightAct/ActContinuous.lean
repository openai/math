module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActDesc
import Mathlib.Topology.MetricSpace.Isometry

/-! Continuity of actions on subsystems. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open Topology

variable {C : Ac} [Tensor C] {S : WireSys C}
variable {G H : Type*} [TopologicalSpace G] [TopologicalSpace H] {X : C}

section
variable [Monoid G] [Monoid H] {a b : S.SubRightAct G}

/-- Continuity on orbit maps. -/
def IsContinuous (a : S.SubRightAct G) : Prop := a.action.IsContinuous

omit [TopologicalSpace G] in
private theorem incl_emb (a : S.SubRightAct G) : IsEmbedding (a.sub.incl.app (X := X)) :=
  (isometry_iff_dist_eq.mpr a.sub.incl.dist_app).isEmbedding

theorem IsContinuous.eval (ha : a.IsContinuous) (p : S.pred X) :
    Continuous (fun g => a.eval g p) := by
  by_cases hp : a.sub.mem p
  · simp only [a.eval_of_mem _ hp]
    exact (incl_emb a).continuous.comp (ha _)
  · simp only [a.eval_of_notMem _ hp]
    exact continuous_const

theorem isContinuous_iff :
    a.IsContinuous ↔ ∀ ⦃X⦄ ⦃p : S.pred X⦄, a.sub.mem p → Continuous (fun g => a.eval g p) := by
  refine ⟨fun h X p _ => h.eval p, ?_⟩
  intro h X p
  apply (incl_emb a).isInducing.continuous_iff.mpr
  simpa only [eval_incl, Function.comp_def] using h (a.sub.incl_mem p)

theorem IsContinuous.of_le (hb : b.IsContinuous) (h : a ≤ b) : a.IsContinuous := by
  apply isContinuous_iff.mpr
  intro X p hp
  simp only [eval_eq_of_le h _ hp]
  exact hb.eval p

theorem IsContinuous.comp (ha : a.IsContinuous) (f : H →* G) (hf : Continuous f) :
    (a.comp f).IsContinuous := fun _ p => (ha p).comp hf

theorem isContinuous_comp_iff (f : H →* G) (hf : IsQuotientMap f) :
    (a.comp f).IsContinuous ↔ a.IsContinuous :=
  ⟨fun hc _ p => hf.continuous_iff.mpr (hc p), fun h => h.comp _ hf.continuous⟩

end

theorem IsContinuous.desc [Group G] [Group H] {a : S.SubRightAct G} (ha : a.IsContinuous)
    (f : G →* H) (hf : IsQuotientMap f) :
    (a.desc f hf.surjective).IsContinuous :=
  (isContinuous_comp_iff f hf).mp (ha.of_le (comp_desc_le ..))

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
