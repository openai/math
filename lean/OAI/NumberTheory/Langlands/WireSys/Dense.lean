module

public import OAI.NumberTheory.Langlands.WireSys.MetricClosure
import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! Dense embedding of wire systems. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] {S T U : WireSys C}

namespace Emb

/-- Dense embedding. -/
@[expose] def MetricDense (e : S.Emb T) : Prop :=
  ∀ X : C, DenseRange (e.app (X := X))

theorem metricDense_iff (e : S.Emb T) :
    e.MetricDense ↔ e.range.metricClosure = ⊤ :=
  ⟨fun hd => top_unique fun X p _ => hd X p,
   fun h _ p => (top_le_iff.mpr h) (p := p) trivial⟩

theorem MetricDense.comp_inj {e : S.Emb T} (he : e.MetricDense) {f g : T.Emb U}
    (h : f.comp e = g.comp e) : f = g := by
  ext X p
  exact (he X).induction_on p (isClosed_eq f.continuous g.continuous)
    fun a => congrArg (fun k => k a) h

theorem MetricDense.exists_emb [U.Complete] {e : S.Emb T} (he : e.MetricDense)
    (f : S.Emb U) : ∃ g : T.Emb U, g.comp e = f := by
  have hu (X : C) := (e.isometry (X := X)).isUniformInducing
  let g (X : C) := ((hu X).isDenseInducing (he X)).extend f.app
  have hc (X : C) : Continuous (g X) :=
    (uniformContinuous_uniformly_extend (hu X) (he X) f.isometry.uniformContinuous).continuous
  have hg {X} (p : S.pred X) : g X (e p) = f p :=
    uniformly_extend_of_ind (hu X) (he X) f.isometry.uniformContinuous p
  let W (X : C) := RankMetric.topologicalLattice (T.pred X)
  let V (X : C) := RankMetric.topologicalLattice (U.pred X)
  refine ⟨{ app := fun {X} => g X, app_top := ?_, app_bot := ?_, app_sup := ?_,
            app_inf := ?_, app_map := ?_, app_pre := ?_, app_cyl := ?_, rk_app := ?_ },
    ext (fun p => hg p)⟩
  · intro X
    rw [← e.app_top, hg, f.app_top]
  · intro X
    rw [← e.app_bot, hg, f.app_bot]
  · intro X p q
    refine (he X).induction_on₂ (isClosed_eq ((hc X).comp continuous_sup)
      (((hc X).comp continuous_fst).sup ((hc X).comp continuous_snd))) ?_ p q
    intro a b
    rw [← e.app_sup, hg, hg, hg, f.app_sup]
  · intro X p q
    refine (he X).induction_on₂ (isClosed_eq ((hc X).comp continuous_inf)
      (((hc X).comp continuous_fst).inf ((hc X).comp continuous_snd))) ?_ p q
    intro a b
    rw [← e.app_inf, hg, hg, hg, f.app_inf]
  · intro X Y i p
    refine (he X).induction_on p (isClosed_eq ((hc _).comp (T.continuous_map i))
      ((U.continuous_map i).comp (hc X))) ?_
    intro a
    rw [← e.app_map, hg, hg, f.app_map]
  · intro Y X i p
    refine (he X).induction_on p (isClosed_eq ((hc _).comp (T.continuous_pre i))
      ((U.continuous_pre i).comp (hc X))) ?_
    intro a
    rw [← e.app_pre, hg, hg, f.app_pre]
  · intro i X p
    refine (he X).induction_on p (isClosed_eq ((hc _).comp (T.continuous_cyl i))
      ((U.continuous_cyl i).comp (hc X))) ?_
    intro a
    rw [← e.app_cyl, hg, hg, f.app_cyl]
  · intro X p
    refine (he X).induction_on p (isClosed_eq (continuous_rk.comp (hc X)) continuous_rk) ?_
    intro a
    rw [hg, f.rk_app, e.rk_app]


/-- Extend along a dense embedding. -/
def MetricDense.embed [U.Complete] {e : S.Emb T} (he : e.MetricDense)
    (f : S.Emb U) : T.Emb U :=
  (he.exists_emb f).choose

@[simp] theorem MetricDense.embed_comp [U.Complete] {e : S.Emb T} (he : e.MetricDense)
    (f : S.Emb U) : (he.embed f).comp e = f :=
  (he.exists_emb f).choose_spec

end Emb

namespace Sub

theorem metricDense_incl_iff (V : S.Sub) :
    V.incl.MetricDense ↔ V.metricClosure = ⊤ := by
  rw [Emb.metricDense_iff, Emb.range_incl]

theorem metricDense_inclusion {V W : S.Sub} (h : V ≤ W) (hd : W ≤ V.metricClosure) :
    (inclusion h).MetricDense := by
  intro X p
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q, hq, hd⟩ := mem_metricClosure.mp (hd (W.incl_mem p)) ε hε
  exact ⟨_, ⟨⟨q, hq⟩, rfl⟩, (W.incl.dist_app _ _).symm.trans_lt hd⟩

theorem metricDense_metricClosure (V : S.Sub) :
    (inclusion V.le_metricClosure).MetricDense :=
  metricDense_inclusion _ le_rfl

end Sub
end OAI.NumberTheory.Langlands.WireSys
