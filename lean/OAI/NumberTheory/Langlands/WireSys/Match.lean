module

public import OAI.CategoryTheory.Langlands.WitnessAPI.WitnessAPI
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.OrbitMoments
import OAI.NumberTheory.Langlands.WireSys.ActKernel
import OAI.NumberTheory.Langlands.WireSys.RightAct.IsContinuous.LieFix
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.SubFixAttained
import OAI.NumberTheory.Langlands.LieCompact
import OAI.NumberTheory.Langlands.WireSys.AttainedSub

/-!
# Embedding match via regular Lie stages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open CategoryTheory.Langlands

open scoped Ac


variable {C : Ac.{0}} [Tensor C] {R S T : WireSys C} {X : C}
  [S.Attained] [S.Independent] [S.HasTransverse] [WitnessAPI]
  (tails : Transverse.Tails S.mass)
  [T.Independent] {G : Type} [Group G] [TopologicalSpace G]
  {i : R.Emb S} {j : S.Emb T} {f : R.Emb T}
include tails

namespace SubRightAct

omit [S.Attained]
variable {a : S.SubRightAct G} [a.sub.sys.Attained]

private theorem faithful [IsCompactLie G] (ha : a.IsContinuous)
    (h : a.fix Set.univ ≤ i.image ((j.comp i).eqLocus f))
    (hi : Function.Injective a.action.act)
    (x : R.pred X) {z : S.pred X} (hz : a.sub.mem z) :
    ∃ g, dist (j (a.eval g z)) (f x) ≤ dist z (i x) := by
  borelize G
  obtain ⟨Y,hy,m,_,hm,hv⟩ := WitnessAPI.regular_sub tails a ha hi
  have hl : a.RegularLabel m := ⟨hy.symm ▸ zero_lt_one,hm,hv⟩
  exact match_regular ha hl h hy x hz

private theorem lie [IsCompactLie G] (ha : a.IsContinuous)
    (h : a.fix Set.univ ≤ i.image ((j.comp i).eqLocus f))
    (x : R.pred X) {z : S.pred X} (hz : a.sub.mem z) :
    ∃ g, dist (j (a.eval g z)) (f x) ≤ dist z (i x) := by
  have := a.action.isClosed_kernel ha
  let π := QuotientGroup.mk' a.action.kernel
  have hπ : Topology.IsQuotientMap π := QuotientGroup.isQuotientMap_mk _
  have hk : π.ker = _ := QuotientGroup.ker_mk' _
  have q := a.quotientAction_desc π hπ.surjective
  have : (a.desc π hπ.surjective).sub.sys.Attained := by rw [q.sub_eq hk.le]; infer_instance
  rw [← q.sub_eq hk.le] at hz
  obtain ⟨g,hg⟩ := faithful tails (ha.desc π hπ)
    (i := i) (j := j) (f := f)
    (by rwa [← q.fix_preimage Set.univ trivial, Set.preimage_univ])
    (q.inj hk) x hz
  obtain ⟨g,rfl⟩ := q.surjective g
  exact ⟨g, by rwa [q.eval g hz]⟩

private theorem lieStage [IsTopologicalGroup G]
    (ha : a.IsContinuous) (h : a.fix Set.univ ≤ i.image ((j.comp i).eqLocus f))
    (x : R.pred X) (p : LieQuotient G) {z : S.pred X}
    (hz : (a.fix p.kernel).mem z) :
    ∃ g, dist (j (a.eval g z)) (f x) ≤ dist z (i x) := by
  have q := a.quotientAction_desc p.proj.toMonoidHom p.proj_surjective
  have : (a.desc _ p.proj_surjective).sub.sys.Attained := by
    rw [← q.fix_ker]
    exact a.attained_fix _
  rw [← p.ker_proj, q.fix_ker] at hz
  obtain ⟨g,hg⟩ := lie tails (ha.desc _ p.isQuotientMap_proj)
    (i := i) (j := j) (f := f)
    (by rwa [← q.fix_preimage Set.univ trivial, Set.preimage_univ]) x hz
  obtain ⟨g,rfl⟩ := q.surjective g
  exact ⟨g, by rwa [q.eval g hz]⟩

end SubRightAct

namespace RightAct

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {a : S.RightAct G}

theorem match_single
    (ha : a.IsContinuous) (h : a.fix Set.univ ≤ i.image ((j.comp i).eqLocus f))
    (x : R.pred X) : ∃ g, j (a.act g (i x)) = f x := by
  have ht : a.Stable ⊤ := fun _ _ _ _ => trivial
  let b : S.SubRightAct G := ⟨⊤, a.restrict ht⟩
  have : b.sub.sys.Attained := Sub.attainClosed_top.attained
  have hb : b.IsContinuous := ha.restrict ht
  have e (g) {X} (p : S.pred X) : b.eval g p = a.act g p :=
    b.eval_of_mem _ trivial
  have ef (s) : b.fix s = a.fix s := by
    ext
    rw [SubRightAct.mem_fix, mem_fix]
    simp only [e]
    exact and_iff_right trivial
  rw [← ef] at h
  have iso := isometry_iff_dist_eq.mpr (j.dist_app (X := X))
  apply (isCompact_range (iso.continuous.comp (ha (i x)))).isClosed.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q,_,z,hz,d⟩ := ha.approx_lie_invariant ⊥ (by simp) (x := i x)
    (by intro g hg; rw [show g = 1 from hg, act_one_app]) (half_pos hε)
  rw [← ef] at hz
  obtain ⟨g,hg⟩ := SubRightAct.lieStage tails hb h x q hz
  rw [e, dist_comm z] at hg
  refine ⟨_,⟨g,rfl⟩,?_⟩
  rw [dist_comm, Function.comp_apply]
  refine (dist_triangle _ (j (a.act g z)) _).trans_lt ?_
  rw [Emb.dist_app, Emb.dist_app]
  linarith

end RightAct
end OAI.NumberTheory.Langlands.WireSys
