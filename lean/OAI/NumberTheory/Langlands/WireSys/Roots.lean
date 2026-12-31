module

public import OAI.CategoryTheory.Langlands.WitnessAPI.WitnessAPI
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActContinuous
public import OAI.NumberTheory.Langlands.WireSys.Emb.RootGen
import OAI.NumberTheory.Langlands.CocycleBalance
import OAI.NumberTheory.Langlands.WireSys.ActKernel
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.RegularLabel.RegularLaw
import OAI.NumberTheory.Langlands.WireSys.RegularOrbitExt
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.SubFixAttained
import OAI.NumberTheory.Langlands.LieCompact
import OAI.NumberTheory.Langlands.WireSys.RightAct.IsContinuous.LieFix

/-!
# Compact actions are generated over invariants by roots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open CategoryTheory.Langlands

open scoped Ac


variable {C : Ac.{0}} [Tensor C] {R S T : WireSys C} {X : C}
  [S.Attained] [S.Independent] [S.HasTransverse] [WitnessAPI]
  (tails : Transverse.Tails S.mass)

include tails
variable [R.Complete] {f : R.Emb S} {U : S.Sub} {G : Type} [Group G] [TopologicalSpace G]

namespace SubRightAct

private theorem faithful [IsCompactLie G]
    {a : S.SubRightAct G} [a.sub.sys.Attained]
    (ha : a.IsContinuous) (hi : Function.Injective a.action.act)
    (h : a.fix Set.univ ≤ f.range) (hu : U.AttainClosed) (hc : f.Captures U) :
    a.sub ≤ U := by
  borelize G
  obtain ⟨X,hx,m,_,hm,hv⟩ := WitnessAPI.regular_sub tails a ha hi
  have pos : 0 < S.mass X := hx.symm ▸ zero_lt_one
  have hl : a.RegularLabel m := ⟨pos,hm,hv⟩
  obtain ⟨p,hp⟩ := f.hasLabel_range.mp (hl.edge_fixed.mono h)
  have hs : S.Splits X (f.label p) m := hp
  have hb := f.label_balanced.mp (hs.balanced pos hl.haar_law)
  exact hl.generate ha (hc.root hb hs) hu (h.trans hc.base)

private theorem lie [IsCompactLie G]
    {a : S.SubRightAct G} [a.sub.sys.Attained]
    (ha : a.IsContinuous)
    (h : a.fix Set.univ ≤ f.range) (hu : U.AttainClosed) (hc : f.Captures U) :
    a.sub ≤ U := by
  have := a.action.isClosed_kernel ha
  let π := QuotientGroup.mk' a.action.kernel
  have hπ : Topology.IsQuotientMap π := QuotientGroup.isQuotientMap_mk _
  have hk : π.ker = _ := QuotientGroup.ker_mk' _
  have q := a.quotientAction_desc π hπ.surjective
  have : (a.desc π hπ.surjective).sub.sys.Attained := by rw [q.sub_eq hk.le]; infer_instance
  rw [← q.sub_eq hk.le]
  exact faithful tails (ha.desc π hπ) (q.inj hk)
    (by rwa [← q.fix_preimage Set.univ trivial, Set.preimage_univ]) hu hc

private theorem lieStage [IsTopologicalGroup G]
    {a : S.SubRightAct G} [a.sub.sys.Attained]
    (ha : a.IsContinuous)
    (h : a.fix Set.univ ≤ f.range) (hu : U.AttainClosed) (hc : f.Captures U)
    (p : LieQuotient G) :
    a.fix p.kernel ≤ U := by
  have q := a.quotientAction_desc p.proj.toMonoidHom p.proj_surjective
  have : (a.desc _ p.proj_surjective).sub.sys.Attained := by
    rw [← q.fix_ker]
    exact a.attained_fix _
  rw [← p.ker_proj, q.fix_ker]
  exact lie tails (ha.desc _ p.isQuotientMap_proj)
    (by rwa [← q.fix_preimage Set.univ trivial, Set.preimage_univ]) hu hc

end SubRightAct

namespace RightAct

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

theorem rootGen {a : S.RightAct G} (ha : a.IsContinuous)
    (h : a.fix Set.univ ≤ f.range) : f.RootGen := by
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
  intro U hu hc
  have le (p : LieQuotient G) : a.fix p.kernel ≤ U := by
    rw [← ef]
    exact SubRightAct.lieStage tails hb (by rwa [ef]) hu hc p
  apply top_unique
  intro X x _
  apply (hu.metricClosed X).closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q,_,y,hy,d⟩ := ha.approx_lie_invariant ⊥ (by simp) (x := x)
    (by intro g hg; rw [show g = 1 from hg, act_one_app]) hε
  exact ⟨y, le q hy, d⟩

end RightAct
end OAI.NumberTheory.Langlands.WireSys
