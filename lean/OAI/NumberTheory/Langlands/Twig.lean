module

public import OAI.NumberTheory.Langlands.Steam
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.ECy.Top

/-! Thin leaves are mini-étale over raw supports. -/

public section

namespace OAI.NumberTheory.Langlands.AG

open LatticeModifications
open Space _root_.CategoryTheory Set Cup

variable {k : Type} [Field k] [ChartDimAPI k] {X Y O : Space k}

lemma Cup.Thin.factor_open {G : GD O} {d} (bed : G.Bed d)
    {f : X ⟶ O} (hx : Thin G d f) {g : Y ⟶ O} (hy : Thin G d g)
    {a : X ⟶ Y} (e : a ≫ g = f) :
    OpenImm a := by
  classical
  subst f
  have ha := hx.closed.of_comp (PQPProper.of_closedImm hy.charted bed.charted hy.closed).separated
  refine hy.charted.open_of_closedImm ha ?_
  have sd := Slim.range hy.charted bed.charted hy.dim g
  have cl := hy.closed.pt.isClosed_range
  obtain ⟨n,t,e,ht,-⟩ := bed.split cl hy.stable (sd.dim_red bed.charted cl)
  let s := range (ptMap (a ≫ g))
  have cs : IsClosed s := hx.closed.pt.isClosed_range
  let D := {i // Disjoint (t i) s}
  have : range (ptMap a) = (ptMap g ⁻¹' (⋃ i : D, t i.val))ᶜ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x,rfl⟩ p
      obtain ⟨i,h⟩ := mem_iUnion.mp p
      exact disjoint_left.mp i.prop h ⟨_,ptMap_comp a g x⟩
    intro y h
    obtain ⟨i,hi⟩ := mem_iUnion.mp (e.le (mem_range_self y))
    have hit : (t i ∩ s).Nonempty :=
      not_disjoint_iff_nonempty_inter.mp (fun q => h (mem_iUnion.mpr ⟨⟨i,q⟩,hi⟩))
    rw [← bed.minimal (ht i) ((ht i).closed.inter cs)
      ((ht i).stable.inter hx.stable) inter_subset_left hit] at hi
    obtain ⟨_,x,h⟩ := hi
    exact ⟨x,hy.closed.pt.injective ((ptMap_comp ..).symm.trans h)⟩
  rw [this]
  exact ((isClosed_iUnion_of_finite fun i : D => (ht i).closed).preimage
    (continuous_ptMap g)).isOpen_compl

variable [ChowBM k] [Biv (Space k)] [ChartChow k] [Wall.Reading.Steam k]
  [ECyAPI k]

lemma ECy.pull_positive_steam (hx : Charted X) (hy : Charted Y)
    {u : Y ⟶ X} (hu : MiniEtale u) {d} (hd : DimLE X d)
    {z : ECy X d} (hz : Positive z) :
    Positive (pull u z) := by
  obtain ⟨V,v,hv,s⟩ := hy.atlas
  refine Positive.of_eval hy (Wall.Reading.Steam.dim hx hy hu hd) hv
    (.of_surjective s) ?_
  have e : eval v (pull u z) = eval (v ≫ u) z := by
    have q := congrArg (eval (𝟙 V))
      (Wall.Reading.Steam.pull_comp (.of_etale hv.etale) hu z)
    rwa [eval_pull hv.etale hv.domain.chart,eval_pull (hu hv).etale hv.domain.chart,
      Category.id_comp,Category.id_comp] at q
  rw [e]
  exact hz.eval hx hd (hu hv)

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

open Langlands
open Langlands.AG Space _root_.CategoryTheory Set

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k]
  [ChartDimAPI R.k] [Steam R.k] [RiseAPI R]
  {S : Shape R} [S.BedAPI] {O : Layer S} [NeZero O.level]
  {X Y : Space R.k} {f : X ⟶ O.sp} {g : Y ⟶ S.atlas O.level}

lemma twig (ho : O.Valid) (hx : Cup.Thin O.spAct.gd (S.overhead O.level) f)
    (hy : Cup.Thin (S.gd O.level) (S.overhead O.level) g)
    {a : X ⟶ Y} (e : a ≫ g = f ≫ O.spBase) :
    MiniEtale a := by
  have s := pb.isPullback O.spBase g
  have hu := Steam.base (S.bed _).charted ho.bed.charted ho.stem hy.charted s
  have hz := ho.bed.charted.pullback hy.charted (S.bed _).charted s
  have ht : Cup.Thin O.spAct.gd (S.overhead O.level) (pb.fst O.spBase g) := by
    refine ⟨hz,Steam.dim hy.charted hz hu hy.dim,
      ChartedAPI.closed_base hy.closed s.flip,?_⟩
    rw [s.range_ptMap]
    exact hy.stable.preimage O.spBaseMap
  have op := hx.factor_open ho.bed ht (s.lift_fst f a e.symm)
  exact s.lift_snd f a e.symm ▸ (MiniEtale.of_etale op.etale).comp hu

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
