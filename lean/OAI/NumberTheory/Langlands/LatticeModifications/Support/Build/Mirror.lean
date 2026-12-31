module

public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Build.Annex
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
import OAI.NumberTheory.Langlands.AG.ClosedMap
import OAI.NumberTheory.Langlands.AG.PerfectMorph
public import OAI.NumberTheory.Langlands.AG.PQP
import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.ChartBuild.Permanence
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

/-!
# Cutting ordinary model pairs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

open Gr
variable {A G : Space k} [Gr A] [Gr G]

variable (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]

namespace Build

open Langlands

variable [ChartedAPI k] [AmpleAPI]

lemma pair {s t : Set Y.Pt} (hy : PerfectQP Y)
    (cs : IsClosed s) (ct : IsClosed t) (le : s ⊆ t) :
    Nonempty (Pair p Y s t) := by
  have := hy.qcSepScheme
  obtain ⟨W, q, ⟨e⟩⟩ := (hy.red ct.isLocallyClosed).exists_model p
  let j := e.inv ≫ (Y.red t).ι
  have cj : ClosedImm j := (ClosedImm.of_isIso _).comp (closedImm_red ct)
  have ej : Set.range (ptMap j) = t := by
    rw [ptMap_comp', Set.range_comp, (show Function.Surjective (ptMap e.inv)
      from (ptHomeo e.symm).surjective).range_eq, Set.image_univ, range_red]
  let f := ptMap (perfection.proj p W)
  have he : IsHomeomorph f := (PerfectEquiv.proj p _).isHomeomorph
  let r := f '' (ptMap j ⁻¹' s)
  have cr : IsClosed r := he.isClosedMap _ (cs.preimage (continuous_ptMap _))
  have i := closedImm_red cr
  have := ChartBuild.qp_immersion i.immersion
  refine ⟨{ W₀ := _
            W := W
            incl := _
            incl_closed := i
            showIn := j
            show_closed := cj
            range := ej
            range₀ := ?_ }⟩
  have e0 : Set.range (ptMap ((W.red r).ι.perfection p)) = ptMap j ⁻¹' s := by
    apply (Set.image_injective.mpr he.injective)
    change ptMap _ '' _ = r
    rw [← Set.range_comp, ← ptMap_comp', Hom.perfection_proj, ptMap_comp', Set.range_comp,
      (PerfectEquiv.proj p _).isHomeomorph.surjective.range_eq, Set.image_univ, range_red]
  rw [ptMap_comp', Set.range_comp, e0, Set.image_preimage_eq_of_subset]
  rwa [ej]

variable [BM (Space k)] [ChowModelAPI k]

omit [AmpleAPI] [CharP k p] [IsAlgClosed k] in
lemma probe (x : PerfectQP X) : Good X := by
  have := x.qcSepScheme
  obtain ⟨p, _, _, _, W, q, ⟨e⟩⟩ := x
  exact (ChowModelAPI.good_iff p _).mpr
    ⟨inferInstance, W, q, e.inv, PerfectEquiv.of_isIso p _⟩

omit [AmpleAPI] in
include p in
omit [BM (Space k)] [ChowModelAPI k] in
lemma red (x : PerfectQP X) : Reduced X := by
  have := x.qcSepScheme
  have := x.local_perfect p
  exact PerfectLocal.reduced p

variable [PlotAPI k]

omit [AmpleAPI] in
include p in
lemma reflect {j : X ⟶ Y} (a : T ⟶ Y) (t : PerfectQP T) (c : ClosedImm j)
    (h : ∀ x, ptFn a x ∈ Set.range (ptFn j)) : ∃ b, b ≫ j = a := by
  have := probe t
  apply c.exists_lift (red p t)
  have u := (c.pt.isClosed_range.preimage (continuous_ptMap a)).isLocallyClosed.cstr
  rintro _ ⟨y, rfl⟩
  refine of_tr_sub isOpen_univ.isLocallyClosed.cstr u ?_ (Set.mem_univ y)
  · intro x _
    obtain ⟨z, r⟩ := h x
    exact ⟨ratPt z, congrArg ratPt r⟩

lemma helpers : Helper p k :=
  helper (pair p) (reflect p)

section
omit [AmpleAPI]

include p in
lemma detect_easy {f g : T ⟶ Y} (y : PerfectQP Y) (t : PerfectQP T)
    (e : ptFn f = ptFn g) : f = g := by
  have := y.qcSepScheme
  let r := pb.lift f g (show f ≫ toPt _ = g ≫ toPt _ from rfl)
  obtain ⟨b, h⟩ := reflect p r t (QcSepScheme.sep Y).diagonal (fun x => ⟨ptFn f x, by
    exact Subtype.ext (Prod.ext rfl (congrFun e x))⟩)
  have u : b = f := congrArg (· ≫ pb.fst _ _) h
  have v : b = g := congrArg (· ≫ pb.snd _ _) h
  exact u.symm.trans v

include p in
lemma detect [Good Y] {f g : T ⟶ Y} (t : PerfectQP T) (e : ptFn f = ptFn g) : f = g := by
  obtain ⟨W, q, m, h⟩ := good_model p Y
  have pq := q.perfection p
  have := pq.qcSepScheme
  have := ChowModelAPI.zariski Y
  have := t.local_perfect p
  obtain ⟨f, rfl⟩ := (h.hom T).2 f
  obtain ⟨g, rfl⟩ := (h.hom T).2 g
  have ef : f = g := detect_easy p pq t (funext fun x => (h _).1 (congrFun e x))
  rw [ef]

omit [CharP k p] [IsAlgClosed k] [ChartedAPI k] [ChowModelAPI k] in
lemma snow [Good X] [Good Y] {f : X ⟶ Y} (h : Frosty f) : IsHomeomorph (ptFn f) := by
  obtain ⟨p, _, _, _, h⟩ := h
  have emb : IsEmbedding (ptFn f) := by
    refine .of_comp (g := ratPt) ((rat_emb Y).continuous_iff.mpr ?_) (rat_cont Y) ?_
    · exact (continuous_ptMap f).comp (rat_cont X)
    · exact h.isHomeomorph.isEmbedding.comp (rat_emb X)
  exact isHomeomorph_iff_isEmbedding_surjective.mpr ⟨emb, (h _).2⟩

omit [CharP k p] [IsAlgClosed k] [PlotAPI k] [ChartedAPI k] in
lemma lift [Good X] [Good Y] {f : X ⟶ Y} (h : Frosty f)
    (t : PerfectQP T) (a : T ⟶ Y) : ∃ b, b ≫ f = a := by
  obtain ⟨p, _, _, _, h⟩ := h
  have := ChowModelAPI.zariski X
  have := ChowModelAPI.zariski Y
  have := t.local_perfect p
  exact (h.hom T).2 a

end

variable [EmbeddingAPI]

omit [CharP k p] [IsAlgClosed k] [PlotAPI k] [ChartedAPI k] in
lemma hull (X : Space k) [QP X] : Hullable X := by
  obtain ⟨_, l⟩ := (QP.quasiProjMap (X := X)).exists_ample .pt
  obtain ⟨_, _, v⟩ := l.exists_veryAmple (QP.finiteType X) .pt
  obtain ⟨d, j, i, _⟩ := v.exists_immersion
  have r : ProjMap (toPt (ProjSpace (pt k) (Fin d))) := by
    have e : toPt (ProjSpace (pt k) (Fin d)) = 𝟙 _ ≫ ProjSpace.π _ _ := rfl
    rw [e]
    exact ProjMap.of_closedImm (.of_isIso _)
  have := r.qp
  exact ⟨_, ChowModelAPI.qp_good _, j, i, r.proper.universallyClosed⟩

omit [PlotAPI k] in
include p in
lemma photo (X : Space k) [Good X] :
    ∃ (M : Space k) (f : M ⟶ X), PerfectQP M ∧ Frosty f ∧ Hullable M ∧ Separated (toPt M) := by
  obtain ⟨W, q, f, h⟩ := good_model p X
  have pq := q.perfection p
  have := pq.qcSepScheme
  refine ⟨_, f, pq, ⟨p, inferInstance, inferInstance, inferInstance, h⟩, ?_, QcSepScheme.separated⟩
  obtain ⟨P, g, j, i, u⟩ := hull W
  refine ⟨_, ChowModelAPI.good_perfection P, j.perfection p, ?_, ?_⟩
  · obtain ⟨_, _, _, c, o, rfl⟩ := i
    exact ⟨_, _, _, c.perfection p, o.perfection p, (Hom.perfection_comp ..).symm⟩
  · exact (PerfectEquiv.proj p _).universallyClosed.comp u

include p in
lemma fog : Fog k where
  plot := inferInstance
  qp := ChowModelAPI.qp_good
  hull := hull
  probe := probe
  photo := photo p
  snow := snow
  lift := lift
  detect := detect p

end OAI.NumberTheory.Langlands.LatticeModifications.Support.Build
