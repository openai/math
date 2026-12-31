module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.ELine.Line
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PanelGeo

import OAI.NumberTheory.Langlands.LatticeModifications.ChainOps
import OAI.NumberTheory.Langlands.AG.RelativeProp
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.Ample

/-!
# Building a linearizable ample line on paths
-/

open CategoryTheory
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} {k : Type} [Field k]
    [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E]
    [AmpleAPI] [Grass.API] [ChartedAPI k]

omit [AmpleAPI] [Grass.API] in
private lemma affPE {Y X : Space k} [IsScheme X] {f : Y ⟶ X} (y : PerfectQP Y)
    (e : PerfectEquiv p f) : Affine f := by
  have := y.qcSepScheme
  have := y.charted.isPerfect p
  have g : perfection.homLift p f ≫ perfection.proj p X = f := perfection.homLift_proj ..
  have := ((show PerfectEquiv p _ from g.symm ▸ e).of_comp_right
    (PerfectEquiv.proj p X)).isIso
  rw [←g]
  exact (BaseStable.of_iso Affine _).comp (perfection.affine_proj ..)

namespace chain

variable (p k) (s : Step n E)

omit [Finite E] [AmpleAPI] [Grass.API] [ChartedAPI k] in
private lemma redFinite : (latSpace.red p k n s.factor).IsFinite :=
  fun _ x => ((latSpace.hasRank_red ..).isBundle x).finite

private lemma rep : PQPRep (src p k [s]) := by
  have := panel_iso p k s
  have v := (PQPRep.of_isIso (perfection.homLift p (panel p k s))).comp
    (((Grass.projMap (redFinite p k s) s.grRank).pqpProper p).rep.comp
    (PQPRep.of_isIso (perfection.proj ..)))
  rwa [Hom.perfection_proj, perfection.homLift_proj_assoc,panel_π] at v

@[expose] public def ivy : QC.Line (chain p k [s]) :=
  (panel.quotient_rank ..).det

private def tone :
    ((Grass.pluckerLine _ _).pull (panel p k s)).sheaf ≅ (ivy p k s).sheaf :=
  (QC.exteriorFunctor _ s.grRank).mapIso
    (Grass.liftIso _ _ (panel.quotient_rank ..) _ (panel.surjective_project ..))

variable {p k s} {B U Y : Space k}
  {f : Y ⟶ chain p k [s]} {v : Y ⟶ B} {b : B ⟶ latSpace p k n E}

private lemma trellis (qp : PerfectQP B)
    (r : IsPullback f v (src ..) b) :
    RelAmple v ((ivy p k s).pull f) := by
  let π := Grass.π (latSpace.red p k n s.factor) s.grRank
  let a : Y ⟶ pb π b := pb.lift (f ≫ panel p k s) v r.w
  let j := pb.isPullback π b
  have square : IsPullback f a (panel ..) (pb.fst π b) :=
    IsPullback.of_bot r rfl j
  have := qp.qcSepScheme
  have := ((Grass.representable_π ..).base j).scheme
  have qa := affPE (rep p k s r qp) ((panel_pe p k s).base square)
  exact (((Grass.relAmple_pluckerLine (redFinite p k s) s.grRank).base j).pull
    qa.quasiAffine).of_iso ((QC.pull f).mapIso (tone p k s))

@[expose] public def Bloom (G : GD U) (q : U ⟶ B) : Prop :=
  PerfectQP B ∧ ∃ (L : QC.Line B) (N : ELine G), Ample L ∧ L.pull q = N.val

private lemma leaf {G : GD U} (q : U ⟶ Y)
    (r : IsPullback f v (src ..) b) (hb : Bloom G (q ≫ v))
    (x : ∃ N : ELine G, (ivy p k s).pull (q ≫ f) = N.val) :
    Bloom G q := by
  obtain ⟨qp,L,M,a,e⟩ := hb
  obtain ⟨d,amp⟩ := ((trellis qp r).eventually_ample a).exists
  obtain ⟨N,i⟩ := x
  refine ⟨rep p k s r qp, _,N.mul (M.pow d),amp,?_⟩
  change ((ivy p k s).pull (q ≫ f)).mul ((L.pull (q ≫ v)).pow d) = _
  rw [e,i]; rfl

variable {w : List (Step n E)}

@[expose] public def Vine (G : GD U) (q : U ⟶ chain p k w) : Prop :=
  ∀ s (a : chain p k w ⟶ chain p k [s]) i j,
    a ≫ src .. = vertex p k w i → a ≫ tgt .. = vertex p k w j →
      ∃ N : ELine G, (ivy p k s).pull (q ≫ a) = N.val

public lemma bloom {G : GD U} (q : U ⟶ Y) (w : List (Step n E))
    {g : Y ⟶ chain p k w}
    (r : IsPullback g v (src ..) b) (hb : Bloom G (q ≫ v))
    (x : Vine G (q ≫ g)) : Bloom G q := by
  induction w generalizing B with
  | nil =>
    have := r.isIso_snd_of_isIso
    obtain ⟨qp,L,M,a,e⟩ := hb
    exact ⟨.of_iso (asIso v) qp, _,M,a.pull_affine (BaseStable.of_iso _ v),e⟩
  | cons s w ih =>
    let d := pb.isPullback (src p k [s]) b
    let y : Y ⟶ pb (src p k [s]) b := pb.lift (g ≫ left p k [s] w) v r.w
    have l : IsPullback g y (left p k [s] w) (pb.fst _ _) :=
      .of_bot r rfl d
    refine ih (l.paste_horiz (isPullback p k [s] w).flip)
      (leaf (q ≫ y) d hb (x _ (left p k [s] w) 0 1 (vertex_zero ..).symm rfl)) ?_
    intro t a i j e f
    exact x t (right p k [s] w ≫ a) (1+i) (1+j)
      (by rw [Category.assoc,e];rfl) (by rw [Category.assoc,f];rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.chain
