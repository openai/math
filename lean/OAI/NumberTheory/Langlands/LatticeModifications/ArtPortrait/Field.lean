module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Fiber
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polarized
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

import OAI.NumberTheory.Langlands.AG.Affine

/-! The relative polar on the portrait. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

def Descent : Prop :=
  ∀ {k : Type} [Field k] {X Y : Space k} {G : GD X}
    {f : X ⟶ Y} (F : G.Map (GD.discrete Y) f),
    ZarSurj f → Honest G f → Function.Bijective (EPic.pull F)

section

variable {k : Type} [Field k] {X Y Z : Space k} {H : GD Y} {I : GD Z}

def atSite (H : GD Y) (f : X ⟶ Y) :=
  EPic.pull (GD.fromDiscrete H f)

private lemma map_ext {f : X ⟶ Y} (F F' : GD.Map (GD.discrete X) H f) :
    F = F' := by
  have : F.arr = F'.arr := by
    ext A a
    exact (F.map_id a).trans (F'.map_id a).symm
  cases F; cases F'; cases this; rfl

lemma atSite_pull {g : Y ⟶ Z} (f : X ⟶ Y) (G : H.Map I g) (l : EPic I) :
    atSite H f (EPic.pull G l) = atSite I (f ≫ g) l := by
  rw [atSite, atSite, ← EPic.pull_comp]
  exact congrArg (fun F => EPic.pull F l) (map_ext _ _)

lemma atSite_step (f : X ⟶ Y) (g : Y ⟶ Z) (l : EPic I) :
    atSite _ f (atSite I g l) = atSite I (f ≫ g) l :=
  atSite_pull f (GD.fromDiscrete I g) _

lemma Descent.core (d : Descent) (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [IsPerfect p X] [QcSepScheme X] :
    Function.Injective (atSite (GD.discrete _) (X.coreProj p)) := by
  refine (d _ PerfectLocal.zarEquiv.surj ?_).1
  intro A x y eq
  obtain rfl := core_injective p QcSepScheme.separated.diagonal.affine A eq
  exact ⟨x,⟨rfl,rfl⟩,fun _ h => h.src⟩

end

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O} {A B : R.Alg}

namespace Scene
variable (p : Scene Y D)

variable [S.DuneLaw] [AmpleAPI] [ChartedAPI R.k] [QcSepScheme p.Base]

lemma relative (desc : Descent) (g : Gallery S) (v : Y.Valid) (L : ELine Y.gd)
    (a : RelAmple Y.map L.val)
    (M : ELine (GD.discrete p.Plate))
    (e : EPic.pull (relay p.piece.gd) M.cls = EPic.pull p.piece.mapGD L.cls) :
    RelAmple p.fixed.folio M.val := by
  have b : PerfectQP p.Base := g.loci _
  have := b.charted.isPerfect R.p
  refine RelAmple.of_local (relZariski _) fun x => ?_
  obtain ⟨B,h,c,o,r⟩ := p.canvas b x
  refine ⟨Spec B, c.location,o,r,?_⟩
  have w : PQPProper c.projection := (p.screen_proper v).base (pb.isPullback _ _)
  have t : PerfectQP c.Work := w.rep.domain (b.openImm o)
  have := t.qcSepScheme
  have := t.charted.isPerfect R.p
  have := o.isPerfect R.p
  obtain ⟨i,u,j⟩ := c.sitter.chart
  let f := pb.fst p.fixed.folio c.location
  let a' := pb.fst p.screen c.glint
  let t' := a' ≫ p.s.inc
  have u' : c.Work.coreProj R.p ≫ t' = c.sitter.seat ≫ p.piece.map := by
    ext A w : 2
    exact t'.naturality ..
  have eq : atSite _ (i.hom ≫ f) M.cls = atSite _ t' L.cls := by
    apply desc.core R.p
    rw [atSite_step, atSite_step, u,u', ← atSite_pull _ (relay p.piece.gd),
      ← atSite_pull _ p.piece.mapGD, e]
  have eq' : atSite _ f M.cls = atSite _ (i.inv ≫ t') L.cls := by
    rw [← atSite_step, ← eq, atSite_step, Iso.inv_hom_id_assoc]
  obtain ⟨q⟩ := ((ELine.cls_eq_iff (M.pull (GD.fromDiscrete _ f))
    (L.pull (GD.fromDiscrete _ (i.inv ≫ t')))).mp eq')
  have closed : ClosedImm p.s.inc := v.charted.red_closed p.s.closed
  have pa : RelAmple p.screen (L.val.pull p.s.inc) := a.pull closed.affine.quasiAffine
  have pa' : RelAmple c.projection ((L.val.pull p.s.inc).pull a') :=
    pa.base (pb.isPullback ..)
  have pa'' := pa'.pull (Affine.of_isIso i.inv).quasiAffine
  rw [← j, Iso.inv_hom_id_assoc] at pa''
  exact pa''.of_iso ((EQC.forget _).mapIso q.symm)

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
