module

public import OAI.NumberTheory.Langlands.Plaque
public import OAI.NumberTheory.Langlands.AG.GD.Action.Equivariant.RelativeAction
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionTuple
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTap
public import OAI.NumberTheory.Langlands.AG.GD.NormalizeAction

/-!
# Palette for the full supported op on the room
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {i : R.I} (L : SlotLevel (S.profile i).word)

abbrev roomAct : (L.world R.p R.k R.σ).Action (prod.fst : Room L ⟶ _) :=
  (GD.Action.trivial _).rightConst S.auxiliary

lemma roomSteady : (roomAct L).gd.Steady prod.snd := rfl

abbrev stripAct := (L.ribbon R.p R.k R.σ).rightConst S.auxiliary

lemma strip_mark :
    (stripAct L).Equivariant (roomAct L) (GD.refl _) (mark L) where
  over _ := rfl
  act a y h := Prod.ext ((L.ribbon ..).app_act a y.1 h) rfl

abbrev hanging : (roomAct L).gd.Action (mark L) :=
  (strip_mark L).onRelative

abbrev Gallery := palette (mark L) Unit

abbrev selected := palette.cap (mark L) Unit

abbrev galleryAct := palette.action (hanging L) Unit

abbrev decoration : Gallery L ⟶ S.auxiliary :=
  palette.proj _ _ ≫ prod.snd

lemma steady : (galleryAct L).gd.Steady (decoration L) :=
  (roomSteady L).pre (galleryAct L).map

lemma strip_fst :
    (hanging L).Equivariant (L.ribbon R.p R.k R.σ) (roomAct L).map prod.fst where
  over _ := rfl
  act _ _ _ := rfl

/-! #### The raw realization. -/

variable {q : Eon} {a : ℕ} (h : q.Valid S a) (i : R.I)

abbrev sky : S.atlas q.l ⟶ Room (h.height i) :=
  prod.lift (h.path i) (S.trimmings h.fits)

abbrev skyMap : GD.Map (S.gd q.l) (roomAct (h.height i)).gd (sky h i) :=
  (roomAct _).liftMap (h.pathMap i) _ rfl (by
    intro _ b
    exact Prod.ext ((h.pathMap i).tgt b)
      (Space.hom_ext_iff.mp (S.trimmings_steady h.fits) _ b))

abbrev skyMark : h.piece i ⟶ Strip (h.height i) :=
  prod.lift (pb.fst ..) (pb.snd .. ≫ S.trimmings h.fits)

lemma sky_pb : IsPullback (skyMark h i) (h.project i) (mark _) (sky h i) := by
  refine .of_right ?_ ?_ (prod.map_fst_pb ..)
  · exact pb.isPullback ..
  · exact prod.hom_ext (pb.condition ..) rfl

lemma sky_equivariant : (h.ppAct i).Equivariant (hanging _) (skyMap h i) (skyMark h i) where
  over x := by exact Prod.ext x.property rfl
  act u x e := by
    -- the auxiliary coordinate of x is read via the projection to raw
    refine Prod.ext ((h.ppAct_side i).act u x e) ?_
    change (S.trimmings h.fits).app ((S.gd _).tgt.app u) =
      (S.trimmings h.fits).app ((h.project i).app x)
    rw [← e]
    exact (Space.hom_ext_iff.mp (S.trimmings_steady h.fits) _ u).symm

variable [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E]

lemma colorable : Colorable (mark L) :=
  (L.colorable R.p R.k R.σ).pull (prod.map_fst_pb ..)

/-- Natural palette map pulling the full chosen branch back to the raw node. -/
abbrev display : (h.reed i Unit).Y ⟶ Gallery (h.height i) :=
  palette.bank (colorable _) (sky_pb h i) Unit

abbrev displayMap :
    (h.reed i Unit).act.gd.Map (galleryAct _).gd (display h i) :=
  (Reed.repeatMap _).trans
    (palette.bank_equivariant (colorable _) _ (sky_equivariant h i) _).map

lemma display_selected :
    ptMap (display h i) ⁻¹' selected (h.height i) = h.band i Unit :=
  palette.cap_bank ..

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
