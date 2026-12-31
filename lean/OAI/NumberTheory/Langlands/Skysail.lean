module

public import OAI.NumberTheory.Langlands.Glide
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.DirSpace.Carrier
public import OAI.NumberTheory.Langlands.AG.EdgeEq

/-!
# Raw action on yacht payload

Lift the raw action to sail and yacht and show it respects the boundary
and per-panel edge sections. To transport the edge sections (sections
of tensor powers along several levels simultaneously), use a temporary
“scroll” bundling the lines too; reduces defeq costs a bit, though
still a relatively slow build.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space GD
variable {R : Roster}

namespace Shape
variable (S : Shape R)

abbrev shoots := fun j => (S.cotangent j).eqc
abbrev trunks := WP.family S.shoots
abbrev tree := DirSpace S.trunks

def treeDown : S.tree ⟶ DirSpace S.sailForms :=
  DirSpace.pullback S.sailForms (toPt (S.atlas 1))

lemma treeDown_pb : IsPullback S.treeDown (DirSpace.π _) (toPt _) (toPt _) :=
  DirSpace.isPullback S.sailForms (toPt (S.atlas 1))

def showTree : S.atlas 1 ×ₛ S.sailSpace ⟶ S.tree :=
  DirSpace.assemble (E := S.sailForms) prod.fst (prod.snd ≫ S.sailProj)

lemma showTree_pb : IsPullback S.showTree prod.snd S.treeDown S.sailProj :=
  .of_right (prod.isPullback ..) rfl S.treeDown_pb.flip

lemma showTree_pe : PerfectEquiv R.p S.showTree :=
  (PerfectEquiv.proj R.p _).base S.showTree_pb.flip

end Shape

open Shape
variable {S : Shape R}

namespace Fan
variable (f : Fan S)

abbrev canopy := DirSpace.peak f.w S.trunks
abbrev climb : f.canopy ⟶ S.tree := WP.π f.w _

def canopyDown : f.canopy ⟶ DirSpace.peak f.w S.sailForms :=
  WP.pullback f.w S.treeDown (DirSpace.flares _)

lemma canopyDown_pb :
    IsPullback f.canopyDown (DirSpace.peakProj f.w _) (toPt _) (toPt _) :=
  (WP.isPullback f.w S.treeDown (DirSpace.flares S.sailForms)).paste_vert S.treeDown_pb

abbrev rig : S.atlas 1 ×ₛ f.yacht ⟶ S.atlas 1 ×ₛ S.sailSpace :=
  prod.map (𝟙 _) f.toSail

def showCanopy : S.atlas 1 ×ₛ f.yacht ⟶ f.canopy :=
  WP.assemble (E := DirSpace.flares S.sailForms) (w := f.w)
    S.treeDown (f.rig ≫ S.showTree) (prod.snd ≫ f.yachtProj) rfl

lemma showCanopy_pb : IsPullback f.showCanopy prod.snd f.canopyDown f.yachtProj :=
  .of_right (prod.isPullback ..) rfl f.canopyDown_pb.flip

lemma showCanopy_pe : PerfectEquiv R.p f.showCanopy :=
  (PerfectEquiv.proj R.p _).base f.showCanopy_pb.flip

structure Skysail where
  wind : (S.gd 1).Action (prod.fst (Y := S.sailSpace))
  hull : (S.gd 1).Action (prod.fst (Y := f.yacht))
  windy : wind.Equivariant (DirSpace.action S.shoots) (refl _) S.showTree
  hully : hull.Equivariant (DirSpace.peakAction f.w S.shoots) (refl _) f.showCanopy
  equiv : hull.Equivariant wind (refl _) f.rig

lemma exists_skysail [ZariskiSep S.tree] [ZariskiSep f.canopy]
    [PerfectLocal R.p S.sailSpace] [PerfectLocal R.p f.yacht]
    [Zariski S.sailSpace] [Zariski f.yacht] :
    Nonempty f.Skysail := by
  obtain ⟨w, ew⟩ := (DirSpace.action S.shoots).exists_lift_perfect
    (g := prod.fst) S.showTree_pe rfl
  obtain ⟨h, eh⟩ := (DirSpace.peakAction f.w S.shoots).exists_lift_perfect
    (g := prod.fst) f.showCanopy_pe rfl
  refine ⟨⟨w, h, ew, eh, fun _ => rfl, ?_⟩⟩
  have e : h.Equivariant _ (refl _) (f.rig ≫ S.showTree) :=
    eh.trans (DirSpace.stage f.w S.shoots)
  have mo : w.Motion f.rig h.map := by
    refine ew.motion_of_monic ?_ (u' := h.map) rfl ⟨?_⟩
    · change ∀ {a b : pb (S.gd 1).src prod.fst ⟶ _}, _
      intro a b e
      exact (S.showTree_pe.hom _).injective e

    · rintro _ _ _ a ⟨rfl,rfl⟩
      exact (e.act _ _ a.2).symm
  intro _ a y h
  exact (mo.act (a := ⟨(a,y),h⟩) ⟨rfl,rfl⟩).symm

namespace Skysail
variable {f} (s : f.Skysail)

def takeThread {X : Space R.k} {G : GD X} (L : ELine G) : Eiger.Thread G L.val :=
  ⟨L.sheaf.act, L.sheaf.act_bij, L.sheaf.act_act, L.sheaf.map_act⟩

def plume (j : S.Panel) :
    Eiger.Thread s.wind.gd ((S.sailLine j).pull prod.snd) :=
  takeThread ((DirSpace.eO1 S.shoots j).pull s.windy.map)

def cloth : Eiger.Thread s.hull.gd (f.yachtLine.pull prod.snd) :=
  takeThread ((DirSpace.peakLine f.w S.shoots).pull s.hully.map)

lemma plume_q (j : S.Panel) {A} {x y} {a} (h : s.wind.gd.Edge (A := A) a x y) (z) :
    (S.sailQ j).app y.2 ((S.cotangent j).eqc.act (h.push s.wind.map) z) =
      (s.plume j).act h ((S.sailQ j).app x.2 z) :=
  rfl

def rise : Map s.hull.gd (DirSpace.topAct f.w S.shoots).gd f.showCanopy :=
  s.hully.map.trans ((DirSpace.action S.shoots).joinMap _)

lemma Uinv : s.cloth.line.sheaf.Inv (f.yachtU.pull prod.snd) := by
  intro _ _ _ _ h
  exact ((WP.eBoundary f.w _).app_act (h.push s.rise) 1).symm

def red (f : Fan S) (j : S.Panel) : (f.yachtEdge j).sheaf.Sec :=
  (WP.edgeLine f.w (DirSpace.O1 S.sailForms) j).pull f.yachtProj

lemma _root_.OAI.NumberTheory.Langlands.AG.WP.pull_edgeLine
    {k : Type} [CommRing k] {X Y : Space k} {I : Type} [Finite I]
    (w : WP.Weights I) (L : I → QC.Line X) (j : I) (g : Y ⟶ X) :
    (WP.edgeLine w L j).pull (WP.pullback w g _) =
      WP.edgeLine w (fun i => (L i).pull g) j :=
  WordTensor.pull_powerSec _ _ _ _ _

section

/- To transport invariant sections along several groupoids/actions
without costly definally-equal nested powers. -/

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}

structure Scroll (X : Space k) (n : ℕ) where
  L : QC.Line X
  M : QC.Line X
  t : ((L.dual.pow n).mul M).sheaf.Sec

namespace Scroll
variable {n : ℕ}

def pull (T : Scroll X n) (g : Y ⟶ X) : Scroll Y n :=
  ⟨_, _, (show ((((T.L.pull g).dual.pow n).mul (T.M.pull g))).sheaf.Sec from T.t.pull g)⟩

lemma chain {Z : Space k} (T : Scroll X n) (g : Y ⟶ X) (p : Z ⟶ Y) :
    (T.pull g).pull p = T.pull (p ≫ g) := rfl

inductive Rules (T : Scroll X n) (L M : ELine G) : Prop
  | mk (t) : T = ⟨L.val,M.val,t⟩ → ((L.dual.pow n).mul M).sheaf.Inv t → Rules T L M

lemma Rules.pull {T : Scroll X n} {L M : ELine G}
    (h : T.Rules L M) {g : Y ⟶ X} (u : Map H G g) :
    (T.pull g).Rules (L.pull u) (M.pull u) := by
  obtain ⟨t,rfl,h⟩ := h
  exact ⟨t.pull g,rfl,fun _ _ _ _ a => h (a.push u)⟩

lemma apply {L M : ELine G} {t}
    (h : (Scroll.mk (n := n) L.val M.val t).Rules L M) :
    ((L.dual.pow n).mul M).sheaf.Inv t := by

  obtain ⟨s,e,h⟩ := h
  cases e
  exact h

open WP WordTensor
variable {I : Type} [Finite I] (w : Weights I)

def edge (L : I → QC.Line X) (j : I) :
    Scroll (WP.space w (lines L)) (w.mult j) :=
  ⟨onSpace w L j, WP.line w _, edgeLine w L j⟩

lemma edge_pull (L : I → QC.Line X) (j : I) (g : Y ⟶ X) :
    (edge w L j).pull (WP.pullback w g _) =
    edge w (fun i => (L i).pull g) j :=
  congrArg (Scroll.mk _ _) (pull_edgeLine w L j g)

lemma edge_rules (E : I → ELine G) (j : I) :
    (edge w (linesVal E) j).Rules (eOnSpace w E j) (eLine w (eLines E)) :=
  ⟨_, rfl, fun _ _ _ _ h => act_edgeLine w E j h⟩

end Scroll
end

open Scroll

lemma red_canopy (f : Fan S) (j : S.Panel) :
    (edge f.w (DirSpace.O1 S.sailForms) j).pull f.canopyDown =
    edge f.w (DirSpace.O1 S.trunks) j :=
  edge_pull _ _ _ S.treeDown

def redScroll (f : Fan S) (j : S.Panel) : Scroll f.yacht (f.w.mult j) :=
  ⟨(S.sailLine j).pull f.toSail, f.yachtLine, red f j⟩

lemma red_eq (f : Fan S) (j : S.Panel) :
    redScroll f j = (edge f.w (DirSpace.O1 S.sailForms) j).pull f.yachtProj :=
  rfl

lemma rules (j : S.Panel) :
    ((redScroll f j).pull prod.snd).Rules ((s.plume j).line.pull s.equiv.map) s.cloth.line := by
  rw [red_eq, chain, ← f.showCanopy_pb.w, ← chain, red_canopy]
  exact (edge_rules f.w (DirSpace.eO1 S.shoots) j).pull s.rise

lemma Vinv (j : S.Panel) :
    ((((s.plume j).line.pull s.equiv.map).dual.pow (f.w.mult j)).mul s.cloth.line).sheaf.Inv
      ((red f j).pull prod.snd) := by
  apply Scroll.apply
  exact s.rules j

def wrap (jib : f.Jib) (hj : ∀ j, jib.V j = red f j) : f.Wrap where
  jib := jib
  wind := s.wind
  hull := s.hull
  equiv := s.equiv
  plume := s.plume
  plume_q := s.plume_q
  cloth := s.cloth
  Uinv := s.Uinv
  Vinv j := by
    unfold EdgeInvariant
    rw [hj]
    exact s.Vinv j

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Skysail

