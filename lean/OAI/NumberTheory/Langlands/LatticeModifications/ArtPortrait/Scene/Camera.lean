module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Scene.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Spell
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.AG.WeakCone

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dispatch
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer

/-! On each portrait we can visit a sufficiently high-level marked atlas. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O} {A B : R.Alg}

namespace Scene
variable (p : Scene Y D)

open MarkerPiece

variable (Y) (m : ℕ∞)

def upper : frames Y ⟶ S.atlas m where
  app x := x.badge.low m
  naturality φ x := x.badge.low_map φ m

lemma equivariant_upper : (action Y).Equivariant (S.atlasAct m) (upper Y m) where
  le := le_top
  inputs _ := rfl
  action _ x _ := x.badge.low_act ..

variable {Y m} {q : Eon} (h : q.Valid S p.a)

abbrev outfit := S.deliver h.fits h.sign_safe

abbrev set := (outfit p h).gd

abbrev lens : h.sign ⟶ p.Base := S.target _ _ _

def tagProp (x : p.Frame A) : h.sign (core R.p A) :=
  (p.raw x).badge.stamper q.t h.fits (p.pole.app x) rfl

lemma seals (x : p.Frame A) : (p.raw x).badge.Seals (tagProp p h x) :=
  Badge.seals_stamper ..

def tag : p.Frame ⟶ h.sign.onCore R.p where
  app := p.tagProp h
  naturality φ x := (p.seals h _).ext ((p.seals h x).map _) (p.pole.naturality φ x)

private lemma slide (a : p.piece.gd.arr A) :
    (p.outfit h).act ((p.raw a.left).badge.arrow _ (p.fits a) q.l)
      ((tag p h).app a.left) (p.seals h _).low =
      (tag p h).app a.right := by
  refine ((p.seals h a.left).act h.sign_safe _ (p.fits a)).ext ?_ ?_
  · rw [p.badge_act (x := a.left) (y := a.right) ⟨rfl,rfl⟩]
    exact p.seals h _
  · erw [Shape.target_deliver]
    exact p.fixed.inv (a := a) ⟨rfl,rfl⟩

def take : p.piece.gd.Map ((p.set h).onCore R.p) (p.tag h) where
  arr := {
    app a := ⟨((equivariant_upper Y q.l).map.arr.app a.val, (p.tag h).app a.left),
      congrArg (upper Y q.l).app a.edge.src⟩
    naturality φ a := Subtype.ext (Prod.ext ((equivariant_upper Y q.l).map.arr.naturality ..)
      ((p.tag h).naturality ..))
  }
  src _ := rfl
  tgt a := by
    change (p.outfit h).act ((equivariant_upper Y q.l).map.arr.app a.val) ((p.tag h).app a.left)
      (congrArg (upper Y q.l).app a.edge.src) = _
    refine Eq.trans ((p.outfit h).act_congr ?_ rfl) (p.slide h a)
    exact Reframe.Arrow.ext (congrArg (upper Y q.l).app a.edge.src) rfl
  comp a b e := Subtype.ext (Prod.ext ((equivariant_upper Y q.l).map.comp _ _
    ((a.edge.tgt.trans (congrArg p.raw e)).trans b.edge.src.symm)) rfl)

def sit := (p.take h).trans ((p.set h).coreProj R.p)

private lemma through (x : EPicR (S.gd q.l)) :
    EPicR.pull (p.sit h) (EPicR.pull (p.outfit h).map x) =
    EPicR.pull p.piece.forgetGD (EPicR.pull (equivariant_upper Y q.l).map x) := by
  rw [← EPicR.pull_comp, ← EPicR.pull_comp]
  refine DFunLike.congr_fun (pull_eq_of_arr ?_ ?_) _
  · ext A y : 2
    exact ((upper Y q.l).naturality (core.proj R.p A) (p.raw y)).symm
  · ext A a : 2
    exact ((equivariant_upper Y q.l).map.arr.naturality (core.proj R.p A) a.val).symm

lemma price {m : ℕ∞} (l : m ≤ q.l) (b : m ≤ O.level) (x : EPicR (S.gd m)) :
    EPicR.pull (p.sit h)
      (EPicR.pull (p.outfit h).map (EPicR.pull (S.forgetMap l) x)) =
    EPicR.pull p.piece.mapGD (EPicR.pull (Y.lowMap b) x) := by
  rw [p.through]
  change _ = EPicR.pull (p.piece.forgetGD.trans (equivariance Y).map) _
  rw [EPicR.pull_comp]
  refine congrArg _ ?_
  unfold forgetMap Special.lowMap
  rw [← EPicR.pull_comp, ← EPicR.pull_comp, ← Reframe.Equivariant.gd_trans,
    ← Reframe.Equivariant.gd_trans]
  suffices e : upper Y q.l ≫ S.forget l = projection Y ≫ Y.low b from
    DFunLike.congr_fun (pull_eq_of_arr e (Reframe.Equivariant.gd_congr _ _ e)) _
  ext A y : 2
  exact (y.badge.forget_low l).trans
    ((y.badge.forget_low b).symm.trans (congrArg _ y.low))

def eye : (p.set h).Map (GD.discrete p.Base) (p.lens h) where
  arr := (p.set h).src ≫ p.lens h
  src _ := rfl
  tgt a := (Shape.target_deliver _ _ _ _ a.2).symm
  comp _ _ e := congrArg (p.lens h).app ((p.set h).src_comp _ _ e)

variable [Zariski p.Base]

abbrev axis := GD.fromDiscrete (GD.discrete p.Base) p.fixed.folio

lemma spot (x : EPicR (GD.discrete p.Base)) :
    EPicR.pull (p.sit h) (EPicR.pull (p.eye h) x) =
    EPicR.pull (relay p.piece.gd) (EPicR.pull p.axis x) := by
  have eq (A : R.Alg) (y : p.Frame A) :
      (p.lens h).app (h.sign.map (core.proj R.p A) (p.tagProp h y)) =
        p.fixed.folio.app (p.hang.app y) :=
    ((p.lens h).naturality ..).trans (p.fixed.folio_publish _).symm
  rw [← EPicR.pull_comp, ← EPicR.pull_comp]
  refine DFunLike.congr_fun (pull_eq_of_arr ?_ ?_) _
  · ext A y : 2; exact eq A y
  · ext A a : 2; exact eq A a.left

/-- The only connection to Arbor needed. -/
def Day : Prop :=
  ∃ (q : Eon) (h : q.Valid S p.a) (l : (1 : ℕ∞) ≤ q.l) (x : EPicR (S.gd 1)),
    EPicR.pull (p.outfit h).map (EPicR.pull (S.forgetMap l) x) ∈ (p.set h).positive

lemma surpass (d : Day p) (high : (1 : ℕ∞) ≤ O.level)
    (c : EPicR (GD.discrete p.Base)) :
    ∃ y : EPicR Y.gd, EPicR.pull p.piece.mapGD y -
      EPicR.pull (relay p.piece.gd) (EPicR.pull p.axis c) ∈ p.piece.gd.weak := by
  obtain ⟨q,h,l,x,xpos⟩ := d
  obtain ⟨r,_,b⟩ := xpos (-EPicR.pull (p.eye h) c)
  refine ⟨r • EPicR.pull (Y.lowMap high) x, ?_⟩
  rw [sub_eq_add_neg, map_smul, ← p.price h l, ← p.spot h, ← map_smul,
    ← map_neg, ← map_add]
  exact GD.weak_pull (p.sit h) b

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
