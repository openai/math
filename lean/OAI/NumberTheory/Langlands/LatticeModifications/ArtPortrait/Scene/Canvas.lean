module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Portrait
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Dune

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Twin
import OAI.NumberTheory.Langlands.AG.RedCore

/-! A chart for unframing, over a pole chart with a choice of badge. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O} {A B : R.Alg}

namespace Scene
variable (p : Scene Y D)

def raw (x : p.Frame A) : RootPt Y (core R.p A) := x.val

lemma mem (x : p.Frame A) : p.piece.Mem (p.raw x) := x.property

def actor (f : p.piece.gd.arr A) : S.Actor ⊤ (core R.p A) := f.val.actor

lemma fits (f : p.piece.gd.arr A) : (p.actor f).Fits 0 := f.val.fits

lemma raw_act {x y : p.Frame A} {f} (h : p.piece.gd.Edge f x y) :
    (p.raw x).act _ (p.fits f) = p.raw y := by
  obtain ⟨rfl,rfl⟩ := h
  have e : f.val.src = p.raw (p.piece.gd.src.app f) := f.edge.src
  rw [← e]
  exact f.edge.tgt

lemma spawn {x y : p.Frame A} {u : S.Actor ⊤ (core R.p A)} (h : u.Fits 0)
    (e : (p.raw x).act u h = p.raw y) :
    ∃ f, p.piece.gd.Edge f x y :=
  ⟨⟨x,y, ⟨p.raw x,u,h⟩,rfl,e⟩,rfl,rfl⟩

lemma badge_act {x y : p.Frame A} {f} (h : p.piece.gd.Edge f x y) :
    (p.raw x).badge.act _ (p.fits f) = (p.raw y).badge :=
  congrArg RootPt.badge (p.raw_act h)

lemma pole_eq {x y : p.Frame A} {f} (h : p.piece.gd.Edge f x y) :
    (p.raw x).badge.pole = (p.raw y).badge.pole := by
  rw [← p.badge_act h, Badge.pole_act]

lemma unique_arrow [S.DuneLaw] {x y : p.Frame A} {f g}
    (h : p.piece.gd.Edge f x y) (i : p.piece.gd.Edge g x y) : f = g := by
  apply GD.Restrict.Arrow.ext (h.src.trans i.src.symm) (h.tgt.trans i.tgt.symm)
  refine Reframe.Arrow.ext ?_ ((DuneLaw.relate _ _ (p.pole_eq h)).unique
    ⟨_,p.badge_act h⟩ ⟨_,p.badge_act i⟩)
  exact f.edge.src.trans ((congrArg p.raw (h.src.trans i.src.symm)).trans g.edge.src.symm)

lemma same [S.DuneLaw] {x y : p.Frame A} {f} (h : p.piece.gd.Edge f x y)
    (i : (p.raw x).badge = (p.raw y).badge) : x = y := by
  have e : p.actor f = 1 :=
    (DuneLaw.relate _ _ (p.pole_eq h)).unique ⟨_,p.badge_act h⟩ ⟨_, (Badge.act_one _).trans i⟩
  suffices z : ∀ u, u = 1 → ∀ hu, (p.raw x).act u hu = p.raw x from
    Subtype.ext ((z _ e _).symm.trans (p.raw_act h))
  rintro _ rfl hu
  exact RootPt.act_one _

abbrev Base := S.cores p.a

lemma inj : Function.Injective ((S.coreIncl p.a).app (A := A)) :=
  (Space.mono_iff_injective _).mp inferInstance A

def pole : p.Frame ⟶ p.Base.onCore R.p where
  app x := (p.mem x).pole.lift
  naturality φ x := by
    apply p.inj
    change (p.raw (p.Frame.map φ x)).badge.pole =
      (S.coreIncl p.a).app (p.Base.map (core.map R.p φ) _)
    erw [(S.coreIncl p.a).naturality]
    exact (p.raw x).badge.map_pole _

lemma fixed : Fixed p.piece.gd p.pole :=
  ⟨fun h => p.inj (p.pole_eq h)⟩

abbrev screen : p.s.space ⟶ O.sp := p.s.inc ≫ Y.map

lemma selected (x : p.Frame A) {u : S.Actor ⊤ (core R.p A)} (hu : u.Fits 0) :
    (Y.space.red p.s.set).mem ((p.raw x).act u hu).pt := by
  have h := hu.lower (show (O.level : ℕ∞) ≤ ⊤ from le_top)
  let a : Y.gd.arr (core R.p A) :=
    ⟨(p.raw x).pt, _, by rw [Y.input_zero]; exact h⟩
  have : IsReduced (core R.p A) := isReduced_of_pfrob_bij R.p _
  refine (mem_red_iff _).2 fun q => ?_
  have e := p.s.stable (point a q)
  rw [ptMap_point, ptMap_point] at e
  exact e.mp ((p.mem x).selected q)

variable [PerfectRing B R.p]

structure Canvas (p : Scene Y D) (B : R.Alg) [PerfectRing B R.p] where
  point : p.Base B
  badge : Badge S B
  pole : badge.pole = (S.coreIncl p.a).app point

namespace Canvas
variable {p} (c : Canvas p B)

abbrev location : Spec B ⟶ p.Base := ofPoint c.point

def glint : Spec B ⟶ O.sp := ofPoint (p.r.pick c.badge.inspector p.d)

lemma glint_at [PerfectRing A R.p] (φ : B ⟶ A) :
    p.r.pick (c.badge.map φ).inspector p.d = c.glint.app φ := by
  rw [← Badge.map_inspector, ← p.r.map]
  rfl

lemma pole_map [PerfectRing A R.p] (φ : B ⟶ A) :
    (c.badge.map φ).pole = (S.coreIncl p.a).app (c.location.app φ) := by
  rw [Badge.map_pole, c.pole, ← (S.coreIncl p.a).naturality]
  rfl

abbrev Work := pb p.screen c.glint

abbrev projection := pb.snd p.screen c.glint

def paint (w : c.Work (core R.p A)) : p.Frame A := by
  let φ : B ⟶ core R.p A := w.1.2
  let b := c.badge.map φ
  let x := w.1.1
  have i : p.r.pick b.inspector p.d = Y.map.app x.val := (c.glint_at φ).trans w.2.symm
  exact ⟨⟨b,x.val,
    (p.r.base b.inspector p.d).symm.trans (congrArg O.spBase.app i)⟩,
    ⟨by
      change S.PoleBound (c.badge.map φ).pole p.a
      rw [c.pole_map]
      exact fun j => ((c.location.app φ).1 j).property,
      i, red_subset x.property⟩⟩

def seat : c.Work.onCore R.p ⟶ p.Frame where
  app := c.paint
  naturality φ w := Subtype.ext (RootPt.ext (c.badge.map_comp w.1.2 (core.map R.p φ)) rfl)

variable [S.DuneLaw]

/-- Local trivialization of unframing. -/
def sitter : Sitter p.fixed c.location c.projection where
  seat := c.seat
  pullback := sit c.seat
    (by
      ext A w : 2
      apply p.inj
      exact c.pole_map _)
    (by
      intro A w w' i f h
      have e := p.same h (congrArg (c.badge.map ·) i)
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun x => (p.raw x).pt) e)) i))
    (by
      intro A x φ eq
      obtain ⟨u,hu,e⟩ := (DuneLaw.relate (p.raw x).badge (c.badge.map φ)
        ((congrArg (S.coreIncl p.a).app eq).trans (c.pole_map _).symm)).exists
      let y := (p.raw x).act u hu
      have eb : y.badge = c.badge.map φ := e
      have i : p.r.pick y.badge.inspector p.d = Y.map.app y.pt :=
        (p.raw x).event_subset_act _ u hu (p.mem x).event
      erw [eb, c.glint_at] at i
      exact ⟨⟨(⟨y.pt,p.selected x hu⟩,φ), i.symm⟩, rfl, p.spawn hu (RootPt.ext e rfl)⟩)

end Canvas

end Scene

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
