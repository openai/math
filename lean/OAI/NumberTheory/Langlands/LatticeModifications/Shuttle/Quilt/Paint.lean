module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Panels
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Cabinet

/-!
# Packets and paint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac
-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false

open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

open DG Probe

variable [Db.Law] [RoofLaw] [BUP.Law] [U.CI]

def Clear (U : UFrame I) (v : Viewer M) (x : Post M) := Light (peek U v x)

abbrev vista (U : UFrame I) (v : Viewer M) :=
  (harbor U (LampYear v)).sky

abbrev field (U : UFrame I) (v : Viewer M) := night U (LampYear v)

structure Print (U : UFrame I) (v : Viewer M) (p : Post M) (X : (vista U v).Obj) where
  clear : Clear U v p
  dye : (field U v).obj (peek U v p) ≅ X

variable {p q x y : Post M} {X Y : (vista U v).Obj}

def Stroke (b : Print U v p X) (c : Print U v q Y) (f : Link v p q) (u : X ⟶ Y) : Prop :=
  (field U v).map (fire U f) ≫ c.dye.hom = b.dye.hom ≫ u

namespace Album
variable (a : Album U v)

abbrev window (x p : Post M) :=
  (read (a.look x)).obj (a.page p)

@[no_expose] def exhibit (h : a.Staked x) (b : Print U v (p.mul x) X) :
    (field U v).obj (a.window x p) ≅ X :=
  (field U v).mapIso (a.panel h p).clasp ≪≫ b.dye

lemma exhibit_cash (h : a.Staked x) (b : Print U v (p.mul x) X) :
    Cash (harbor U (LampYear v)) ((field U v).obj (a.window x p)) :=
  b.clear.foam.cash.stays ((field U v).mapIso (a.panel h p).clasp).symm

variable {a} {h : a.Staked x} {k : a.Staked y} {u : X ⟶ Y}
variable {b : Print U v (p.mul x) X} {c : Print U v (q.mul y) Y}

omit [RoofLaw] [BUP.Law] [U.CI]

private lemma stitch {t : a.window x p ⟶ a.window y q} {f}
    (l : t ≫ (a.panel k q).clasp.hom = (a.panel h p).clasp.hom ≫ fire U f)
    (g : Stroke b c f u) :
    (field U v).map t ≫ (a.exhibit k c).hom = (a.exhibit h b).hom ≫ u := by
  change (field U v).map t ≫ ((field U v).map (a.panel k q).clasp.hom) ≫ c.dye.hom =
    ((field U v).map (a.panel h p).clasp.hom ≫ b.dye.hom) ≫ u
  rw [← Functor.map_comp_assoc,l,Functor.map_comp_assoc,g,Category.assoc]

lemma exhibit_slot {c : Print U v (q.mul x) Y} (f : Link v p q)
    (g : Stroke b c ((a.drift f).wr x) u) :
    (field U v).map ((read (a.look x)).map (a.draw f)) ≫ (a.exhibit h c).hom =
      (a.exhibit h b).hom ≫ u :=
  stitch (a.panel_slot h f) g

lemma exhibit_scene [GenerationAPI] {c : Print U v (p.mul y) Y}
    {f : Link v x y} (t : a.Tack f)
    (g : Stroke b c (f.wl p) u) :
    (field U v).map ((wave (a.hit f)).app (a.page p)) ≫ (a.exhibit k c).hom =
      (a.exhibit h b).hom ≫ u :=
  stitch (a.panel_scene h k t p) g

end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
