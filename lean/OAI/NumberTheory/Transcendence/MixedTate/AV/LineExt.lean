module

public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.MixedTate.AV.CommonAffine
public import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-!
# Extensions attached to lines

Interface for an extension by the multiplicative group attached to
a line bundle; base change. In particular for a line given as the
discrepancy between a line and its translate.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {k K : Type} [Field k] [Field K]

/-- Translated-line discrepancy. -/
def discrepancy (A : AGp (Sp k)) (L : A.alg.X.Line) (a : A.ratPt) : A.alg.X.Line :=
  (A.ratTranslation a).hom.lineMap L / L

variable {A : AGp (Sp k)} {B : AGp (Sp K)} {u : Sp K ⟶ Sp k}

lemma Cart.comm_ratTranslation (c : Cart u B A) (a : A.ratPt) :
    (B.ratTranslation (c.liftRat a)).hom ≫ c.alg.hom = c.alg.hom ≫ (A.ratTranslation a).hom := by
  apply Scheme.Hom.ext_pt
  intro R _ x
  let b := B.mkPt x rfl
  rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp]
  have t := map_add (c.pt rfl) b (B.ratMap _ (c.liftRat a))
  rw [Cart.pt_ratMap_liftRat] at t
  have e : b.val = x := rfl
  rw [← e, pt_ratTranslation, ← c.pt_val rfl, ← c.pt_val rfl, pt_ratTranslation, t]

lemma Cart.back_discrepancy (c : Cart u B A) (L : A.alg.X.Line) (a) :
    B.discrepancy (c.alg.hom.lineMap L) (c.liftRat a) =
      c.alg.hom.lineMap (A.discrepancy L a) := by
  unfold discrepancy
  rw [map_div, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
    comm_ratTranslation, Scheme.Hom.comp_lineMap]
  rfl

/-- Extension by the multiplicative group presented as an equivariant
framing of pullback along the projection. -/
structure LineExt (A : AGp (Sp k)) (M : A.alg.X.Line) where
  G : AGp (Sp k)
  T : AGp (Sp k)
  coord : T.TorusCoords Unit
  i : T ⟶ G
  p : G ⟶ A
  extension : Extension i p
  s : G.alg.X.Rawˣ
  reg : (p.alg.hom.lineMap M).Reg s.val
  law {R : Type} [CommRing R] [IsLocalRing R] {q : (Sp k).pt R}
    (x : G.pt q) (t : T.pt q) :
    (x + i.pt q t).val.eval s.val = x.val.eval s.val * coord.val t ()

namespace LineExt

variable {M : A.alg.X.Line} (D : A.LineExt M)

@[implicit_reducible] def back (f : Sp K ⟶ Sp k)
    {N : (A.baseChange f).alg.X.Line} (h : N = (A.cart f).alg.hom.lineMap M) :
    (A.baseChange f).LineExt N where
  G := D.G.baseChange f
  T := D.T.baseChange f
  coord := D.coord.back (D.T.cart f)
  i := D.i.baseChange f
  p := D.p.baseChange f
  extension := D.extension.baseChange f
  s := Units.map (D.G.cart f).alg.hom.rawMap.toMonoidHom D.s
  reg := by
    rw [h, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap]
    have e := (comm_baseChange D.p f).alg
    unfold SFT.Cart.Comm at e
    rw [e, Scheme.Hom.comp_lineMap]
    exact D.reg.pull _
  law x t := by
    let v := (D.G.cart f).alg.hom
    change Scheme.pt.eval _ (v.rawMap D.s.val) = x.val.eval (v.rawMap D.s.val) * _
    rw [← Scheme.pt.eval_pt, ← Scheme.pt.eval_pt]
    unfold v
    rw [← Cart.pt_val _ rfl, ← Cart.pt_val _ rfl, map_add, pt_baseChange, D.law,
      TorusCoords.back_val _ _ rfl]

end LineExt

end OAI.NumberTheory.Transcendence.AGp
