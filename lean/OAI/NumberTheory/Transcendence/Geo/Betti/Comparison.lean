module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Zigzag
public import OAI.NumberTheory.Transcendence.Geo.Betti.Admission
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Compute
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-!
# Singular–Godement comparison

Both arrows in the zigzag are quasi-isomorphisms, on regular spaces
(or, more generally, on good test spaces). A cartesian-square corollary.
-/

@[expose] public section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence

namespace Cx.NatX

variable {J : Type*} [Category* J] {F : J ⥤ Cx} {G : J ⥤ Cx}

/-- Transfer of cartesian-square condition. -/
lemma isCart_iff (m : NatX F G) {A B C D : J} {t : A ⟶ B} {l : A ⟶ C}
    {r : B ⟶ D} {b : C ⟶ D} (sq : t ≫ r = l ≫ b)
    (ha : (m.app A).Qiso) (hb : (m.app B).Qiso)
    (hc : (m.app C).Qiso) (hd : (m.app D).Qiso) :
    IsCart (F.map t) (F.map l) (F.map r) (F.map b) ↔
      IsCart (G.map t) (G.map l) (G.map r) (G.map b) :=
  isCart_iff_of_cube _ _ _ _
    (m.naturality t).symm (m.naturality l).symm
    (m.naturality r).symm (m.naturality b).symm
    (by rw [← comp_eq, ← comp_eq, ← F.map_comp, ← F.map_comp, sq])
    (by rw [← comp_eq, ← comp_eq, ← G.map_comp, ← G.map_comp, sq])
    ha hb hc hd

end Cx.NatX

namespace Betti

variable {A : Type} [AddCommGroup A]

namespace Test

variable {X : Test}

lemma Good.qiso_toMiddle (h : X.Good) :
    ((toMiddle A).app (op X)).Qiso :=
  (h.flabby_sheaf.qiso_intoRsections (boundedBelow_sheaf _)).comp h.qiso_toGlobal

lemma Good.qiso_constToMiddle (h : X.Good) :
    ((constToMiddle A).app (op X)).Qiso :=
  h.local_test.qiso_sheafAug.rg

end Test

namespace BettiRegular

variable {X : Type} [TopologicalSpace X]

lemma qiso_toMiddle (h : BettiRegular X) :
    ((toMiddle A).app (op (TopCat.of X))).Qiso :=
  h.good.qiso_toMiddle

lemma qiso_constToMiddle (h : BettiRegular X) :
    ((constToMiddle A).app (op (TopCat.of X))).Qiso :=
  h.good.qiso_constToMiddle

end BettiRegular

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W]

/-- Pull on constant Godement cochains. -/
noncomputable abbrev sheafPull (A : Type) [AddCommGroup A] (f : C(Y,X)) :=
  (CxSh.Arrow.const (TopSite.map f) (.id (Cx.single 0 A))).rg

lemma isCart_iff_sheaf (i : C(Z,X)) (f : C(Y,X)) (g : C(W,Z)) (j : C(W,Y))
    (sq : ∀ w, i (g w) = f (j w))
    (hx : BettiRegular X) (hz : BettiRegular Z)
    (hy : BettiRegular Y) (hw : BettiRegular W) :
    Cx.IsCart (pull A i) (pull A f) (pull A g) (pull A j) ↔
      Cx.IsCart (sheafPull A i) (sheafPull A f) (sheafPull A g) (sheafPull A j) := by
  have e : (TopCat.ofHom i).op ≫ (TopCat.ofHom g).op =
      (TopCat.ofHom f).op ≫ (TopCat.ofHom j).op :=
    Quiver.Hom.unop_inj (by ext; exact sq _)
  exact ((toMiddle A).isCart_iff e hx.qiso_toMiddle hz.qiso_toMiddle
    hy.qiso_toMiddle hw.qiso_toMiddle).trans
    ((constToMiddle A).isCart_iff e hx.qiso_constToMiddle hz.qiso_constToMiddle
      hy.qiso_constToMiddle hw.qiso_constToMiddle).symm

end Betti
end OAI.NumberTheory.Transcendence
