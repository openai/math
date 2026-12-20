module

public import OAI.NumberTheory.Transcendence.Deep.Et.Slice
public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Geo.Topos.Pairing

/-!
# Étale cochains on charts

Identification with evaluation of the Godement sheaf complex:
`asChart` (degreewise bijective).

* Natural for commutative squares of charts over scheme morphisms,
  where we explicitly use the comparison map on chart pullbacks
  given by projection of lifts.
* Also natural with respect to ordinary restriction in the étale site.
* Compatible with augmentation from constants.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry CategoryTheory

variable {X Y Z : Scheme.{0}}

namespace EtSite

abbrev space (U : X.EtChart) := (EtSite X).yon U

open OverPoint

variable {f : X ⟶ Y} {g : Y ⟶ Z} {U : X.EtChart} {V : Y.EtChart} {W : Z.EtChart}
  {i : U.left ⟶ V.left} {j : V.left ⟶ W.left}

/-- Map to the pullback chart. -/
abbrev sqPiece (w : CommSq i U.hom V.hom f) :
    Sh.Piece (map f) (space V) (space U) :=
  .chart (OverSite.square _ w)

lemma sqPiece_app (w : CommSq i U.hom V.hom f)
    (x : X.GeomPt) (a : x.Lift U.hom) :
    (sqPiece w).app x a = a.map w := rfl

lemma sqPiece_iso (w : IsPullback i U.hom V.hom f) (x) :
    Function.Bijective ((sqPiece w.toCommSq).app x) :=
  Lift.map_bijective w

/-- Successive comparison is the comparison for the composite.
Use with `EtSite.map_comp`: this records agreement at stalks
under the point identification. -/
lemma sqPiece_comp (s : CommSq i U.hom V.hom f)
    (t : CommSq j V.hom W.hom g)
    (x : X.GeomPt) (a : x.Lift U.hom) (e : map (f ≫ g) x = (map g).comp (map f) x) :
    ((sqPiece t).trans (sqPiece s)).app x a =
      e ▸ (sqPiece (s.horiz_comp t)).app x a :=
  Lift.eq_cast e (a.up.push_comp i j).symm

/-- Agreeing with ordinary restriction along charts.
Use with `EtSite.map_id`. -/
lemma sqPiece_id {V : X.EtChart} (k : U ⟶ V)
    (s : CommSq k.left U.hom V.hom (𝟙 X))
    (x : X.GeomPt) (a : x.Lift U.hom) (e : map (𝟙 X) x = x) :
    (EtSite X).yonMap k x a = e ▸ (sqPiece s).app x a :=
  Lift.eq_cast e rfl

end EtSite

namespace Et.Chart

open EtSite

variable (A : Type*) [AddCommGroup A]

abbrev arr (f : X ⟶ Y) : (coeff A Y).Arrow (coeff A X) :=
  .const (map f) (.id _)

abbrev C (U : X.EtChart) := (coeff A X).cochains (space U)

abbrev sq {f : X ⟶ Y} {U : X.EtChart} {V : Y.EtChart} {i : U.left ⟶ V.left}
    (s : CommSq i U.hom V.hom f) :
    C A V ⟶ₖ C A U :=
  (arr A f).onCochains (sqPiece s)

abbrev res {U V : X.EtChart} (k : U ⟶ V) : C A V ⟶ₖ C A U :=
  (coeff A X).god.res ((EtSite X).yonMap k)

abbrev fromGlobal (U : X.EtChart) : cochain A X ⟶ₖ C A U :=
  (coeff A X).god.res (space U).toUnit

@[implicit_reducible] def asChart (U : X.EtChart) :
    C A U ⟶ₖ cochain A U.left :=
  (arr A U.hom).onCochains (tautPiece U.hom)

lemma bijective (U : X.EtChart) (n) : Function.Bijective ((asChart A U).f n) := by
  apply CxSh.Arrow.IsPull.onCochains_of_slice _ (isSlice_tautPiece U.hom)
  exact fun _ _ => Function.bijective_id

lemma fromGlobal_eq (U : X.EtChart) :
    (asChart A U).comp (fromGlobal A U) = pull A U.hom := rfl

lemma naturality {f : X ⟶ Y} {U : X.EtChart} {V : Y.EtChart} {i : U.left ⟶ V.left}
    (s : CommSq i U.hom V.hom f) :
    (asChart A U).comp (sq A s) = (pull A i).comp (asChart A V) := by
  change _ = ((arr A i).onCochains (.unit _ _)).comp _
  rw [asChart, sq, asChart, ← CxSh.Arrow.onCochains_comp, ← CxSh.Arrow.onCochains_comp]
  refine CxSh.Arrow.onCochains_congr (CxSh.Arrow.ext (EtSite.square s) (fun _ => HEq.rfl)) ?_
  intro x e _
  exact (OverPoint.Lift.eq_cast e rfl).symm

lemma sq_eq_res {U V : X.EtChart} (k : U ⟶ V)
    (s : CommSq k.left U.hom V.hom (𝟙 X)) :
    sq A s = res A k := by
  rw [res, ← CxSh.Arrow.id_onCochains_ofHom]
  have h : arr A (𝟙 X) = .id _ := by rw [arr, map_id]; rfl
  exact CxSh.Arrow.onCochains_congr h (fun x e a => (sqPiece_id k s x a e).symm)

lemma res_eq {U V : X.EtChart} (k : U ⟶ V) :
    (asChart A U).comp (res A k) = (pull A k.left).comp (asChart A V) := by
  have s : CommSq k.left U.hom V.hom (𝟙 X) := ⟨by rw [Category.comp_id, k.w]⟩
  rw [← sq_eq_res A k s]
  exact naturality A s

abbrev chartConst (U : X.EtChart) :
    Cx.single 0 A ⟶ₖ (coeff A X).sectionCx (space U) :=
  ((coeff A X).res (space U).toUnit).comp (coeffConst X A)

lemma aug (U : X.EtChart) :
    (asChart A U).comp (((coeff A X).intoCochains (space U)).comp (chartConst A U)) =
      augMap U.left A := by
  rw [← Cx.Hom.comp_assoc, asChart, ← CxSh.Arrow.intoCochains, Cx.Hom.comp_assoc]
  rfl

end Et.Chart
end OAI.NumberTheory.Transcendence
