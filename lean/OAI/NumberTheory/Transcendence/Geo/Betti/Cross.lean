module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Cup
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CartesianCross
public import Mathlib.Topology.Category.TopCat.Monoidal

/-!
# External products

For diagrams indexed by a cartesian monoidal category, use the
generic construction `Cx.PairingF.cross` on the cup product.
This gives a `Cx.Cross` and thus external products on cells.

Here are abbreviations in the ring case:
* `SS.cross K R` for a diagram of simplicial sets.
* `Betti.cross K R` for a diagram of topological spaces.

Also `extCup X Y p` for products of topological spaces, and
`extCupH h` for the induced product on cohomology in the ring case.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace OAI.NumberTheory.Transcendence.Betti

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {R S : Type} {i j k : ℤ}
  {I : Type*} [Category* I] [CartesianMonoidalCategory I]

namespace SS

variable (K : I ⥤ SSet.{0})

abbrev cross (R : Type) [Ring R] : Cx.Cross.MonCross (via K R) :=
  (viaCup K AddMonoidHom.mul).cross

variable [Ring R]

lemma cross_app (X Y : I) :
    (cross K R).app X Y =
      (cupMul _ R).pre (pull R (K.map (fst X Y))) (pull R (K.map (snd X Y))) := rfl

lemma cross_isAssoc : (cross K R).IsAssoc :=
  Cx.PairingF.cross_isAssoc _ fun _ => cupMul_dga.assoc

lemma cross_isUnit : (cross K R).IsUnit (aug _ 1) :=
  (viaCup K (AddMonoidHom.mul : R →+ R →+ R)).cross_isUnit_of_dga
     (fun _ => aug _ 1)
    (fun _ => cupMul_dga) (fun _ => rfl)

lemma cross_post [Ring S] (f : R →+* S) :
    (cross K R).Maps (cross K S) (viaPost K f.toAddMonoidHom)
      (viaPost K f.toAddMonoidHom) (viaPost K f.toAddMonoidHom) :=
  (viaCup_post (AddMonoidHom.mul : R →+ R →+ R) K _ _ _ _ (map_mul f)).cross

lemma cross_bilinear {R : Type} [CommRing R] : (cross K R).Bilinear R :=
  (viaCup_bilinear K).cross

variable {K}

lemma cross_pull {L : I ⥤ SSet.{0}} (φ : K ⟶ L) :
    (cross L R).Maps (cross K R) (viaPull R φ) (viaPull R φ) (viaPull R φ) :=
  (viaCup_pull (AddMonoidHom.mul : R →+ R →+ R) φ).cross

end SS

section

variable (K : I ⥤ TopCat.{0})

abbrev cross (R : Type) [Ring R] : Cx.Cross.MonCross (via K R) :=
  SS.cross (singDiagram K) R

variable [Ring R]

lemma cross_app (X Y : I) :
    (cross K R).app X Y =
      (cupMul (K.obj (X ⊗ Y)) R).pre
        (pull R (K.map (fst X Y)).hom) (pull R (K.map (snd X Y)).hom) := rfl

lemma cross_isAssoc : (cross K R).IsAssoc := SS.cross_isAssoc _

lemma cross_isUnit : (cross K R).IsUnit (aug (K.obj (𝟙_ I)) 1) := SS.cross_isUnit _

lemma cross_post [Ring S] (f : R →+* S) :
    (cross K R).Maps (cross K S) (viaPost K f.toAddMonoidHom)
      (viaPost K f.toAddMonoidHom) (viaPost K f.toAddMonoidHom) :=
  SS.cross_post _ f

lemma cross_bilinear {R : Type} [CommRing R] : (cross K R).Bilinear R :=
  SS.cross_bilinear _

variable {K}

lemma cross_pull {L : I ⥤ TopCat.{0}} (φ : K ⟶ L) :
    (cross L R).Maps (cross K R) (viaPull R φ) (viaPull R φ) (viaPull R φ) :=
  SS.cross_pull (singDiagramMap φ)

end

/-! ## Products of spaces -/

def extCup (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (p : A →+ B →+ C) :
    Cx.Pairing (cochain A X) (cochain B Y) (cochain C (X × Y)) :=
  (cup _ p).pre (pull A .fst) (pull B .snd)

variable {X Y Z X' Y' : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace X'] [TopologicalSpace Y']
  (p : A →+ B →+ C)

lemma extCup_eq :
    extCup X Y p = (viaCup (𝟭 TopCat) p).cross.app (.of X) (.of Y) := rfl

lemma extCup_pull (f : C(X', X)) (g : C(Y', Y)) :
    (extCup X Y p).Maps (extCup X' Y' p) (pull A f) (pull B g) (pull C (f.prodMap g)) :=
  (viaCup (𝟭 TopCat) p).cross.naturality (TopCat.ofHom f) (TopCat.ofHom g)

lemma extCup_prodMk (f : C(Z, X)) (g : C(Z, Y)) :
    (extCup X Y p).Maps (cup Z p) (pull A f) (pull B g) (pull C (f.prodMk g)) :=
  (viaCup (𝟭 TopCat) p).cross_lift (TopCat.ofHom f) (TopCat.ofHom g)

abbrev extCupMul (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (R : Type) [Ring R] := extCup X Y (AddMonoidHom.mul : R →+ R →+ R)

lemma extCupMul_eq [Ring R] :
    extCupMul X Y R = (cross (𝟭 TopCat) R).app (.of X) (.of Y) := rfl

lemma cross_via_extCup [Ring R] (K : I ⥤ TopCat.{0}) (x y : I) :
    (cross K R).app x y =
      (extCupMul (K.obj x) (K.obj y) R).post (pull R
        ((K.map (fst x y)).hom.prodMk (K.map (snd x y)).hom)) :=
  ((Cx.Pairing.maps_iff ..).mp
    (extCup_prodMk (AddMonoidHom.mul : R →+ R →+ R) _ _)).symm

variable [CommRing R]

lemma extCupMul_bilinear : (extCupMul X Y R).Bilinear R :=
  cross_bilinear (𝟭 TopCat) (.of X) (.of Y)

def extCupH (h : i+j=k) :
    cohom R X i →ₗ[R] cohom R Y j →ₗ[R] cohom R (X × Y) k :=
  (extCupMul X Y R).HLinear extCupMul_bilinear h

variable (h : i+j=k) (x : cohom R X i) (y : cohom R Y j)

lemma extCupH_apply : extCupH h x y = (extCupMul X Y R).H h x y := rfl

lemma extCupH_eq :
    extCupH h x y = cupH h (pullH R .fst i x) (pullH R .snd j y) :=
  (cupMul (X × Y) R).pre_H_apply ..

lemma pullH_extCupH (f : C(X', X)) (g : C(Y', Y)) :
    pullH R (f.prodMap g) k (extCupH h x y) =
      extCupH h (pullH R f i x) (pullH R g j y) :=
  (extCup_pull (AddMonoidHom.mul : R →+ R →+ R) f g).H h x y

lemma prodMk_extCupH (f : C(Z, X)) (g : C(Z, Y)) :
    pullH R (f.prodMk g) k (extCupH h x y) =
      cupH h (pullH R f i x) (pullH R g j y) :=
  (extCup_prodMk (AddMonoidHom.mul : R →+ R →+ R) f g).H h x y

end OAI.NumberTheory.Transcendence.Betti
