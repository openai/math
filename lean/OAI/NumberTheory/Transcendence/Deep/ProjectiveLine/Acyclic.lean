module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Geo.Topos.Radjoint

/-!
# Acyclicity for constant coefficients

We define this for a morphism and a constant coefficient group as the
property that the derived unit is a quasi-isomorphism. In particular
pulling étale cochains is then a quasi-isomorphism.

We give tools especially for testing on strict-local schemes.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Et

open EtSite (map cart)

universe u

variable {X Y X' Y' : Scheme.{0}}
variable (A : Type u) [AddCommGroup A]

abbrev coeffArrow (f : X ⟶ Y) : (coeff A Y).Arrow (coeff A X) :=
  .const (map f) (.id _)

lemma coeffArrow_comp (f : X ⟶ Y) (g : Y ⟶ Y') :
    coeffArrow A (f ≫ g) = (coeffArrow A f).comp (coeffArrow A g) := by
  unfold coeffArrow
  rw [EtSite.map_comp]; rfl

/-- Derived unit. -/
def derivedUnit (f : X ⟶ Y) :
    (coeff A Y).Hom ((map f).Rpush (coeff A X)) :=
  (map f).Radjoint (coeffArrow A f) rfl

def AcyclicAt (f : X ⟶ Y) (y : Y.GeomPt) : Prop :=
  ((derivedUnit A f).app y).Qiso

def Acyclic (f : X ⟶ Y) : Prop :=
  (derivedUnit A f).Qiso

lemma acyclic_iff (f : X ⟶ Y) : Acyclic A f ↔ ∀ y, AcyclicAt A f y := .rfl

attribute [local irreducible] CxSh.Hom.rg CxSh.Arrow.rg

variable {A} {f : X ⟶ Y}

lemma Acyclic.atPt (h : Acyclic A f) (y : Y.GeomPt) : AcyclicAt A f y :=
  h y

lemma Acyclic.qiso (h : Acyclic A f) : (pull A f).Qiso :=
  ((map f).qiso_rg_Radjoint_iff (coeffArrow A f) rfl
    (coeff_isGE A X).boundedBelow).mp
    (CxSh.Hom.Qiso.rg (show (derivedUnit A f).Qiso from h))

lemma acyclic_of_center
    (h : ∀ p : Y, ∃ y : Y.GeomPt, y.center = p ∧ AcyclicAt A f y) :
    Acyclic A f :=
  (derivedUnit A f).qiso_of_center h

lemma AcyclicAt.of_eq {y y' : Y.GeomPt} (h : AcyclicAt A f y)
    (e : y.center = y'.center) : AcyclicAt A f y' :=
  fun i => ((derivedUnit A f).test_centerH e i).bijective.mp (h i)

/-! ## Base change -/

variable (A)
variable {j : X' ⟶ X} {g : X' ⟶ Y'} {i : Y' ⟶ Y}

lemma coeffArrow_isPull (f : X ⟶ Y) : (coeffArrow A f).IsPull :=
  fun _ _ => Function.bijective_id

lemma derivedUnit_naturality (sq : IsPullback j g f i) :
    ((coeffArrow A j).Rpush _ _ _ (cart sq)).comp (derivedUnit A f).arrow =
      (derivedUnit A g).arrow.comp (coeffArrow A i) :=
  (map f).Radjoint_naturality (map g)
    (coeffArrow A f) (coeffArrow A g) _ _
    (by rw [← coeffArrow_comp, ← coeffArrow_comp, sq.w])
    rfl rfl (map i) rfl (cart sq)

lemma derivedUnit_naturality_app (sq : IsPullback j g f i) (y : Y'.GeomPt) :
    (((coeffArrow A j).Rpush _ _ _ (cart sq)).app y).comp
      ((derivedUnit A f).app (map i y)) =
    (derivedUnit A g).app y := by
  let ev : (coeff A Y).Arrow ((map g).Rpush (coeff A X')) →
      (Cx.single 0 A ⟶ₖ ((map g).Rpush (coeff A X')).stalk y) :=
    fun v => v.app y
  exact congrArg ev (derivedUnit_naturality A sq)

lemma acyclicAt_bc (sq : IsPullback j g f i)
    (bc : Geom.BaseChange (cart sq) (coeff A X)) (y : Y'.GeomPt) :
    AcyclicAt A g y ↔ AcyclicAt A f (map i y) := by
  have b := bc.arrow (coeffArrow A j) rfl (coeffArrow_isPull A j) y
  rw [AcyclicAt, ← derivedUnit_naturality_app A sq y]
  exact ⟨b.cancel_left, b.comp⟩

section
variable [EtLocalBC.{u}]

lemma acyclicAt_etale [Etale i] (sq : IsPullback j g f i) (y : Y'.GeomPt) :
    AcyclicAt A g y ↔ AcyclicAt A f (map i y) :=
  acyclicAt_bc A sq (EtLocalBC.bc_etale sq _) y

lemma acyclicAt_sul [StrictUniqueLift i] [QuasiCompact f] [QuasiSeparated f]
    (sq : IsPullback j g f i) (y : Y'.GeomPt) :
    AcyclicAt A g y ↔ AcyclicAt A f (map i y) :=
  acyclicAt_bc A sq (EtLocalBC.bc sq (coeff_isGE A X).boundedBelow) y

variable {A}

lemma Acyclic.etale [Etale i] (h : Acyclic A f) (sq : IsPullback j g f i) :
    Acyclic A g :=
  fun y => (acyclicAt_etale A sq y).mpr (h.atPt _)

lemma Acyclic.sul [StrictUniqueLift i] [QuasiCompact f] [QuasiSeparated f]
    (h : Acyclic A f) (sq : IsPullback j g f i) :
    Acyclic A g :=
  fun y => (acyclicAt_sul A sq y).mpr (h.atPt _)

end

/-! ## Strict center -/

lemma globalEval_augMap (x : X.GeomPt) :
    ((coeff A X).god.globalEval x).comp (augMap X A) =
      (coeff A X).augment.app x := by
  rfl

lemma augMap_qiso {p : X} (hp : IsStrictCenter p) : (augMap X A).Qiso := by
  obtain ⟨x, rfl⟩ := OverPoint.center_surjective p
  apply ((coeff A X).god.globalEval_qiso hp.etCenter).cancel_left
  rw [globalEval_augMap]
  exact (coeff A X).augment_qiso (coeff_isGE A X).boundedBelow x

lemma augMap_H_injective [Nonempty X] (i : ℤ) :
    Function.Injective ((augMap X A).H i) := by
  obtain ⟨x, _⟩ := OverPoint.center_surjective (Classical.arbitrary X)
  have q := (coeff A X).augment_qiso (coeff_isGE A X).boundedBelow x
  rw [← globalEval_augMap] at q
  intro a b e
  apply (q i).1
  rw [Cx.Hom.comp_H, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, e]

lemma derivedUnit_app (y : Y.GeomPt) :
    (derivedUnit A f).app y =
      ((map f).toStalk (coeff A X) y).comp (augMap X A) := by
  have t : ((map f).toStalk (coeff A X) y).comp
      ((map f).Rcounit (coeff A X)).global =
      ((map f).Rpush (coeff A X)).globalEval y :=
    (map f).pushToStalk_counit (coeff A X).god y
  have u : augMap X A =
      (((map f).Rcounit (coeff A X)).comp (derivedUnit A f).arrow).global.comp
        (coeffConst Y A) := by
    rw [derivedUnit, Geom.Rcounit_Radjoint]
    rfl
  rw [u, ← Cx.Hom.comp_assoc, CxSh.Arrow.global_comp, ← Cx.Hom.comp_assoc, t,
    CxSh.Arrow.globalEval, Cx.Hom.comp_assoc]
  rfl

lemma acyclicAt_strict {y : Y.GeomPt} (hy : IsStrictCenter y.center) :
    AcyclicAt A f y ↔ (augMap X A).Qiso := by
  have q := (map f).toStalk_qiso (coeff A X) hy.etCenter
  rw [AcyclicAt, derivedUnit_app]
  exact ⟨q.cancel_left, q.comp⟩

lemma acyclicAt_loc [EtLocalBC.{u}] [QuasiCompact f] [QuasiSeparated f]
    (y : Y.GeomPt) {g : X' ⟶ y.loc}
    (sq : IsPullback j g f y.locMap) :
    AcyclicAt A f y ↔ (augMap X' A).Qiso := by
  rw [← acyclicAt_strict (f := g) A y.strict_loc,
    acyclicAt_sul A sq, show map y.locMap y.locPt = y from y.push_locPt]

lemma nonempty_of_augMap_qiso [Nontrivial A] (q : (augMap X A).Qiso) : Nonempty X := by
  by_contra h
  have : Subsingleton ((cochain A X).E 0) :=
    ⟨fun _ _ => CxSh.section_ext fun (x : X.GeomPt) => False.elim (h ⟨x.center⟩)⟩
  have hs := (q 0).1.subsingleton
  have ht := (Cx.single.HEquiv 0 A).symm.injective.subsingleton
  obtain ⟨x, y, hne⟩ := exists_pair_ne A
  exact hne (ht.elim x y)

end OAI.NumberTheory.Transcendence.Et
