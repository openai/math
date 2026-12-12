module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Site
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Affine line and Gm in SmFT

We use `AlgebraicGeometry.A1` and `Gm`. Some wrappers.
Also cartesian monoidal structure (same as SFT).
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.SmFT

variable {k : Type} [Field k]

instance (k : Type) [Field k] : CartesianMonoidalCategory (SmFT k) :=
  { CartesianMonoidalCategory.ofChosenFiniteProducts
      ⟨_, isTerminal k⟩ (fun X Y => ⟨_, prodIsLimit X Y⟩) with
    tensorObj := prod
    tensorHom := prodMap
    tensorUnit := base k
    whiskerLeft := fun X _ _ g => prodMap (𝟙 X) g
    whiskerRight := fun f Y => prodMap f (𝟙 Y)
    fst := fst
    snd := snd
  }

lemma tensor_prod (k : Type) [Field k] : tensor (SmFT k) = prodFunctor k := rfl

instance (k : Type) [Field k] : BraidedCategory (SmFT k) := .ofCartesianMonoidalCategory

/- The following are available for local simplification, if using the
`prod` API as normal form rather than monoidal notation. -/

variable {X Y Z W : SmFT k}

lemma tensorObj_prod (X Y : SmFT k) : X ⊗ Y = X.prod Y := rfl
lemma tensorHom_prod (f : X ⟶ Y) (g : Z ⟶ W) : f ⊗ₘ g = prodMap f g := rfl
lemma whiskerLeft_prod (X : SmFT k) (g : Z ⟶ W) : X ◁ g = prodMap (𝟙 X) g := rfl
lemma whiskerRight_prod (f : X ⟶ Y) (Z : SmFT k) : f ▷ Z = prodMap f (𝟙 Z) := rfl
lemma tensorUnit_base (k : Type) [Field k] : 𝟙_ (SmFT k) = base k := rfl
lemma fst_prod (X Y : SmFT k) : CartesianMonoidalCategory.fst X Y = fst X Y := rfl
lemma snd_prod (X Y : SmFT k) : CartesianMonoidalCategory.snd X Y = snd X Y := rfl
lemma lift_prod (f : X ⟶ Y) (g : X ⟶ Z) :
    CartesianMonoidalCategory.lift f g = pair f g := rfl

lemma leftUnitor_hom_prod (X : SmFT k) : (λ_ X).hom = snd (base k) X := rfl
lemma rightUnitor_hom_prod (X : SmFT k) : (ρ_ X).hom = fst X (base k) := rfl

lemma assoc_hom_prod (X Y Z : SmFT k) :
    (α_ X Y Z).hom =
      pair (fst _ _ ≫ fst X Y) (pair (fst _ _ ≫ snd X Y) (snd (X.prod Y) Z)) := rfl
lemma assoc_inv_prod (X Y Z : SmFT k) :
    (α_ X Y Z).inv =
      pair (pair (fst X (Y.prod Z)) (snd _ _ ≫ fst Y Z)) (snd _ _ ≫ snd Y Z) := rfl
lemma braiding_hom_prod (X Y : SmFT k) :
    (β_ X Y).hom = pair (snd X Y) (fst X Y) := rfl
lemma braiding_inv_prod (X Y : SmFT k) :
    (β_ X Y).inv = pair (snd Y X) (fst Y X) := rfl

/-! ## Cartesian comparisons -/

variable {K : Type} [Field K]
  {X' Y' : SmFT K} {u : Sp K ⟶ Sp k}

def baseChangeCast (x : SFT.Cart u X'.toSFT X.toSFT) : X.baseChange u ≅ X' :=
  isoMk ((X.toSFT.cart u).iso x)

@[simp] lemma baseChangeCast_hom_base (x : SFT.Cart u X'.toSFT X.toSFT) :
    (baseChangeCast x).hom.base = ((X.toSFT.cart u).iso x).hom := rfl
@[simp] lemma baseChangeCast_inv_base (x : SFT.Cart u X'.toSFT X.toSFT) :
    (baseChangeCast x).inv.base = ((X.toSFT.cart u).iso x).inv := rfl

@[reassoc] lemma baseChangeCast_naturality
    {x : SFT.Cart u X'.toSFT X.toSFT}
    {y : SFT.Cart u Y'.toSFT Y.toSFT}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : x.Comm y g.base f.base) :
    f.baseChange u ≫ (baseChangeCast y).hom = (baseChangeCast x).hom ≫ g :=
  Hom.ext <| (SFT.comm_baseChange _ _).iso_natural h

/-! ## Affine line and Gm -/

@[implicit_reducible] def line (k : Type) [Field k] : SmFT k where
  toSFT := A1 k

@[simp] lemma line_toSFT : (line k).toSFT = A1 k := rfl

instance : IsAffine (line k).X := inferInstanceAs (IsAffine (A1 k).X)

lemma line_ext {f g : X ⟶ line k}
    (h : f.base.hom.appTop (A1.coord k) = g.base.hom.appTop (A1.coord k)) : f = g :=
  Hom.ext (A1.sft_ext h)

def lineOf (X : SmFT k) (a : Γ(X.X, ⊤)) : X ⟶ line k := ⟨A1.ofCoord a⟩

@[simp] lemma lineOf_base (a) : (lineOf X a).base = A1.ofCoord a := rfl

def linePt (a : k) : base k ⟶ line k := ⟨A1.sectionOf a⟩

@[simp] lemma linePt_base (a : k) : (linePt a).base = A1.sectionOf a := rfl

@[implicit_reducible] def baseChangeLineIso (u : Sp K ⟶ Sp k) :
    (line k).baseChange u ≅ line K :=
  baseChangeCast (A1.cart u)

@[reassoc] lemma baseChange_linePt (i : k →+* K) (a : k) :
    (linePt a).baseChange (Sp.map i) ≫ (baseChangeLineIso _).hom =
      (baseChangeBaseIso _).hom ≫ linePt (i a) :=
  baseChangeCast_naturality (A1.cart_comm_sectionOf i a)

@[implicit_reducible] def torus (k : Type) [Field k] : SmFT k where
  toSFT := Gm k

@[simp] lemma torus_toSFT : (torus k).toSFT = Gm k := rfl

instance : IsAffine (torus k).X := inferInstanceAs (IsAffine (Gm k).X)

lemma torus_ext {f g : X ⟶ torus k}
    (h : f.base.hom.unitMap (Gm.coord k) = g.base.hom.unitMap (Gm.coord k)) : f = g :=
  Hom.ext (Gm.sft_ext h)

def torusOf (X : SmFT k) (a : (Γ(X.X, ⊤))ˣ) : X ⟶ torus k := ⟨Gm.ofCoord a⟩

@[simp] lemma torusOf_base (a) : (torusOf X a).base = Gm.ofCoord a := rfl

def torusPt (a : kˣ) : base k ⟶ torus k := ⟨Gm.sectionOf a⟩

@[simp] lemma torusPt_base (a : kˣ) : (torusPt a).base = Gm.sectionOf a := rfl

@[implicit_reducible] def baseChangeTorusIso (u : Sp K ⟶ Sp k) :
    (torus k).baseChange u ≅ torus K :=
  baseChangeCast (Gm.cart u)

@[reassoc] lemma baseChange_torusPt (i : k →+* K) (a : kˣ) :
    (torusPt a).baseChange (Sp.map i) ≫ (baseChangeTorusIso _).hom =
      (baseChangeBaseIso _).hom ≫ torusPt (Units.map i.toMonoidHom a) :=
  baseChangeCast_naturality (Gm.cart_comm_sectionOf i a)

def torusToLine (k : Type) [Field k] : torus k ⟶ line k :=
  ⟨Gm.toA1 k⟩

@[simp] lemma torusToLine_base : (torusToLine k).base = Gm.toA1 k := rfl

@[reassoc (attr := simp)] lemma torusPt_toLine (a : kˣ) :
    torusPt a ≫ torusToLine k = linePt (a : k) := Hom.ext (Gm.sectionOf_toA1 a)

@[reassoc] lemma baseChange_torusToLine (u : Sp K ⟶ Sp k) :
    (torusToLine k).baseChange u ≫ (baseChangeLineIso _).hom =
      (baseChangeTorusIso _).hom ≫ torusToLine K :=
  baseChangeCast_naturality (Gm.cart_comm_toA1 u)

def torusMul (k : Type) [Field k] : (torus k).prod (torus k) ⟶ torus k :=
  torusOf _ ((fst _ _).base.hom.unitMap (Gm.coord k) *
    (snd _ _).base.hom.unitMap (Gm.coord k))

lemma torusMul_coord :
    (torusMul k).base.hom.unitMap (Gm.coord k) =
      (fst _ _).base.hom.unitMap (Gm.coord k) * (snd _ _).base.hom.unitMap (Gm.coord k) :=
  Gm.ofCoord_coord _

lemma pair_torusMul_coord (f g : X ⟶ torus k) :
    (pair f g ≫ torusMul k).base.hom.unitMap (Gm.coord k) =
      f.base.hom.unitMap (Gm.coord k) * g.base.hom.unitMap (Gm.coord k) := by
  rw [comp_base, SFT.comp_hom, Scheme.Hom.comp_unitMap, torusMul_coord,
    map_mul, ← Scheme.Hom.comp_unitMap, ← Scheme.Hom.comp_unitMap]
  simp

@[reassoc (attr := simp)] lemma torusPt_mul (a b : kˣ) :
    pair (torusPt a) (torusPt b) ≫ torusMul k = torusPt (a*b) := by
  apply torus_ext
  rw [pair_torusMul_coord]
  simp

instance : IsAffine (base k).X := inferInstanceAs (IsAffine (Sp k))

instance [IsAffine X.X] [IsAffine Y.X] : IsAffine (X.prod Y).X :=
  inferInstanceAs (IsAffine (pullback X.π Y.π))

instance [IsAffine X.X] : IsAffine (X.baseChange u).X :=
  inferInstanceAs (IsAffine (pullback X.π u))

instance : IsAffine (𝟙_ (SmFT k)).X :=
  inferInstanceAs (IsAffine (base k).X)

instance [IsAffine X.X] [IsAffine Y.X] : IsAffine (X ⊗ Y).X :=
  inferInstanceAs (IsAffine (X.prod Y).X)

end OAI.NumberTheory.Transcendence.SmFT
