module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.Polynomial.Laurent

/-! # Affine line and Gm

`A1 R` and `Gm R` are `SchFT R`, built as spectra of polynomials and
Laurent polynomials respectively. We provide their universal properties
and base change in terms of the coordinate global section `coord`,
a unit in the case of `Gm`.

Main APIs:
* `lift`, `hom_ext` for morphisms of schemes into A¹ or Gm
* `ofCoord`, `sft_ext` for SchFT morphisms
* `cart` for the base-change cartesian arrow
* `ptEquiv` for points over a base point
* `sectionOf` for sections

In some simp lemmas we annotate `no_index X.X` so key matching is robust
with respect to projection reduction by simp.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable {A B : Type u} [CommRing A] [CommRing B]
variable {Y : Scheme.{u}} {X : SchFT R}

lemma A1.smooth_sp (R : Type u) [CommRing R] :
    Smooth (Sp.map (Polynomial.C (R := R))) := by
  rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
  apply (RingHom.smooth_algebraMap (R := R) (S := Polynomial R)).mpr
  exact {}

/-- Affine line. -/
@[implicit_reducible]
def A1 (R : Type u) [CommRing R] : SchFT R where
  X := Sp (Polynomial R)
  π := Sp.map Polynomial.C
  sft := by
    have := A1.smooth_sp R
    exact {}

namespace A1

instance : IsAffine (A1 R).X :=
  inferInstanceAs (IsAffine (Sp (Polynomial R)))

instance : Smooth (A1 R).π := smooth_sp R

lemma X_eq : (A1 R).X = Sp (Polynomial R) := rfl

lemma π_eq : (A1 R).π = Sp.map Polynomial.C := rfl

def coord (R : Type u) [CommRing R] : Γ((A1 R).X, ⊤) :=
  Sp.global Polynomial.X

lemma hom_ext {f g : Y ⟶ (A1 R).X}
    (h₁ : f ≫ (A1 R).π = g ≫ (A1 R).π)
    (h₂ : f.appTop (coord R) = g.appTop (coord R)) :
    f = g := by
  apply (Sp.adj (R := Polynomial R)).injective
  refine Polynomial.ringHom_ext (fun r => ?_) h₂
  rw [← Sp.adj_comp_map, ← Sp.adj_comp_map, ← π_eq, h₁]

def lift (π : Y ⟶ Sp R) (a : Γ(Y, ⊤)) : Y ⟶ (A1 R).X :=
  Sp.adj.symm (Polynomial.eval₂RingHom (Sp.adj π) a)

@[reassoc (attr := simp)] lemma lift_π (π : Y ⟶ Sp R) (a : Γ(Y, ⊤)) :
    lift π a ≫ (A1 R).π = π := by
  apply Sp.adj.injective
  ext r
  rw [π_eq, lift, Sp.adj_comp_map, Equiv.apply_symm_apply]
  exact Polynomial.eval₂_C _ _

@[simp] lemma lift_coord (π : Y ⟶ Sp R) (a : Γ(Y, ⊤)) :
    (lift π a).appTop (coord R) = a := by
  rw [lift, coord, Sp.adj_symm_appTop]
  exact Polynomial.eval₂_X _ _

lemma sft_ext {f g : X ⟶ A1 R}
    (h : f.hom.appTop (coord R) = g.hom.appTop (coord R)) : f = g :=
  SFT.Hom.ext <| hom_ext (by simp) h

/-- Build an SFT morphism into `A1 R` from its coordinate. -/
def ofCoord (a : Γ(X.X, ⊤)) : X ⟶ A1 R := ⟨lift X.π a, lift_π _ _⟩

@[simp] lemma ofCoord_coord (a : Γ(X.X, ⊤)) :
    Scheme.Hom.appTop (X := no_index X.X) (ofCoord a).hom (coord R) = a :=
  lift_coord _ _

@[simp] lemma ofCoord_of (f : X ⟶ A1 R) :
    ofCoord (Scheme.Hom.appTop (X := no_index X.X) f.hom (coord R)) = f :=
  sft_ext (ofCoord_coord _)

def homEquiv (X : SchFT R) : (X ⟶ A1 R) ≃ Γ(X.X, ⊤) where
  toFun f := f.hom.appTop (coord R)
  invFun := ofCoord
  left_inv := ofCoord_of
  right_inv := ofCoord_coord

/-- Base change. -/
def cart (g : Sp S ⟶ Sp R) : SFT.Cart g (A1 S) (A1 R) where
  hom := lift ((A1 S).π ≫ g) (coord S)
  pb := by
    refine IsPullback.mk' (lift_π _ _) ?_ ?_
    · intro Y a b h k
      apply hom_ext k
      rw [← lift_coord ((A1 S).π ≫ g) (coord S),
          ← Scheme.Hom.comp_appTop_apply, h, Scheme.Hom.comp_appTop_apply]
    · intro Y a b h
      refine ⟨lift b (a.appTop (coord R)), ?_, lift_π _ _⟩
      apply hom_ext
      · simp [h]
      · rw [Scheme.Hom.comp_appTop_apply, lift_coord, lift_coord]

@[simp] lemma cart_coord (g : Sp S ⟶ Sp R) :
    (cart g).hom.appTop (coord R) = coord S := lift_coord _ _

@[simp] lemma cart_id : cart (𝟙 (Sp R)) = SFT.Cart.id (A1 R) := by
  apply SFT.Cart.ext
  apply hom_ext
  · simp
  · simp

lemma cart_comp (f : Sp T ⟶ Sp S) (g : Sp S ⟶ Sp R) :
    cart (f ≫ g) = (cart f).comp (cart g) := by
  apply SFT.Cart.ext
  apply hom_ext
  · simp
  · change (cart (f ≫ g)).hom.appTop (coord R) =
      ((cart f).hom ≫ (cart g).hom).appTop (coord R)
    rw [Scheme.Hom.comp_appTop_apply, cart_coord, cart_coord, cart_coord]

lemma cart_comm_iff {g : Sp S ⟶ Sp R} {X' : SchFT S} (a : SFT.Cart g X' X)
    (f : X' ⟶ A1 S) (f' : X ⟶ A1 R) :
    a.Comm (cart g) f f' ↔ f.hom.appTop (coord S) =
      a.hom.appTop (f'.hom.appTop (coord R)) := by
  constructor
  · intro h
    rw [← cart_coord g, ← Scheme.Hom.comp_appTop_apply, h.eq,
        Scheme.Hom.comp_appTop_apply]
  · intro h
    apply hom_ext
    · simp
    · rw [Scheme.Hom.comp_appTop_apply, Scheme.Hom.comp_appTop_apply, cart_coord]
      exact h

end A1

open LaurentPolynomial

namespace Gm

def openEmbedding (R : Type u) [CommRing R] :
    Sp (LaurentPolynomial R) ⟶ (A1 R).X :=
  Sp.map Polynomial.toLaurent

instance : IsOpenImmersion (openEmbedding R) :=
  IsOpenImmersion.of_isLocalization (S := LaurentPolynomial R)
    (Polynomial.X (R := R))

lemma openEmbedding_π :
    openEmbedding R ≫ (A1 R).π = Sp.map C := by
  rw [openEmbedding, A1.π_eq, ← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext Polynomial.toLaurent_C)

lemma smooth_sp (R : Type u) [CommRing R] :
    Smooth (Sp.map (C (R := R))) := by
  rw [← openEmbedding_π]
  infer_instance

end Gm

/-- Multiplicative group (as a scheme). -/
@[implicit_reducible]
def Gm (R : Type u) [CommRing R] : SchFT R where
  X := Sp (LaurentPolynomial R)
  π := Sp.map C
  sft := by
    have := Gm.smooth_sp R
    exact {}

namespace Gm

instance : IsAffine (Gm R).X :=
  inferInstanceAs (IsAffine (Sp (LaurentPolynomial R)))

instance : Smooth (Gm R).π := smooth_sp R

lemma X_eq : (Gm R).X = Sp (LaurentPolynomial R) := rfl

lemma π_eq : (Gm R).π = Sp.map C := rfl

/-- The open immersion Gm → A¹. -/
def toA1 (R : Type u) [CommRing R] : Gm R ⟶ A1 R :=
  ⟨openEmbedding R, openEmbedding_π⟩

instance : IsOpenImmersion (toA1 R).hom :=
  inferInstanceAs (IsOpenImmersion (openEmbedding R))

lemma opensRange_toA1 : (toA1 R).hom.opensRange = (A1 R).X.basicOpen (A1.coord R) := by
  refine Eq.trans ?_ (basicOpen_eq_of_affine
    (R := .of (Polynomial R)) Polynomial.X).symm
  exact TopologicalSpace.Opens.ext
    (PrimeSpectrum.localization_away_comap_range (LaurentPolynomial R)
      (Polynomial.X (R := R)))

def coord (R : Type u) [CommRing R] : (Γ((Gm R).X, ⊤))ˣ :=
  ((isUnit_T (R := R) 1).map Sp.global).unit

lemma coord_val :
    (coord R : Γ((Gm R).X, ⊤)) = Sp.global (LaurentPolynomial.T 1) := rfl

@[simp] lemma toA1_coord : (toA1 R).hom.appTop (A1.coord R) = ↑(coord R) := by
  change (Sp.map (Polynomial.toLaurent (R := R))).appTop (Sp.global Polynomial.X)
    = Sp.global (LaurentPolynomial.T 1)
  rw [Sp.appTop_map_global, Polynomial.toLaurent_X]

lemma hom_ext {f g : Y ⟶ (Gm R).X}
    (h₁ : f ≫ (Gm R).π = g ≫ (Gm R).π)
    (h₂ : f.unitMap (coord R) = g.unitMap (coord R)) :
    f = g := by
  rw [← cancel_mono (toA1 R).hom]
  apply A1.hom_ext
  · simp [h₁]
  · rw [Scheme.Hom.comp_appTop_apply, Scheme.Hom.comp_appTop_apply, toA1_coord]
    exact congrArg Units.val h₂

def lift (π : Y ⟶ Sp R) (a : (Γ(Y, ⊤))ˣ) : Y ⟶ (Gm R).X :=
  Sp.adj.symm (LaurentPolynomial.eval₂ (Sp.adj π) a)

@[reassoc (attr := simp)] lemma lift_π (π : Y ⟶ Sp R) (a : (Γ(Y, ⊤))ˣ) :
    lift π a ≫ (Gm R).π = π := by
  apply Sp.adj.injective
  ext r
  rw [π_eq, lift, Sp.adj_comp_map, Equiv.apply_symm_apply, eval₂_C]

@[simp] lemma lift_coord (π : Y ⟶ Sp R) (a : (Γ(Y, ⊤))ˣ) :
    (lift π a).unitMap (coord R) = a := by
  apply Units.ext
  rw [lift, Scheme.Hom.val_unitMap, coord_val, Sp.adj_symm_appTop, eval₂_T,
      zpow_one]

lemma sft_ext {f g : X ⟶ Gm R}
    (h : f.hom.unitMap (coord R) = g.hom.unitMap (coord R)) : f = g :=
  SFT.Hom.ext <| hom_ext (by simp) h

/-- Build an SFT morphism into `Gm R` from its coordinate. -/
def ofCoord (a : (Γ(X.X, ⊤))ˣ) : X ⟶ Gm R := ⟨lift X.π a, lift_π _ _⟩

@[simp] lemma ofCoord_coord (a : (Γ(X.X, ⊤))ˣ) :
    Scheme.Hom.unitMap (X := no_index X.X) (ofCoord a).hom (coord R) = a :=
  lift_coord _ _

@[simp] lemma ofCoord_of (f : X ⟶ Gm R) :
    ofCoord (Scheme.Hom.unitMap (X := no_index X.X) f.hom (coord R)) = f :=
  sft_ext (ofCoord_coord _)

def homEquiv (X : SchFT R) : (X ⟶ Gm R) ≃ (Γ(X.X, ⊤))ˣ where
  toFun f := f.hom.unitMap (coord R)
  invFun := ofCoord
  left_inv := ofCoord_of
  right_inv := ofCoord_coord

/-- Base change. -/
def cart (g : Sp S ⟶ Sp R) : SFT.Cart g (Gm S) (Gm R) where
  hom := lift ((Gm S).π ≫ g) (coord S)
  pb := by
    refine IsPullback.mk' (lift_π _ _) ?_ ?_
    · intro Y a b h k
      apply hom_ext k
      rw [← lift_coord ((Gm S).π ≫ g) (coord S),
          ← Scheme.Hom.comp_unitMap, h, Scheme.Hom.comp_unitMap]
    · intro Y a b h
      refine ⟨lift b (a.unitMap (coord R)), ?_, lift_π _ _⟩
      apply hom_ext
      · simp [h]
      · simp

@[simp] lemma cart_coord (g : Sp S ⟶ Sp R) :
    (cart g).hom.unitMap (coord R) = coord S := lift_coord _ _

@[simp] lemma cart_id : cart (𝟙 (Sp R)) = SFT.Cart.id (Gm R) := by
  apply SFT.Cart.ext
  apply hom_ext
  · simp
  · simp

lemma cart_comp (f : Sp T ⟶ Sp S) (g : Sp S ⟶ Sp R) :
    cart (f ≫ g) = (cart f).comp (cart g) := by
  apply SFT.Cart.ext
  apply hom_ext
  · simp
  · simp

lemma cart_comm_iff {g : Sp S ⟶ Sp R} {X' : SchFT S} (a : SFT.Cart g X' X)
    (f : X' ⟶ Gm S) (f' : X ⟶ Gm R) :
    a.Comm (cart g) f f' ↔ f.hom.unitMap (coord S) =
      a.hom.unitMap (f'.hom.unitMap (coord R)) := by
  constructor
  · intro h
    rw [← cart_coord g, ← Scheme.Hom.comp_unitMap, h.eq,
        Scheme.Hom.comp_unitMap]
  · intro h
    apply hom_ext
    · simp
    · simp [h]

@[simp] lemma lift_coord_val (π : Y ⟶ Sp R) (a : (Γ(Y, ⊤))ˣ) :
    (lift π a).appTop ↑(coord R) = ↑a :=
  congrArg Units.val (lift_coord π a)

@[simp] lemma ofCoord_coord_val (a : (Γ(X.X, ⊤))ˣ) :
    Scheme.Hom.appTop (X := no_index X.X) (ofCoord a).hom ↑(coord R) = ↑a :=
  lift_coord_val _ a

@[simp] lemma cart_coord_val (g : Sp S ⟶ Sp R) :
    (cart g).hom.appTop ↑(coord R) = ↑(coord S) :=
  lift_coord_val _ _

lemma cart_comm_toA1 (g : Sp S ⟶ Sp R) :
    (cart g).Comm (A1.cart g) (toA1 S) (toA1 R) := by
  simp [A1.cart_comm_iff]

end Gm

/-! ### Global units on affine schemes -/

namespace Sp

def globalUnit : Rˣ ≃* (Γ(Sp R, ⊤))ˣ :=
  Units.mapEquiv global.toMulEquiv

@[simp] lemma val_globalUnit (a : Rˣ) :
    ↑(globalUnit a) = global (a : R) := rfl

@[simp] lemma val_globalUnit_symm (u : (Γ(Sp R, ⊤))ˣ) :
    (globalUnit.symm u : R) = global.symm ↑u := rfl

@[simp] lemma unitMap_map_globalUnit (f : R →+* S) (a : Rˣ) :
    (map f).unitMap (globalUnit a) = globalUnit (Units.map f.toMonoidHom a) :=
  Units.ext (appTop_map_global f _)

end Sp

namespace Scheme.pt

lemma evalUnit_def (x : Y.pt A) (u : (Γ(Y, ⊤))ˣ) :
    x.evalUnit u = Sp.globalUnit.symm (x.hom.unitMap u) := rfl

lemma globalUnit_evalUnit (x : Y.pt A) (u : (Γ(Y, ⊤))ˣ) :
    Sp.globalUnit (x.evalUnit u) = x.hom.unitMap u := by
  rw [evalUnit_def, MulEquiv.apply_symm_apply]

@[simp] lemma evalUnit_globalUnit (x : (Sp R).pt A) (a : Rˣ) :
    x.evalUnit (Sp.globalUnit a) = Units.map x.toRingHom.toMonoidHom a :=
  Units.ext (x.evalΓ_global _)

end Scheme.pt

/-! ### Points -/

variable {s t : (Sp R).pt A}

namespace A1

lemma pt_ext {x y : (A1 R).X.pt A}
    (h₁ : (A1 R).π.pt x = (A1 R).π.pt y)
    (h₂ : x.evalΓ (coord R) = y.evalΓ (coord R)) : x = y := by
  apply Scheme.pt.ext
  apply hom_ext (congrArg Scheme.pt.hom h₁)
  rw [← Scheme.pt.global_evalΓ, ← Scheme.pt.global_evalΓ, h₂]

/-- Relative points of `A1` via coordinates. -/
def ptEquiv (s : (Sp R).pt A) : (A1 R).pt s ≃ A where
  toFun x := x.val.evalΓ (coord R)
  invFun a := ⟨⟨lift s.hom (Sp.global a)⟩, Scheme.pt.ext (lift_π _ _)⟩
  right_inv a := by
    change Sp.global.symm ((lift _ _).appTop (coord R)) = a
    simp
  left_inv x := by
    apply Subtype.ext
    refine pt_ext (Eq.trans (Scheme.pt.ext (lift_π _ _)) x.property.symm) ?_
    change Sp.global.symm ((lift _ _).appTop (coord R)) = _
    simp

lemma ptEquiv_apply (x : (A1 R).pt s) :
    ptEquiv s x = x.val.evalΓ (coord R) := rfl

lemma ptEquiv_symm_hom (s : (Sp R).pt A) (a : A) :
    ((ptEquiv s).symm a).val.hom = lift s.hom (Sp.global a) := rfl

@[simp] lemma ptEquiv_cast (x : (A1 R).pt s) (e : s = t) :
    ptEquiv t (x.cast e) = ptEquiv s x := rfl

@[simp] lemma ptEquiv_map (x : (A1 R).pt s) (f : A →+* B) :
    ptEquiv (s.map f) (x.map f) = f (ptEquiv s x) :=
  x.val.evalΓ_map _ _

lemma ptEquiv_pt (f : X ⟶ A1 R) (x : X.pt s) :
    ptEquiv s (f.pt x) = x.val.evalΓ (f.hom.appTop (coord R)) := rfl

@[simp] lemma ptEquiv_ofCoord_pt (a : Γ(X.X, ⊤)) (x : X.pt s) :
    ptEquiv s ((ofCoord a).pt x) = x.val.evalΓ a := by
  rw [ptEquiv_pt, ofCoord_coord]

@[simp] lemma ptEquiv_cart_pt (g : Sp R ⟶ Sp S) (x : (A1 R).pt s) :
    ptEquiv (g.pt s) ((cart g).pt x) = ptEquiv s x := by
  rw [ptEquiv_apply, SFT.Cart.pt_val, Scheme.pt.evalΓ_pt, cart_coord, ptEquiv_apply]

def sectionOf (r : R) : SFT.base (Sp R) ⟶ A1 R :=
  ofCoord (Sp.global r)

@[simp] lemma sectionOf_coord (r : R) :
    Scheme.Hom.appTop (X := Sp R) (sectionOf r).hom (coord R) = Sp.global r :=
  ofCoord_coord _

@[simp] lemma ptEquiv_sectionOf_pt (r : R) (x : (SFT.base (Sp R)).pt s) :
    ptEquiv s ((sectionOf r).pt x) = s.toRingHom r := by
  rw [SFT.basePt_unique x, ptEquiv_pt, sectionOf_coord]
  exact s.evalΓ_global _

lemma cart_comm_sectionOf (f : R →+* S) (r : R) :
    (SFT.Cart.base _).Comm (cart (Sp.map f))
      (sectionOf (f r)) (sectionOf r) := by
  rw [cart_comm_iff, sectionOf_coord, sectionOf_coord]
  exact (Sp.appTop_map_global f r).symm

end A1

namespace Gm

lemma pt_ext {x y : (Gm R).X.pt A}
    (h₁ : (Gm R).π.pt x = (Gm R).π.pt y)
    (h₂ : x.evalUnit (coord R) = y.evalUnit (coord R)) : x = y := by
  apply Scheme.pt.ext
  apply hom_ext (congrArg Scheme.pt.hom h₁)
  rw [← Scheme.pt.globalUnit_evalUnit, ← Scheme.pt.globalUnit_evalUnit, h₂]

/-- Relative points of `Gm` via coordinates. -/
def ptEquiv (s : (Sp R).pt A) : (Gm R).pt s ≃ Aˣ where
  toFun x := x.val.evalUnit (coord R)
  invFun a := ⟨⟨lift s.hom (Sp.globalUnit a)⟩, Scheme.pt.ext (lift_π _ _)⟩
  right_inv a := by
    change Sp.globalUnit.symm ((lift _ _).unitMap (coord R)) = a
    simp
  left_inv x := by
    apply Subtype.ext
    refine pt_ext (Eq.trans (Scheme.pt.ext (lift_π _ _)) x.property.symm) ?_
    change Sp.globalUnit.symm ((lift _ _).unitMap (coord R)) = _
    simp

lemma ptEquiv_apply (x : (Gm R).pt s) :
    ptEquiv s x = x.val.evalUnit (coord R) := rfl

lemma ptEquiv_symm_hom (s : (Sp R).pt A) (a : Aˣ) :
    ((ptEquiv s).symm a).val.hom = lift s.hom (Sp.globalUnit a) := rfl

@[simp] lemma ptEquiv_cast (x : (Gm R).pt s) (e : s = t) :
    ptEquiv t (x.cast e) = ptEquiv s x := rfl

@[simp] lemma ptEquiv_map (x : (Gm R).pt s) (f : A →+* B) :
    ptEquiv (s.map f) (x.map f) = Units.map f.toMonoidHom (ptEquiv s x) :=
  x.val.evalUnit_map _ _

lemma ptEquiv_pt (f : X ⟶ Gm R) (x : X.pt s) :
    ptEquiv s (f.pt x) = x.val.evalUnit (f.hom.unitMap (coord R)) := rfl

@[simp] lemma ptEquiv_ofCoord_pt (a : (Γ(X.X, ⊤))ˣ) (x : X.pt s) :
    ptEquiv s ((ofCoord a).pt x) = x.val.evalUnit a := by
  rw [ptEquiv_pt, ofCoord_coord]

@[simp] lemma ptEquiv_cart_pt (g : Sp R ⟶ Sp S) (x : (Gm R).pt s) :
    ptEquiv (g.pt s) ((cart g).pt x) = ptEquiv s x := by
  rw [ptEquiv_apply, SFT.Cart.pt_val, Scheme.pt.evalUnit_pt, cart_coord, ptEquiv_apply]

def sectionOf (r : Rˣ) : SFT.base (Sp R) ⟶ Gm R :=
  ofCoord (Sp.globalUnit r)

@[simp] lemma sectionOf_coord (r : Rˣ) :
    Scheme.Hom.unitMap (X := Sp R) (sectionOf r).hom (coord R) = Sp.globalUnit r :=
  ofCoord_coord _

@[simp] lemma ptEquiv_sectionOf_pt (r : Rˣ) (x : (SFT.base (Sp R)).pt s) :
    ptEquiv s ((sectionOf r).pt x) = Units.map s.toRingHom.toMonoidHom r := by
  rw [SFT.basePt_unique x, ptEquiv_pt, sectionOf_coord]
  exact s.evalUnit_globalUnit _

lemma cart_comm_sectionOf (f : R →+* S) (r : Rˣ) :
    (SFT.Cart.base _).Comm (cart (Sp.map f))
      (sectionOf (Units.map f.toMonoidHom r)) (sectionOf r) := by
  rw [cart_comm_iff, sectionOf_coord, sectionOf_coord]
  exact (Sp.unitMap_map_globalUnit f r).symm


@[simp] lemma sectionOf_coord_val (r : Rˣ) :
    Scheme.Hom.appTop (X := Sp R) (sectionOf r).hom ↑(coord R) =
      Sp.global (r : R) :=
  congrArg Units.val (sectionOf_coord _)

@[simp] lemma ptEquiv_toA1_pt (x : (Gm R).pt s) :
    A1.ptEquiv s ((toA1 R).pt x) = ↑(ptEquiv s x) := by
  rw [A1.ptEquiv_pt, toA1_coord, ptEquiv_apply, Scheme.pt.val_evalUnit]

@[reassoc (attr := simp)] lemma sectionOf_toA1 (r : Rˣ) :
    sectionOf r ≫ toA1 R = A1.sectionOf (r : R) := by
  apply A1.sft_ext
  change ((sectionOf r).hom ≫ (toA1 R).hom).appTop (A1.coord R) = _
  rw [Scheme.Hom.comp_appTop_apply, toA1_coord]
  simp

end Gm

/-- Sections of separated schemes are closed immersions. -/
instance SFT.Hom.isClosedImmersion_from_base {Z : Scheme.{u}} {W : SFT Z}
    (f : SFT.base Z ⟶ W) : IsClosedImmersion f.hom := by
  have : IsClosedImmersion (f.hom ≫ W.π) := by
    rw [f.over]
    exact inferInstanceAs (IsClosedImmersion (𝟙 Z))
  exact IsClosedImmersion.of_comp f.hom W.π

end AlgebraicGeometry
