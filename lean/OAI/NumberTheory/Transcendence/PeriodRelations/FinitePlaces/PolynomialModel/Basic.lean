module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.GenericFiber
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# PolynomialModel models

The affine chart category for a boundary presentation. All objects have
smooth generic fiber. A model presents an analytic space (tube of its
special fiber in the formal completion). Our rings are finitely presented,
not complete. Morphisms are honest polynomial model maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

/-- A finitely presented affine model smooth on inverting p. -/
structure PolynomialModel (R : Type) [CommRing R] (p : ℕ) where
  A : Type
  [comm : CommRing A]
  [alg : Algebra R A]
  [fp : Algebra.FinitePresentation R A]
  [smooth : Algebra.Smooth R (PolynomialModel.Loc p A)]

namespace PolynomialModel

attribute [instance] comm alg fp smooth

variable {R : Type} [CommRing R] {p : ℕ}

lemma gs (D : PolynomialModel R p) : GS p (algebraMap R D.A) :=
  gs_iff_smooth_loc.mpr inferInstance

structure Hom (D E : PolynomialModel R p) where
  algh : E.A →ₐ[R] D.A

instance : Category (PolynomialModel R p) where
  Hom := Hom
  id _ := ⟨AlgHom.id R _⟩
  comp f g := ⟨f.algh.comp g.algh⟩

variable {D E F : PolynomialModel R p}

@[ext] lemma hom_ext {f g : D ⟶ E} (h : f.algh = g.algh) : f = g := by cases f; cases g; cases h; rfl

def hom (g : E.A →ₐ[R] D.A) : D ⟶ E := ⟨g⟩

@[simp] lemma hom_algh (g : E.A →ₐ[R] D.A) : (hom g).algh = g := rfl
@[simp] lemma id_algh (D : PolynomialModel R p) : (𝟙 D : D ⟶ D).algh = AlgHom.id _ _ := rfl
@[simp] lemma comp_algh (f : D ⟶ E) (g : E ⟶ F) :
    (f ≫ g).algh = f.algh.comp g.algh := rfl

/-- Constructor from the generic lifting property. -/
@[implicit_reducible] def mkGS (A : Type) [CommRing A] [Algebra R A] [Algebra.FinitePresentation R A]
    (h : GS p (algebraMap R A)) : PolynomialModel R p where
  A := A
  smooth := gs_iff_smooth_loc.mp h

/-- Constructor for smooth models. -/
@[implicit_reducible] def ofSmooth (R : Type) [CommRing R] (p : ℕ) (A : Type) [CommRing A]
    [Algebra R A] [Algebra.Smooth R A] : PolynomialModel R p :=
  mkGS A (.of_formallySmooth inferInstance)

@[implicit_reducible] def over (D : PolynomialModel R p) (A : Type) [CommRing A] [Algebra R A] [Algebra D.A A]
    [IsScalarTower R D.A A] [Algebra.FinitePresentation D.A A]
    (h : GS p (algebraMap D.A A)) : PolynomialModel R p :=
  haveI := Algebra.FinitePresentation.trans R D.A A
  mkGS A (IsScalarTower.algebraMap_eq R D.A A ▸ D.gs.trans h)

@[implicit_reducible] def tensor (D E : PolynomialModel R p) : PolynomialModel R p :=
  over D (D.A ⊗[R] E.A) (E.gs.sq (RSq.tensor ..).flip)

@[implicit_reducible] def proj1 (D E : PolynomialModel R p) : tensor D E ⟶ D :=
  hom Algebra.TensorProduct.includeLeft

@[implicit_reducible] def proj2 (D E : PolynomialModel R p) : tensor D E ⟶ E :=
  hom Algebra.TensorProduct.includeRight

@[implicit_reducible] def lift (f : F ⟶ D) (g : F ⟶ E) : F ⟶ tensor D E :=
  hom (Algebra.TensorProduct.lift f.algh g.algh (fun _ _ ↦ .all ..))

lemma lift_proj1 (f : F ⟶ D) (g : F ⟶ E) : lift f g ≫ proj1 .. = f := by
  ext
  simp [proj1,lift]
  erw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul]; simp
lemma lift_proj2 (f : F ⟶ D) (g : F ⟶ E) : lift f g ≫ proj2 .. = g := by
  ext
  simp [proj2,lift]
  erw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul]; simp

lemma tensor_ext {a b : F ⟶ tensor D E} (h₁ : a ≫ proj1 .. = b ≫ proj1 ..)
    (h₂ : a ≫ proj2 .. = b ≫ proj2 ..) : a = b := by
  apply hom_ext
  exact Algebra.TensorProduct.ext (congrArg Hom.algh h₁) (congrArg Hom.algh h₂)

instance : CartesianMonoidalCategory (PolynomialModel R p) :=
  .ofChosenFiniteProducts
    ⟨asEmptyCone (ofSmooth R p R),
      IsTerminal.ofUniqueHom (fun D ↦ hom (Algebra.ofId R D.A)) (by
        intro D f
        apply hom_ext
        exact Subsingleton.elim (α := R →ₐ[R] D.A) _ _)⟩
    (fun D E ↦
      ⟨BinaryFan.mk (proj1 D E) (proj2 D E),
        BinaryFan.IsLimit.mk _ (fun f g ↦ lift f g) lift_proj1 lift_proj2
          (fun f g _ h₁ h₂ ↦ tensor_ext (h₁.trans (lift_proj1 f g).symm)
            (h₂.trans (lift_proj2 f g).symm))⟩)

instance : BraidedCategory (PolynomialModel R p) := .ofCartesianMonoidalCategory

/-! Affine line and Tate. -/

@[implicit_reducible] def line (R : Type) [CommRing R] (p : ℕ) : PolynomialModel R p :=
  mkGS (Polynomial R) (.of_formallySmooth inferInstance)

@[implicit_reducible] def away (D : PolynomialModel R p) (f : D.A) : PolynomialModel R p :=
  over D (Localization.Away f) (.of_formallySmooth inferInstance)

@[implicit_reducible] def jaway (D : PolynomialModel R p) (f : D.A) : D.away f ⟶ D :=
  hom (IsScalarTower.toAlgHom R D.A (Localization.Away f))

@[implicit_reducible] def torus (R : Type) [CommRing R] (p : ℕ) : PolynomialModel R p :=
  (line R p).away Polynomial.X

@[implicit_reducible] def jtorus (R : Type) [CommRing R] (p : ℕ) :
    torus R p ⟶ line R p := jaway ..

lemma fst_algh (D E : PolynomialModel R p) :
    (CartesianMonoidalCategory.fst D E).algh = Algebra.TensorProduct.includeLeft := rfl
lemma snd_algh (D E : PolynomialModel R p) :
    (CartesianMonoidalCategory.snd D E).algh = Algebra.TensorProduct.includeRight := rfl

abbrev Hom.rh (f : D ⟶ E) : E.A →+* D.A := f.algh.toRingHom

@[simp] lemma id_rh (D : PolynomialModel R p) : (𝟙 D : D ⟶ D).rh = RingHom.id _ := rfl
@[simp] lemma comp_rh (f : D ⟶ E) (g : E ⟶ F) :
    (f ≫ g).rh = f.rh.comp g.rh := rfl
lemma hom_ext_ring {f g : D ⟶ E} (h : f.rh = g.rh) : f = g :=
  hom_ext (AlgHom.ext (RingHom.congr_fun h))

/-!
## Elementary relations

These geometric conditions will specify a finite-diagram presentation.
-/

open Function

/-- If p is a unit on D, the special fiber (hence the tube) is empty. -/
def Null (D : PolynomialModel R p) : Prop := IsUnit (p : D.A)

/-- Closed immersion that is an isomorphism on generic fibers. -/
structure Trim (f : E ⟶ D) : Prop where
  surj : Surjective f.rh
  gi : GI p f.rh

/-- Étale neighborhood inducing an isomorphism mod p. -/
structure Nis (f : E ⟶ D) : Prop where
  etale : f.rh.Etale
  iso {T : Type} [CommRing T] (h : (p : T) = 0) :
    Bijective (fun b : E.A →+* T ↦ b.comp f.rh)

section

variable {A B : Type} [CommRing A] [CommRing B]

/-- The two elements generate the unit ideal after inverting p. -/
def GC (p : ℕ) (x y : A) : Prop :=
  IsCoprime (algebraMap A (Loc p A) x) (algebraMap A (Loc p A) y)

/-- Principal localization. -/
structure Open (x : A) (f : A →+* B) : Prop where
  unit : IsUnit (f x)
  lift {T : Type} [CommRing T] (a : A →+* T)
    (h : IsUnit (a x)) : ∃ b : B →+* T, b.comp f = a
  uniq {T : Type} [CommRing T] {b c : B →+* T}
    (e : b.comp f = c.comp f) : b = c

/-- B = A[t]/(xt-y), a chart of a cut. -/
structure Side (x y : A) (f : A →+* B) (t : B) : Prop where
  eqn : f x * t = f y
  lift {T : Type} [CommRing T] (a : A →+* T)
    (s : T) (e : a x * s = a y) : ∃ b : B →+* T, b.comp f = a ∧ b t = s
  uniq {T : Type} [CommRing T] {b c : B →+* T}
    (e : b.comp f = c.comp f) (e' : b t = c t) : b = c

end

/-- A rational cut: chart with y/x, chart with x/y, intersection inverting
those coordinates. -/
structure Cut (D : PolynomialModel R p) (x y : D.A) where
  gc : GC p x y
  L : PolynomialModel R p
  F : PolynomialModel R p
  M : PolynomialModel R p
  l : L ⟶ D
  r : F ⟶ D
  t : L.A
  u : F.A
  left : Side x y l.rh t
  right : Side y x r.rh u
  i : M ⟶ L
  j : M ⟶ F
  il : Open t i.rh
  jr : Open u j.rh
  inv : i.rh t * j.rh u = 1
  sq : i ≫ l = j ≫ r

open Polynomial

/-- Degree specification also in case of trivial ring. -/
structure ofDeg {A : Type} [CommRing A] (q : A[X]) (n : ℕ) : Prop where
  top : q.coeff n = 1
  van {i : ℕ} (h : n < i) : q.coeff i = 0

def GSep {A : Type} [CommRing A] (p : ℕ) (q : A[X]) : Prop :=
  (q.map (algebraMap A (Loc p A))).Separable

/-- Universal ordered splitting algebra. -/
structure Orders {A B : Type} [CommRing A] [CommRing B]
    (q : A[X]) (f : A →+* B) {n : ℕ} (z : Fin n → B) : Prop where
  fac : q.map f = ∏ i, (X - C (z i))
  lift {T : Type} [CommRing T] (a : A →+* T) (t : Fin n → T)
    (e : q.map a = ∏ i, (X - C (t i))) : ∃ b : B →+* T, b.comp f = a ∧ b ∘ z = t

  uniq {T : Type} [CommRing T] {b c : B →+* T}
    (e : b.comp f = c.comp f) (e' : b ∘ z = c ∘ z) : b = c

/-- Sₙ cover ordering roots of a monic polynomial separable after inverting p. -/
structure Splitter (D : PolynomialModel R p) (q : D.A[X]) (n : ℕ) where
  deg : ofDeg q n
  sep : GSep p q
  E : PolynomialModel R p
  f : E ⟶ D
  z : Fin n → E.A
  orders : Orders q f.rh z
  perm : Equiv.Perm (Fin n) → (E ⟶ E)
  over (s) : perm s ≫ f = f
  eqn (s) : (perm s).rh ∘ z = z ∘ s

end PolynomialModel
end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces
