module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.Basic
public import OAI.NumberTheory.Transcendence.Geo.Betti.Dual
public import OAI.NumberTheory.Transcendence.Geo.Betti.Path
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.SurfaceForm.Basic
public import OAI.NumberTheory.Transcendence.Geo.An.Plots

/-!
# First homology: basic vocabulary

For Paper 5 (iterated integrals).

* `hCoe`, `hBase`, `hConj`: change of coefficients
* `hMap`: functoriality
* `kr`: Kronecker pairing
* `loop`: Hurewicz map
* `inter`, `sf`: intersection form
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve

open Betti
open scoped ComplexConjugate

variable (Y : Curve)

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

def hCoe (σ : R →+* S) : Y.H R →ₛₗ[σ] Y.H S :=
  ((frame Y.C).chainPost σ.toAddMonoidHom).HSemilinear
    ((frame Y.C).chainPost_semilinear _ _ (fun r a => σ.map_mul r a)) _

@[simp]
lemma hCoe_id (x : Y.H R) :
    Y.hCoe (.id R) x = x := by
  simp only [hCoe, Cx.Hom.HSemilinear_apply,
    show (RingHom.id R).toAddMonoidHom = AddMonoidHom.id _ from rfl,
    Frame.chainPost_id, Cx.Hom.id_H, AddMonoidHom.id_apply]

lemma hCoe_comp (τ : S →+* T) (σ : R →+* S) (x : Y.H R) :
    Y.hCoe (τ.comp σ) x = Y.hCoe τ (Y.hCoe σ x) := by
  simp only [hCoe, Cx.Hom.HSemilinear_apply,
    show (τ.comp σ).toAddMonoidHom = τ.toAddMonoidHom.comp σ.toAddMonoidHom from rfl,
    Frame.chainPost_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

variable (R S) in
def hBase [Algebra R S] : Y.H R →ₗ[R] Y.H S where
  __ := Y.hCoe (algebraMap R S)
  map_smul' r x := by
    change Y.hCoe _ (r • x) = r • Y.hCoe _ x
    rw [map_smulₛₗ, algebraMap_smul]

lemma hBase_apply [Algebra R S] (x : Y.H R) :
    Y.hBase R S x = Y.hCoe (algebraMap R S) x := rfl

@[simp]
lemma hBase_self (x : Y.H R) : Y.hBase R R x = x := Y.hCoe_id x

lemma hBase_hBase [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] (x : Y.H R) :
    Y.hBase S T (Y.hBase R S x) = Y.hBase R T x := by
  simp only [hBase_apply]
  rw [← hCoe_comp, ← IsScalarTower.algebraMap_eq R S T]

abbrev hConj : Y.H ℂ →ₗ⋆[ℂ] Y.H ℂ := Y.hCoe conj

@[simp] lemma hConj_hConj (x : Y.H ℂ) : Y.hConj (Y.hConj x) = x := by
  unfold hConj
  rw [← hCoe_comp, show (starRingEnd ℂ).comp (starRingEnd ℂ) = .id ℂ by ext x; simp, hCoe_id]

@[simp] lemma hConj_hBase_real (x : Y.H ℝ) :
    Y.hConj (Y.hBase ℝ ℂ x) = Y.hBase ℝ ℂ x := by
  unfold hConj
  rw [hBase_apply, ← hCoe_comp,
    show (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ by ext x; simp]

@[simp] lemma hConj_hBase_rat (x : Y.H ℚ) :
    Y.hConj (Y.hBase ℚ ℂ x) = Y.hBase ℚ ℂ x := by
  rw [← Y.hBase_hBase (S := ℝ), hConj_hBase_real]

@[simp] lemma hConj_hBase_int (x : Y.H ℤ) :
    Y.hConj (Y.hBase ℤ ℂ x) = Y.hBase ℤ ℂ x := by
  rw [← Y.hBase_hBase (S := ℝ), hConj_hBase_real]

section

variable {X Y Z : Curve}

variable (R) in
def hMap (f : X.X ⟶ Y.X) : X.H R →ₗ[R] Y.H R :=
  (Betti.push R (f.an MixedTate.qfiber)).HLinear (push_linear R _) _

@[simp]
lemma hMap_id (x : Y.H R) : hMap R (𝟙 Y.X) x = x := by
  simp only [hMap, Cx.Hom.HLinear_apply, SFT.id_an, push_id, Cx.Hom.id_H,
    AddMonoidHom.id_apply]

lemma hMap_comp (f : X.X ⟶ Y.X) (g : Y.X ⟶ Z.X) (x : X.H R) :
    hMap R (f ≫ g) x = hMap R g (hMap R f x) := by
  simp only [hMap, Cx.Hom.HLinear_apply, SFT.comp_an, push_comp, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply]

lemma hMap_hCoe (σ : R →+* S) (f : X.X ⟶ Y.X) (x : X.H R) :
    hMap S f (X.hCoe σ x) = Y.hCoe σ (hMap R f x) := by
  simp only [hMap, hCoe, Cx.Hom.HLinear_apply, Cx.Hom.HSemilinear_apply, push_def,
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, Frame.Hom.chainPost_chainMap]

lemma hMap_hBase [Algebra R S] (f : X.X ⟶ Y.X) (x : X.H R) :
    hMap S f (X.hBase R S x) = Y.hBase R S (hMap R f x) :=
  hMap_hCoe _ f x

end

variable (R)

/-- Kronecker pairing. -/
def kr : cohom R Y.C 1 →ₗ[R] Module.Dual R (Y.H R) :=
  (frame Y.C).evalH R (add_neg_cancel 1)

/-- Hurewicz map, characterized by cycle evaluation into any module. -/
def loopAdd (x : Y.C) : Additive (FundamentalGroup Y.C x) →+ Y.H R :=
  Classical.epsilon fun g => ∀ {A : Type} [AddCommGroup A] [Module R A]
    (a : cohom A Y.C 1) p,
    (frame Y.C).evalH R (add_neg_cancel 1) a (g p) = character x a p

/-- Class of a loop. -/
def loop {x : Y.C} (p : _root_.Path.Homotopic.Quotient x x) : Y.H R :=
  Y.loopAdd R x (Additive.ofMul p)

@[simp]
lemma loop_refl (x : Y.C) : Y.loop R (.refl x) = 0 :=
  (Y.loopAdd R x).map_zero

@[simp]
lemma loop_trans {x : Y.C} (p q : _root_.Path.Homotopic.Quotient x x) :
    Y.loop R (p.trans q) = Y.loop R p + Y.loop R q :=
  ((Y.loopAdd R x).map_add (Additive.ofMul q) (Additive.ofMul p)).trans (add_comm _ _)

@[simp]
lemma loop_symm {x : Y.C} (p : _root_.Path.Homotopic.Quotient x x) :
    Y.loop R p.symm = -Y.loop R p :=
  (Y.loopAdd R x).map_neg (Additive.ofMul p)

/-- Trace of cup product. -/
def cupTrace : cohom R Y.C 1 →ₗ[R] cohom R Y.C 1 →ₗ[R] R :=
  (cupH (show 1 + 1 = _ from rfl)).compr₂ (compactTrace R Y.C 1)

/-- Poincaré duality map. -/
def pd : cohom R Y.C 1 →ₗ[R] Y.H R :=
  Classical.epsilon fun g => ∀ a b, Y.kr R b (g a) = Y.cupTrace R a b

def interAlt :
    {g : Y.H R →ₗ[R] Y.H R →ₗ[R] R // ∀ x, g x x = 0} :=
  have : Nonempty {g : Y.H R →ₗ[R] Y.H R →ₗ[R] R // ∀ x, g x x = 0} := ⟨⟨0, fun _ => rfl⟩⟩
  Classical.epsilon fun g => ∀ a x, g.1 x (Y.pd R a) = Y.kr R a x

/-- Intersection form. -/
def inter : Y.H R →ₗ[R] Y.H R →ₗ[R] R := (Y.interAlt R).1

lemma inter_self (x : Y.H R) : Y.inter R x x = 0 := (Y.interAlt R).2 _

/-- Intersection form over a field. -/
def sf (k : Type) [Field k] : SurfaceForm k (Y.H k) :=
  ⟨Y.inter k, Y.inter_self k⟩

lemma sf_prod {k : Type} [Field k] :
    (Y.sf k).prod = Y.inter k := rfl

/-- Duality facts (assembly node). -/
class PD : Prop where
  finite_h (Y : Curve) (R : Type) [CommRing R] : Module.Finite R (Y.H R)
  free_h (Y : Curve) (R : Type) [CommRing R] : Module.Free R (Y.H R)
  pd_bijective (Y : Curve) (R : Type) [CommRing R] : Function.Bijective (Y.pd R)
  kr_pd (Y : Curve) {R : Type} [CommRing R] (a b : cohom R Y.C 1) :
    Y.kr R b (Y.pd R a) = Y.cupTrace R a b
  inter_pd (Y : Curve) {R : Type} [CommRing R] (x : Y.H R) (a : cohom R Y.C 1) :
    Y.inter R x (Y.pd R a) = Y.kr R a x
  inter_flip_bijective (Y : Curve) (R : Type) [CommRing R] :
    Function.Bijective ((Y.inter R).flip)
  inter_hCoe (Y : Curve) {R S : Type} [CommRing R] [CommRing S]
      (σ : R →+* S) (x y : Y.H R) :
    Y.inter S (Y.hCoe σ x) (Y.hCoe σ y) = σ (Y.inter R x y)

export PD (finite_h free_h pd_bijective kr_pd inter_pd inter_flip_bijective inter_hCoe)
attribute [instance] PD.finite_h PD.free_h

section

variable [PD] (k : Type) [Field k]

instance good_sf : (Y.sf k).Good :=
  ⟨Y.finite_h _, Y.inter_flip_bijective k⟩

lemma sharp_kr (a : cohom k Y.C 1) :
    (Y.sf k).sharp (Y.kr k a) = Y.pd k a := by
  apply (Y.sf k).flat_injective
  rw [SurfaceForm.flat_sharp]
  exact LinearMap.ext fun _ => (Y.inter_pd _ a).symm

variable {k} {k' : Type} [Field k']

lemma sf_prod_hCoe (σ : k →+* k') (x y : Y.H k) :
    (Y.sf k').prod (Y.hCoe σ x) (Y.hCoe σ y) = σ ((Y.sf k).prod x y) :=
  Y.inter_hCoe σ x y

lemma sf_prod_hBase [Algebra k k'] (x y : Y.H k) :
    (Y.sf k').prod (Y.hBase k k' x) (Y.hBase k k' y) =
      algebraMap k k' ((Y.sf k).prod x y) :=
  Y.inter_hCoe (algebraMap k k') x y

lemma sf_prod_hConj (x y : Y.H ℂ) :
    (Y.sf ℂ).prod (Y.hConj x) (Y.hConj y) = conj ((Y.sf ℂ).prod x y) :=
  Y.inter_hCoe _ x y

end

/-- Dimension facts (assembly node). -/
class Rank : Prop extends PD where
  finite_form (Y : Curve) : Module.Finite qbar Y.Form
  finrank_h (Y : Curve) (R : Type) [CommRing R] [Nontrivial R] :
    Module.finrank R (Y.H R) = 2 * Y.genus

export Rank (finite_form finrank_h)
attribute [instance] Rank.finite_form

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve
