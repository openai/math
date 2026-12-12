module

public import OAI.NumberTheory.Transcendence.Geo.Limit.Base
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-! # Direct limits of rings and corresponding towers -/

@[expose] public section
noncomputable section
open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread
universe u
variable {I J : Type u} [Preorder I] [Preorder J]

/-- Covariant system of rings. -/
structure RingTower (I : Type u) [Preorder I] where
  obj : I → CommRingCat.{u}
  map : ∀ {i j : I}, i ≤ j → (obj i ⟶ obj j)
  map_refl (i : I) : map (le_refl i) = 𝟙 _
  map_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    map hij ≫ map hjk = map (hij.trans hjk)

namespace RingTower

attribute [simp] map_refl
attribute [reassoc (attr := simp)] map_comp

variable (R : RingTower I)

@[simp] lemma map_map {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : R.obj i) :
    R.map hjk (R.map hij x) = R.map (hij.trans hjk) x :=
  ConcreteCategory.congr_hom (R.map_comp ..) x

/-- Corresponding tower of spectra. -/
@[implicit_reducible] def spec : Tower I where
  obj i := Spec (R.obj i)
  map h := Spec.map (R.map h)
  map_refl _ := by simp
  map_comp _ _ := by rw [← Spec.map_comp, map_comp]

@[simp] lemma spec_obj (i : I) : R.spec.obj i = Spec (R.obj i) := rfl

@[simp] lemma spec_map {i j : I} (h : i ≤ j) : R.spec.map h = Spec.map (R.map h) := rfl

instance (i : I) : IsAffine (R.spec.obj i) := by rw [spec_obj]; infer_instance

variable [OrderTop I]

/-- Elementwise conditions for colimit at apex. -/
class Good : Prop where
  surj (x : R.obj ⊤) : ∃ i ≠ ⊤, ∃ a : R.obj i, R.map le_top a = x
  inj {i : I} (hi : i ≠ ⊤) (a b : R.obj i)
    (h : R.map le_top a = R.map le_top b) :
    ∃ j ≠ ⊤, ∃ hij : i ≤ j, R.map hij a = R.map hij b

abbrev diagram : Stage I ⥤ CommRingCat where
  obj i := R.obj i
  map f := R.map (leOfHom f)
  map_id _ := R.map_refl _
  map_comp _ _ := (R.map_comp ..).symm

abbrev cocone : Cocone R.diagram where
  pt := R.obj ⊤
  ι := {
    app := fun _ => R.map le_top
    naturality := fun _ _ _ => (R.map_comp ..).trans (Category.comp_id _).symm
  }

variable [Stages I]

lemma good_iff : R.Good ↔ Nonempty (IsColimit R.cocone) := by
  constructor
  · intro h
    have := reflectsColimit_of_reflectsIsomorphisms R.diagram (forget _)
    refine ⟨isColimitOfReflects (forget _) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)⟩
    · intro x
      obtain ⟨i, hi, a, ha⟩ := Good.surj (R := R) x
      exact ⟨⟨i, hi⟩, a, ha.symm⟩
    · intro i a b e
      obtain ⟨j, hj, hij, ej⟩ := Good.inj (R := R) i.2 a b e
      exact ⟨⟨j, hj⟩, homOfLE hij, ej⟩
  · rintro ⟨h⟩
    let h' := isColimitOfPreserves (forget _) h
    constructor
    · intro x
      obtain ⟨i, a, e⟩ := Types.jointly_surjective_of_isColimit h' x
      exact ⟨i, i.2, a, e⟩
    · intro i hi a b e
      obtain ⟨j, f, ej⟩ :=
        (Types.FilteredColimit.isColimit_eq_iff' h' (i := ⟨i, hi⟩) a b).mp e
      exact ⟨j, j.2, leOfHom f, ej⟩

instance [R.Good] : R.spec.Good where
  qc _ := inferInstance
  qs _ := inferInstance
  affine _ := inferInstance
  limiting := by
    obtain ⟨h⟩ := R.good_iff.mp inferInstance
    exact ⟨isLimitOfPreserves Scheme.Spec h.op⟩

lemma good_of_spec (h : R.spec.Limiting) : R.Good := by
  obtain ⟨h⟩ := h
  have h' : IsLimit R.cocone.op := isLimitOfReflects Scheme.Spec h
  exact R.good_iff.mpr ⟨h'.unop⟩

omit [Stages I] [OrderTop I] in
@[implicit_reducible] def reindex (r : J → I) (hr : Monotone r) : RingTower J where
  obj j := R.obj (r j)
  map h := R.map (hr h)
  map_refl _ := R.map_refl _
  map_comp _ _ := R.map_comp _ _

lemma good_reindex [R.Good] [OrderTop J] [Stages J]
    (r : J → I) (hr : Monotone r) (ht : r ⊤ = ⊤) (hne : ∀ j, j ≠ ⊤ → r j ≠ ⊤)
    (hcf : ∀ i, i ≠ ⊤ → ∃ j ≠ ⊤, i ≤ r j) :
    (R.reindex r hr).Good :=
  good_of_spec _ ((R.spec.limiting_reindex_iff r hr ht hne hcf).mpr R.spec.limiting)

variable [R.Good]

lemma eventually_lift (x : R.obj ⊤) :
    ∀ᶠ i in stages I, ∃ a : R.obj i, R.map le_top a = x := by
  obtain ⟨i, hi, a, rfl⟩ := Good.surj x
  filter_upwards [eventually_ge_stages hi] with j hij
  exact ⟨R.map hij a, R.map_map ..⟩

lemma eventually_eq {i : I} (hi : i ≠ ⊤) {a b : R.obj i}
    (h : R.map le_top a = R.map le_top b) :
    ∀ᶠ j in stages I, ∃ hij : i ≤ j, R.map hij a = R.map hij b := by
  obtain ⟨j, hj, hij, e⟩ := Good.inj hi a b h
  filter_upwards [eventually_ge_stages hj] with k hjk
  exact ⟨hij.trans hjk, by rw [← map_map _ hij hjk, e, map_map]⟩

end RingTower

namespace Tower

variable (X : Tower I)

/-- Ring tower of global sections. -/
@[implicit_reducible] def gamma : RingTower I where
  obj i := Γ(X.obj i, ⊤)
  map h := (X.map h).appTop
  map_refl _ := by simp
  map_comp _ _ := by rw [← Scheme.Hom.comp_appTop, X.map_comp]

@[simp] lemma gamma_obj (i : I) : X.gamma.obj i = Γ(X.obj i, ⊤) := rfl
@[simp] lemma gamma_map {i j : I} (h : i ≤ j) :
    X.gamma.map h = (X.map h).appTop := rfl

instance [OrderTop I] [Stages I] [X.Good] : X.gamma.Good where
  surj x := by
    obtain ⟨i, a, h⟩ := exists_appTop_π_eq_of_isLimit _ _ X.isLimit x
    exact ⟨_, i.unop.2, a, h.symm⟩
  inj {i} hi a b h := by
    obtain ⟨j, f, e⟩ := exists_appTop_map_eq_zero_of_isLimit _ _ X.isLimit
      (i := .op ⟨i, hi⟩) (a - b) (by rw [map_sub]; exact sub_eq_zero.mpr h)
    rw [map_sub] at e
    exact ⟨_, j.unop.2, leOfHom f.unop, sub_eq_zero.mp e⟩

lemma good_of_gamma [OrderTop I] [Stages I] [∀ i, IsAffine (X.obj i)]
    (h : X.gamma.Good) : X.Good := by
  have hc : X.Cartesian X.gamma.spec (fun i => (X.obj i).toSpecΓ) := by
    intro i j hij
    exact IsPullback.of_vert_isIso ⟨Scheme.toSpecΓ_naturality _⟩
  exact hc.good_of_qcqs (fun _ => inferInstance) fun _ => inferInstance

end Tower

namespace RingTower

section
variable (R : RingTower I) {A : CommRingCat.{u}} (φ : ∀ i, R.obj i ⟶ A)

@[implicit_reducible] def withTopObj (A : CommRingCat.{u}) : WithTop I → CommRingCat.{u} :=
  WithTop.recTopCoe A R.obj

def withTopMap : ∀ i j, i ≤ j → (R.withTopObj A i ⟶ R.withTopObj A j) :=
  WithTop.recTopCoe
    (WithTop.recTopCoe (fun _ => 𝟙 A) (fun j h => (WithTop.not_top_le_coe j h).elim))
    (fun i => WithTop.recTopCoe (fun _ => φ i) (fun _ h => R.map (WithTop.coe_le_coe.mp h)))

variable (hφ : ∀ i j (h : i ≤ j), R.map h ≫ φ j = φ i)

/-- Adjoin apex. -/
@[implicit_reducible] def withTop : RingTower (WithTop I) where
  obj := R.withTopObj A
  map := R.withTopMap φ _ _
  map_refl i := by
    cases i using WithTop.recTopCoe
    · rfl
    · exact R.map_refl _
  map_comp {i j k} hij hjk := by
    cases j using WithTop.recTopCoe with
    | top =>
      cases k using WithTop.recTopCoe with
      | top => exact Category.comp_id _
      | coe k => exact (WithTop.not_top_le_coe k hjk).elim
    | coe j =>
      cases i using WithTop.recTopCoe with
      | top => exact (WithTop.not_top_le_coe j hij).elim
      | coe i =>
        cases k using WithTop.recTopCoe with
        | top => exact hφ i j (WithTop.coe_le_coe.mp hij)
        | coe k => exact R.map_comp (WithTop.coe_le_coe.mp hij) (WithTop.coe_le_coe.mp hjk)

@[simp] lemma withTop_obj_top : (R.withTop φ hφ).obj ⊤ = A := rfl
@[simp] lemma withTop_obj_coe (i : I) : (R.withTop φ hφ).obj (↑i) = R.obj i := rfl

@[simp] lemma withTop_map_top (i : I) :
    (R.withTop φ hφ).map (i := ↑i) le_top = φ i := rfl

@[simp] lemma withTop_map_coe {i j : I} (h : (↑i : WithTop I) ≤ ↑j) :
    (R.withTop φ hφ).map h = R.map (WithTop.coe_le_coe.mp h) := rfl

lemma good_withTop
    (surj : ∀ x : A, ∃ i a, φ i a = x)
    (inj : ∀ i a b, φ i a = φ i b → ∃ j, ∃ h : i ≤ j, R.map h a = R.map h b) :
    (R.withTop φ hφ).Good where
  surj x := by
    obtain ⟨i, a, e⟩ := surj x
    exact ⟨↑i, WithTop.coe_ne_top, a, e⟩
  inj {i} hi := by
    obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    intro a b e
    obtain ⟨j, h, e'⟩ := inj i a b e
    exact ⟨↑j, WithTop.coe_ne_top, WithTop.coe_le_coe.mpr h, e'⟩

end

section
variable {A : Type u} [CommRing A] {B : Type*} [SetLike B A] [SubringClass B A]
  [Preorder B] [IsConcreteLE B A]
  (s : I → B) (hs : Monotone s)

@[implicit_reducible] def subrings : RingTower I where
  obj i := CommRingCat.of (s i)
  map {i j} h := CommRingCat.ofHom ((SubringClass.subtype (s i)).codRestrict (s j)
    (fun x => SetLike.coe_subset_coe.mpr (hs h) x.2))
  map_refl _ := rfl
  map_comp _ _ := rfl

/-- Tower for an increasing system of subrings. Uses the commutative ring instance
from `SubringClass`; for e.g. subalgebras check defeq at default transparency
(not necessarily instance transparency). Similarly, reduction on `WithTop`
constructors may need default transparency. -/
@[implicit_reducible] def union : RingTower (WithTop I) :=
  (subrings s hs).withTop (A := CommRingCat.of A)
    (fun i => CommRingCat.ofHom (SubringClass.subtype (s i))) (fun _ _ _ => rfl)

@[simp] lemma union_obj_top : (union s hs).obj ⊤ = CommRingCat.of A := rfl

@[simp] lemma union_obj_coe (i : I) :
    (union s hs).obj (↑i) = CommRingCat.of (s i) := rfl

@[simp] lemma union_map_top (i : I) :
    (union s hs).map (i := ↑i) le_top =
      CommRingCat.ofHom (SubringClass.subtype (s i)) := rfl

lemma good_union (h : ∀ x : A, ∃ i, x ∈ s i) : (union s hs).Good := by
  apply good_withTop
  · intro x
    obtain ⟨i, hi⟩ := h x
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  · intro i a b e
    have hab : a = b := Subtype.ext e
    exact ⟨i, le_rfl, by rw [hab]⟩

end

end RingTower

end OAI.NumberTheory.Transcendence.Spread
