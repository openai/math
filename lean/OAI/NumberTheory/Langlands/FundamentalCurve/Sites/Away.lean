module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.BasicCover

/-!
# Canonical principal opens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

variable {k : Type} [CommRing k]
variable (R : CommAlgCat.{0} k)

/-- Canonical coordinate algebra of a principal open. -/
def away (x : R) : CommAlgCat k :=
  CommAlgCat.of k (Localization.Away x)

/-- Restriction to a principal open. -/
def toAway (x : R) : R ⟶ away R x :=
  CommAlgCat.ofHom (Algebra.algHom k R (Localization.Away x))

theorem principal_toAway (x : R) : IsPrincipal (toAway R x).op x := by
  change @IsLocalization.Away _ _ x (Localization.Away x) _
    (Algebra.algHom k R (Localization.Away x)).toRingHom.toAlgebra
  rw [show (Algebra.algHom k R (Localization.Away x)).toRingHom.toAlgebra =
    (inferInstance : Algebra R (Localization.Away x)) from ?_]
  · infer_instance
  ext a b
  exact (Algebra.smul_def a b).symm

variable {R} {S T : CommAlgCat.{0} k}
variable {f : R ⟶ S} {x : R}


theorem IsPrincipal.map_unit (h : IsPrincipal f.op x) : IsUnit (f x) := by
  let := f.hom.toRingHom.toAlgebra
  have : IsLocalization.Away x S := h
  exact IsLocalization.map_units S (⟨x, Submonoid.mem_powers _⟩ : Submonoid.powers x)

theorem IsPrincipal.epi (h : IsPrincipal f.op x) : Epi f where
  left_cancellation g g' he := by
    let := f.hom.toRingHom.toAlgebra
    have : IsLocalization.Away x S := h
    have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq'
      (RingHom.ext fun a => (f.hom.commutes a).symm)
    exact CommAlgCat.hom_ext (IsLocalization.algHom_ext (Submonoid.powers x)
      (congrArg CommAlgCat.Hom.hom he))

theorem IsPrincipal.exists_lift (h : IsPrincipal f.op x) (g : R ⟶ T) (hg : IsUnit (g x)) :
    ∃ l, f ≫ l = g := by
  let := f.hom.toRingHom.toAlgebra
  have : IsLocalization.Away x S := h
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun a => (f.hom.commutes a).symm)
  have hp (y : Submonoid.powers x) : IsUnit (g.hom y) := by
    obtain ⟨_, n, rfl⟩ := y
    change IsUnit (g.hom (x ^ n))
    rw [map_pow]
    exact hg.pow _
  exact ⟨CommAlgCat.ofHom (IsLocalization.liftAlgHom hp),
    CommAlgCat.hom_ext (AlgHom.ext fun a =>
      IsLocalization.lift_eq (S := S) (g := g.hom.toRingHom) hp a)⟩

/-- Lift to a principal open. -/
def IsPrincipal.lift (h : IsPrincipal f.op x) (g : R ⟶ T) (hg : IsUnit (g x)) : S ⟶ T :=
  (h.exists_lift g hg).choose

@[reassoc]
theorem IsPrincipal.comp_lift (h : IsPrincipal f.op x) (g : R ⟶ T) (hg : IsUnit (g x)) :
    f ≫ h.lift g hg = g := (h.exists_lift g hg).choose_spec

variable (R) in
theorem toAway_unit (x : R) : IsUnit (toAway R x x) := (principal_toAway R x).map_unit

instance : Epi (toAway R x) := (principal_toAway R x).epi

/-- Map to corresponding principal open. -/
def awayMap (f : R ⟶ S) (x : R) : away R x ⟶ away S (f x) :=
  (principal_toAway R x).lift (f ≫ toAway S (f x)) (toAway_unit S (f x))

@[reassoc]
theorem toAway_awayMap (f : R ⟶ S) (x : R) :
    toAway R x ≫ awayMap f x = f ≫ toAway S (f x) :=
  (principal_toAway R x).comp_lift _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
