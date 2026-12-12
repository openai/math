module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Kuga
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-!
# Geometry and operations on the Kuga–Sato variety

Smoothness, dimension, quasi-projectivity, multiplication and diamonds.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open UpperHalfPlane MatrixGroups CongruenceSubgroup
open OAI.NumberTheory.Transcendence.Analytic

/-! ## Fiber powers -/

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} (A : SFT S) (n : ℕ)

instance [IsProjective A.π] : IsProjective (A.power n).π :=
  power_property (@IsProjective) inferInstance n

instance [Smooth A.π] : Smooth (A.power n).π :=
  have : MorphismProperty.IsMultiplicative @Smooth.{0} := { id_mem := fun _ => inferInstance }
  power_property (@Smooth) inferInstance n


lemma power_rdim [Smooth A.π] {d : ℕ} (h : ∀ x, A.π.rdim x = d)
    (x : (A.power n).X) : (A.power n).π.rdim x = n * d := by
  induction n with
  | zero =>
    rw [zero_mul]
    exact Scheme.Hom.rdim_of_etale (𝟙 S) x
  | succ n ih =>
    have hs : Smooth (fst A (A.power n)).hom :=
      MorphismProperty.of_isPullback (P := @Smooth) (prod_pb A (A.power n)).flip inferInstance
    change ((fst A (A.power n)).hom ≫ A.π).rdim x = _
    erw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_baseChange (prod_pb A (A.power n)).flip,
      ih, h, Nat.succ_mul]

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {M n : ℕ}

namespace CurveModel

variable (C : CurveModel M)

instance smooth_Y : Smooth C.Y.π := by
  rw [← C.inc.over]; infer_instance

instance quasiprojective_Y : IsQuasiProjective C.Y.π := .of_affine _

lemma dim_Y (x) : C.Y.π.rdim x = 1 := by
  rw [← C.inc.over, Scheme.Hom.rdim_comp, C.inc.hom.rdim_of_etale, C.dim_X, zero_add]

end CurveModel


namespace Model

variable (S : Model M)

instance smooth_kBase (n : ℕ) : Smooth (S.kBase n).hom :=
  inferInstanceAs (Smooth (S.E.alg.power n).π)

instance projective_kBase (n : ℕ) : IsProjective (S.kBase n).hom :=
  inferInstanceAs (IsProjective (S.E.alg.power n).π)

instance smooth_kuga (n : ℕ) : Smooth (S.kuga n).π := by
  rw [← (S.kBase n).over]; infer_instance

instance quasiprojective_kuga (n : ℕ) : IsQuasiProjective (S.kuga n).π := by
  have := IsProjective.isQuasiProjective (S.kBase n).hom
  rw [← (S.kBase n).over]; infer_instance

lemma dim_kBase (x) : (S.kBase n).hom.rdim x = n :=
  (S.E.alg.power_rdim n S.dim_E x).trans (mul_one n)

lemma dim_kuga (x) : (S.kuga n).π.rdim x = n+1 := by
  rw [← (S.kBase n).over, Scheme.Hom.rdim_comp, S.dim_kBase, S.dim_Y]


/-! ## Coordinatewise scaling -/

/-- Multiplication on the family. -/
def familyScale (a : ℤ) : S.family ⟶ S.family :=
  (a : S.E.End).alg.post S.Y.π

/-- Independent multiplication on each factor. -/
def kScale (a : Fin n → ℤ) : S.kuga n ⟶ S.kuga n :=
  (SFT.powerMap (fun i => (a i : S.E.End).alg)).post S.Y.π

@[reassoc (attr := simp)]
lemma familyScale_base (a : ℤ) : S.familyScale a ≫ S.familyBase = S.familyBase :=
  SFT.Hom.ext (a : S.E.End).alg.over

@[reassoc (attr := simp)]
lemma kScale_base (a : Fin n → ℤ) : S.kScale a ≫ S.kBase n = S.kBase n :=
  SFT.Hom.ext (SFT.powerMap _).over

@[reassoc (attr := simp)]
lemma kScale_proj (a : Fin n → ℤ) (i : Fin n) :
    S.kScale a ≫ S.kProj i = S.kProj i ≫ S.familyScale (a i) :=
  SFT.Hom.ext (SFT.powerMap_hom_proj ..)

variable {R : Type} [CommRing R]

lemma familyScale_pt_val (a : ℤ) {y : S.Y.X.pt R} (e : S.E.pt y) :
    (S.familyScale a).hom.pt e.val = (a • e).val := by
  have h := AGp.alg_pt (a : S.E.End) (S.E.rawEquiv y e)
  rw [Equiv.symm_apply_apply, AGp.intCast_pt] at h
  exact congrArg Subtype.val h


lemma kScale_kAbs (a : Fin n → ℤ) (y : S.Y.X.pt R) (e : Fin n → S.E.pt y) :
    (S.kScale a).hom.pt (S.kAbs y e) = S.kAbs y (fun i => a i • e i) := by
  apply S.kuga_hom_pt_ext
  · rw [← Scheme.pt.pt_comp, ← SFT.comp_hom, kScale_base, kAbs_base, kAbs_base]
  · intro i
    rw [← Scheme.pt.pt_comp, ← SFT.comp_hom, kScale_proj, SFT.comp_hom, Scheme.pt.pt_comp,
      kAbs_proj, familyScale_pt_val, kAbs_proj]

@[simp] lemma familyScale_expTotal (a : ℤ) (p : ℍ × ℂ) :
    (S.familyScale a).pt (S.expTotal p) = S.expTotal (p.1, a * p.2) := by
  apply Subtype.ext
  rw [SFT.pt_val, expTotal_val, expTotal_val, familyScale_pt_val, ← map_zsmul, zsmul_eq_mul]

@[simp] lemma kScale_unif (a : Fin n → ℤ) (w : KCover n) :
    (S.kScale a).pt (S.unif w) = S.unif (w.1, fun i => a i * w.2 i) := by
  apply S.kuga_pt_ext
  · rw [← SFT.pt_comp, kScale_base, unif_base, unif_base]
  · intro i
    rw [← SFT.pt_comp, kScale_proj, SFT.pt_comp, unif_proj, familyScale_expTotal, unif_proj]


/-! ## Diamond operators -/

variable (γ : Gamma0 M)

def familyDiamond : S.family ⟶ S.family :=
  ⟨S.diamondE γ, by
    change S.diamondE γ ≫ S.E.alg.π ≫ S.Y.π = S.E.alg.π ≫ S.Y.π
    rw [← Category.assoc, S.diamond_π, Category.assoc, SFT.Hom.over]⟩

@[reassoc (attr := simp)] lemma familyDiamond_base :
    S.familyDiamond γ ≫ S.familyBase = S.familyBase ≫ S.diamondY γ :=
  SFT.Hom.ext (S.diamond_π γ)

@[simp] lemma familyDiamond_expTotal (p : ℍ × ℂ) :
    (S.familyDiamond γ).pt (S.expTotal p) =
      S.expTotal (γ.val • p.1, p.2 / denom γ.val p.1) :=
  Subtype.ext (S.diamond_exp ..)

/-- Diamond operator on the open Kuga–Sato variety. -/
def kDiamond (n : ℕ) : S.kuga n ⟶ S.kuga n :=
  S.kLift (S.kBase n ≫ S.diamondY γ)
    (fun i => (S.kProj i).hom ≫ S.diamondE γ) (by
      intro i
      rw [Category.assoc, S.diamond_π, S.kProj_over_assoc, SFT.comp_hom])

@[reassoc (attr := simp)] lemma kDiamond_base :
    S.kDiamond γ n ≫ S.kBase n = S.kBase n ≫ S.diamondY γ := by
  simp [kDiamond]

@[reassoc (attr := simp)] lemma kDiamond_proj (i : Fin n) :
    S.kDiamond γ n ≫ S.kProj i = S.kProj i ≫ S.familyDiamond γ := by
  apply SFT.Hom.ext
  rw [kDiamond, SFT.comp_hom, kLift_proj]
  rfl


@[simp] lemma kDiamond_unif (w : KCover n) :
    (S.kDiamond γ n).pt (S.unif w) =
      S.unif (γ.val • w.1, fun i => w.2 i / denom γ.val w.1) := by
  apply S.kuga_pt_ext
  · rw [← SFT.pt_comp, kDiamond_base, SFT.pt_comp, unif_base, unif_base, S.diamond_u]
  · intro i
    rw [← SFT.pt_comp, kDiamond_proj, SFT.pt_comp, unif_proj, familyDiamond_expTotal, unif_proj]

end Model

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
