module

public import OAI.NumberTheory.Langlands.WD.MapBasic
public import OAI.NumberTheory.Langlands.WDOps
import OAI.NumberTheory.Langlands.WD.Morphism
import OAI.NumberTheory.Langlands.FRep.ScalarExact

/-!
# Scalar extension compatibility with twists

These compatibilities can be expressed by strict equalities (identity
on underlying spaces). Also compatibility with `ofZero` and scaling.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open WeilDegree
open scoped TensorProduct

variable {k l W : Type} {G : Type*} [Field k] [Field l] [Group G]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (σ : k →+* l)

private theorem ρ_map_twist (X : FRep k G) (χ : G →* k) (g : G) :
    ((X.twist χ).map σ).ρ g = ((X.map σ).twist (σ.toMonoidHom.comp χ)).ρ g := by
  let := σ.toAlgebra
  change (χ g • X.ρ g).baseChange l = algebraMap k l (χ g) • (X.ρ g).baseChange l
  rw [LinearMap.baseChange_smul, algebraMap_smul]

theorem WeilDegree.comp_unramChar (a : kˣ) :
    σ.toMonoidHom.comp (unramChar W a) = unramChar W (Units.map σ.toMonoidHom a) :=
  MonoidHom.ext fun _ => map_zpow₀ σ _ _

theorem WeilDegree.units_map_qUnit [CharZero k] [CharZero l] :
    Units.map σ.toMonoidHom (qUnit W k) = qUnit W l :=
  Units.ext (map_natCast σ _)

namespace FRep

theorem map_twist_eq (X : FRep k G) (χ : G →* k) :
    (X.twist χ).map σ = (X.map σ).twist (σ.toMonoidHom.comp χ) :=
  congrArg of (MonoidHom.ext (ρ_map_twist σ X χ))

variable [TopologicalSpace G] (X : FRep k W)

theorem openKer_map_iff {Y : FRep k G} : (Y.map σ).OpenKer ↔ Y.OpenKer := by
  rw [OpenKer, ker_map]
  rfl

variable (l) in
theorem OpenKer.baseChange [Algebra k l] {Y : FRep k G} (h : Y.OpenKer) :
    (Y.baseChange l).OpenKer := by
  rw [← map_algebraMap, openKer_map_iff]
  exact h

theorem map_unram (a : kˣ) :
    (X.unram a).map σ = (X.map σ).unram (Units.map σ.toMonoidHom a) := by
  rw [unram, unram, map_twist_eq, comp_unramChar]

theorem map_tateWeil [CharZero k] [CharZero l] (b : ℤ) :
    (X.tateWeil b).map σ = (X.map σ).tateWeil b := by
  rw [tateWeil, tateWeil, map_unram, map_zpow, units_map_qUnit]

end FRep

namespace WD

omit [WeilDegree W] in
theorem isOpen_ker_map (χ : W →* k) (h : IsOpen (χ.ker : Set W)) :
    IsOpen ((σ.toMonoidHom.comp χ).ker : Set W) := by
  have : (σ.toMonoidHom.comp χ).ker = χ.ker :=
    SetLike.ext fun g => show σ (χ g) = 1 ↔ χ g = 1 from
      (map_eq_one_iff σ σ.injective)
  rwa [this]

variable [CharZero k] [CharZero l] (D : WD k W)

theorem map_twistChar (χ : W →* k) (h : IsOpen (χ.ker : Set W)) :
    (D.twistChar χ h).map σ = (D.map σ).twistChar _ (isOpen_ker_map σ χ h) :=
  ext (D.map σ) (fun g => DFunLike.congr_fun (ρ_map_twist σ D.r χ g)) (fun _ => rfl)

theorem map_unram (a : kˣ) :
    (D.unram a).map σ = (D.map σ).unram (Units.map σ.toMonoidHom a) := by
  unfold unram
  simp only [map_twistChar, comp_unramChar]

theorem map_tate (b : ℤ) :
    (D.tate b).map σ = (D.map σ).tate b := by
  rw [tate, tate, map_unram, map_zpow, units_map_qUnit]

theorem map_scale (a : k) :
    (D.scale a).map σ = (D.map σ).scale (σ a) := by
  let := σ.toAlgebra
  apply ext (D.map σ) (fun _ _ => rfl)
  intro x
  change (a • D.N).baseChange l x = (algebraMap k l a • D.N.baseChange l) x
  rw [LinearMap.baseChange_smul, algebraMap_smul]

theorem map_ofZero (X : FRep k W) (h : X.OpenKer) :
    (ofZero X h).map σ = ofZero (X.map σ) (h.map σ) := by
  let := σ.toAlgebra
  apply ext (X.map σ) (fun _ _ => rfl)
  intro x
  change (0 : Module.End k X).baseChange l x = 0
  rw [LinearMap.baseChange_zero, LinearMap.zero_apply]

end WD
end OAI.NumberTheory.Langlands
