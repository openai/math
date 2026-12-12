module

public import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
public import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
public import OAI.NumberTheory.Transcendence.Geo.Log.Pole
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC

/-! # Pole criterion for rational sections of line bundles -/

public section

open AlgebraicGeometry CategoryTheory

variable {X : Scheme.{0}} [IsIntegral X] {L : X.Line} {x : X} {f : X.Fn}

namespace OAI.NumberTheory.Transcendence.LineBundle

private lemma regular_iff_range_genericGen :
    L.Regular x f ↔ f ∈ Set.range ((genericGen x).actMod L.toMod) := by
  rw [regular_iff]
  constructor
  · rintro ⟨s, h, rfl⟩
    exact ⟨s x, (genericGen x).actMod_regAt (M := L.toMod) h⟩
  · rintro ⟨a, ha⟩
    obtain ⟨s, h, rfl⟩ := L.toMod.exists_regAt a
    exact ⟨s, h, ((genericGen x).actMod_regAt h).symm.trans ha⟩

lemma Regular.of_dvr [IsNoetherianRing (X.Os x)] [IsIntegrallyClosed (X.Os x)]
    (h : ∀ y, y ⤳ x → IsDiscreteValuationRing (X.Os y) → L.Regular y f) :
    L.Regular x f := by
  obtain ⟨ι, -, hv⟩ := L.vb x
  exact regular_iff_range_genericGen.mpr (hv.generic_of_dvr f fun y hy hd ↦
    regular_iff_range_genericGen.mp (h y hy hd))

end OAI.NumberTheory.Transcendence.LineBundle

namespace OAI.NumberTheory.Vojta.Geometry

lemma eff_iff_dvr {k : Type} [Field k] (π : X ⟶ Sp k) [Smooth π] :
    Eff L ↔ ∃ f : X.Fn, f ≠ 0 ∧ ∀ x, IsDiscreteValuationRing (X.Os x) → L.Regular x f := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  rw [eff_iff_regular]
  refine exists_congr fun f ↦ and_congr_right' ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  have : IsNoetherianRing (X.Os x) := (inferInstance : IsNoetherianRing (X.presheaf.stalk x))
  have := normal_of_smooth π x
  exact .of_dvr fun y _ ↦ h y

end OAI.NumberTheory.Vojta.Geometry
