module

public import OAI.NumberTheory.Langlands.AutCore
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.SatakeDefs
import OAI.NumberTheory.Langlands.PlacesBasic
import OAI.NumberTheory.Langlands.AutCentral
import OAI.NumberTheory.Langlands.FlathBasic

/-! Local component compatibilities on unitary cuspidals. -/

public section

open Filter

namespace OAI.NumberTheory.Langlands.UCusp

open Langlands

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (π : UCusp F n)

variable [HasFlath]

lemma eventually_spherical :
    ∀ᶠ v : FinPlace F in cofinite, (π.loc v).Spherical :=
  Place.eventually_iff_finite.mp π.base.eventually_loc_spherical

lemma loc_dual (v : Place F) : π.dual.loc v = (π.loc v).dual :=
  π.base.loc_dual v

lemma loc_twist (χ : HeckeChar F) (hχ : χ.IsUnitary) (v : Place F) :
    (π.twist χ hχ).loc v =
      (π.loc v).detTwist (χ.localComponent v) (hχ.localComponent v) :=
  π.base.loc_detTwist v χ.onIdele (fun _ ↦ hχ _)

lemma central_loc (v : Place F) :
    (π.loc v).central = π.central.localComponent v := by
  change (π.base.loc v).central = π.central.onIdele.comp (Idele.single v)
  rw [π.base.central_loc, central_onIdele]

lemma inj_of_loc (σ : UCusp F n) (h : ∀ v, π.loc v = σ.loc v) : π = σ :=
  UCusp.ext (HilbDual.eq_of_loc h)

end OAI.NumberTheory.Langlands.UCusp
