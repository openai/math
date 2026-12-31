module

public import OAI.NumberTheory.Langlands.UCusp.Satake
public import OAI.NumberTheory.Langlands.UCusp.GlobalLoc
public import OAI.NumberTheory.Langlands.SatakeLaw
import OAI.NumberTheory.Langlands.HeckeCharacterProduct

/-! Satake law wrappers at spherical places. -/

public section

open Filter

namespace OAI.NumberTheory.Langlands.UCusp

open Langlands

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (π : UCusp F n)

variable [Satake.Law]

lemma satake_card {v : FinPlace F} (h : (π.loc v).Spherical) :
    (π.satake v).card = n := h.laws.card

lemma satake_nonzero {v : FinPlace F} (h : (π.loc v).Spherical) :
    0 ∉ π.satake v := h.laws.zero_notMem

variable [HasFlath]

lemma satake_prod {v : FinPlace F} (h : (π.loc v).Spherical) :
    (π.satake v).prod = π.central.localComponent v (uniformizer _) := by
  rw [← central_loc]
  exact h.laws.prod_eq

lemma satake_dual {v : FinPlace F} (h : (π.loc v).Spherical) :
    π.dual.satake v = (π.satake v).map (·⁻¹) := by
  rw [satake, loc_dual]
  exact h.laws.dual_satake

lemma satake_twist (χ : HeckeChar F) (hχ : χ.IsUnitary)
    {v : FinPlace F} (h : (π.loc v).Spherical) (hv : (χ.localComponent v).Unramified) :
    (π.twist χ hχ).satake v =
      (π.satake v).map ((χ.localComponent v (uniformizer _) : ℂ) * ·) := by
  rw [satake, loc_twist]
  exact h.laws.twist_satake hv _

lemma eventually_satake_prod :
    ∀ᶠ v in cofinite, (π.satake v).prod = π.central.localComponent v (uniformizer _) :=
  π.eventually_spherical.mono fun _ h ↦ π.satake_prod h

lemma eventually_satake_dual :
    ∀ᶠ v in cofinite, π.dual.satake v = (π.satake v).map (·⁻¹) :=
  π.eventually_spherical.mono fun _ h ↦ π.satake_dual h

lemma eventually_satake_twist (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    ∀ᶠ v in cofinite, (π.twist χ hχ).satake v =
      (π.satake v).map ((χ.localComponent v (uniformizer _) : ℂ) * ·) := by
  filter_upwards [π.eventually_spherical, χ.eventually_unramified_finite] with v h hv
  exact π.satake_twist χ hχ h hv

end OAI.NumberTheory.Langlands.UCusp
