module

public import OAI.NumberTheory.ShaAV.Line.Basic
public import OAI.NumberTheory.ShaAV.PV.Basepoint

/-!
# High sections of the hyperplane bundle
-/

public section
set_option autoImplicit false

namespace SAV.PV

open Filter

theorem Saturated.Γ_eq {X : PV} {d : ℕ} (h : X.Saturated d) :
    (X.hyper ^ d).Γ = X.forms d := by
  refine le_antisymm ?_ (X.forms_le_Γ d)
  intro f hf
  exact h f fun x ↦ (hf x).exists_mul_form

theorem eventually_Γ_eq (X : PV) :
    ∀ᶠ d : ℕ in atTop, (X.hyper ^ d).Γ = X.forms d :=
  X.eventually_saturated.mono fun _ h ↦ h.Γ_eq

theorem full_of_saturated {X : PV} (h : ∀ d : ℕ, X.Saturated d) : X.Full :=
  full_of_Γ_le fun d ↦ (h d).Γ_eq.le

end SAV.PV
