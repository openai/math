module

public import OAI.NumberTheory.ShaAV.AV.Poly
public import OAI.NumberTheory.ShaAV.PV.Forms
import OAI.NumberTheory.ShaAV.AV.Pivot

/-!
# Equivariant bases on spaces of forms
-/

@[expose] public section
noncomputable section

namespace SAV.PV

open MvPolynomial hiding X
open Module OAI.NumberTheory.ShaFiniteness

theorem exists_stable_basis {X : PV} {d : ℕ} {V : Submodule ℂ (X → ℂ)}
    (hv : V ≤ X.forms d) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ g, X.Stable g →
      (∀ f ∈ V, X.gal g f ∈ V) → ∀ i x, (b i).val (X.act g x) = g ((b i).val x) := by
  have : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hv
  let p := (X.polyLinear d).comp (Submodule.inclusion hv)
  have ep (v : V) : X.ev (p v) = v.val := ev_poly (hv v.prop)
  have hsep (v : V) (h : ∀ m, (p v).coeff m = 0) : v = 0 := by
    have : p v = 0 := MvPolynomial.ext _ _ fun i => (h i)
    exact Subtype.ext (by rw [← ep, this, map_zero]; rfl)
  obtain ⟨b,hb⟩ := exists_fixed_basis (fun m => (lcoeff ℂ m).comp p) hsep
  refine ⟨b, fun g hg hgv i => hg.gal_eq_iff.mp ?_⟩
  have lift (v : V) : ∃ w, ∀ m, (p w).coeff m = g ((p v).coeff m) := by
    refine ⟨⟨_, hgv _ v.prop⟩, fun m => ?_⟩
    exact (congrArg (fun p => AddMonoidAlgebra.coeff p m) (hg.poly_gal (hv v.prop))).trans (coeff_map ..)
  rw [← ep, hg.gal_ev]
  exact congrArg X.ev (MvPolynomial.ext _ _ fun m => (coeff_map ..).trans (hb g lift i m))

theorem exists_forms_basis (X : PV) (d : ℕ) :
    ∃ b : Basis (Fin (finrank ℂ (X.forms d))) ℂ (X.forms d),
      ∀ i g, X.Stable g → ∀ x, (b i).val (X.act g x) = g ((b i).val x) := by
  obtain ⟨b,hb⟩ := exists_stable_basis (le_refl (X.forms d))
  exact ⟨b, fun i g hg => hb g hg (fun _ => hg.gal_mem) i⟩

end SAV.PV
