module

public import OAI.NumberTheory.Langlands.GlobalDefs
public import OAI.NumberTheory.Langlands.LocalChar.Unramified
import OAI.NumberTheory.Langlands.ContinuousMonoidHom.Small
import OAI.NumberTheory.Langlands.AdeleModulus

/-!
# Product over places for Hecke characters
-/

public section
noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F]

namespace Idele

theorem hasProd_single (x : Idele F) :
    HasProd (fun v ↦ single v (x v)) x := by
  classical
  have h := RestrictedProduct.tendsto_mulCut (equiv F x)
  have h' := ((map_continuous (equiv F).symm).tendsto _).comp h
  rw [(equiv F).symm_apply_apply] at h'
  refine h'.congr fun s ↦ ?_
  simp only [Function.comp_apply]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [Finset.coe_insert, RestrictedProduct.mulCut_insert hv, map_mul, ih, Finset.prod_insert hv]
    rfl

theorem eventually_single_mem {U : Set (Idele F)} (hU : U ∈ 𝓝 (1 : Idele F)) :
    ∀ᶠ v in cofinite, ∀ x ∈ v.ringUnits, single v x ∈ U := by
  have h := (map_continuous (equiv F).symm).tendsto 1
  rw [map_one] at h
  obtain ⟨V, -, h1, hV, hsub⟩ := RestrictedProduct.exists_box Place.isOpen_ringUnits (h hU)
  filter_upwards [hV] with v hv x hx
  rw [← (equiv F).symm_apply_apply (single v x)]
  apply hsub
  intro w
  rw [equiv_apply]
  rcases eq_or_ne w v with rfl|ne
  · rw [single_same, hv]; exact hx
  · rw [single_of_ne ne]; exact h1 w

end Idele

namespace HeckeChar

open Langlands

variable (χ : HeckeChar F)

theorem hasProd_localComponent (x : Idele F) :
    HasProd (fun v ↦ χ.localComponent v (x v)) (χ.onIdele x) :=
  (Idele.hasProd_single x).map _ (map_continuous χ.onIdele)

theorem onIdele_eq (x : Idele F) : χ.onIdele x = ∏' v, χ.localComponent v (x v) :=
  (χ.hasProd_localComponent x).tprod_eq.symm

theorem ext_local {χ η : HeckeChar F} (h : ∀ v, χ.localComponent v = η.localComponent v) :
    χ = η :=
  onIdele_injective (ContinuousMonoidHom.ext fun x ↦ by simp only [onIdele_eq, h])

theorem eventually_ringUnits_le_ker :
    ∀ᶠ v in cofinite, v.ringUnits ≤ (χ.localComponent v).ker := by
  obtain ⟨U, hU, h⟩ := χ.onIdele.exists_small
  filter_upwards [Idele.eventually_single_mem hU] with v hv
  have hh := h (v.ringUnits.map (Idele.single v).toMonoidHom)
    (by rintro _ ⟨x, hx, rfl⟩; exact hv x hx)
  intro x hx
  exact hh (show Idele.single v x ∈ _ from ⟨x, hx, rfl⟩)

theorem eventually_unramified_finite :
    ∀ᶠ v : FinPlace F in cofinite, (χ.localComponent v.toPlace).Unramified := by
  filter_upwards [Place.eventually_iff_finite.mp χ.eventually_ringUnits_le_ker] with v hv
  exact fun x hx ↦ hv ((v.mem_ringUnits x).mpr hx)

theorem eventually_unramified :
    ∀ᶠ v in cofinite, (χ.localComponent v).Unramified :=
  Place.eventually_iff_finite.mpr χ.eventually_unramified_finite

theorem eventually_localComponent_eq_one (x : Idele F) :
    ∀ᶠ v in cofinite, χ.localComponent v (x v) = 1 := by
  filter_upwards [χ.eventually_ringUnits_le_ker, x.eventually] with v hv hx using hv hx

end HeckeChar

end OAI.NumberTheory.Langlands
