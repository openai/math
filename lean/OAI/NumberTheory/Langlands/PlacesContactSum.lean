module

public import OAI.NumberTheory.Langlands.FinPlace.ContactTame
public import OAI.NumberTheory.Langlands.Place.DecompEquiv
public import OAI.NumberTheory.Langlands.AbsoluteIndices
public import OAI.NumberTheory.Langlands.Ram.Contact

import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.DiffBound

/-!
# Inertia numbers and the different

Local/global normalization of contacts. Contact sum formula from
the local formula, with relative version.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Local field contact sum formula (interface). -/
class LocalContactSum : Prop where
  eq (F K : Type) [NontriviallyNormedField F] [LocalFld F] [IsUltrametricDist F]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [Algebra F K] [NormSMulClass F K] [FiniteDimensional F K] [IsGalois F K] :
    ∑ g : Gal(K/F), Ram.contactR g = (diffExp F K : ℝ) / ramIndex F K

namespace FinPlace

open scoped Place.CompAlgebra

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

theorem inertiaNum_eq_zero (w : FinPlace K) {g} (hg : g ∉ w.inertia ℚ) :
    w.inertiaNum g = 0 := by
  change w.contact g / _ = _
  rw [w.contact_eq_zero hg, zero_div]

section Relative

variable [Algebra F K] (w : FinPlace K) (v : FinPlace F)

theorem inertiaNum_decompLift [hv : Fact (w.restrict (algebraMap F K) = v)] (g : w.decomp F) :
    w.inertiaNum (g.val.restrictScalars ℚ) =
      Ram.contactR (Place.decompLift v.toPlace w.toPlace g) / v.absRamIdx := by
  let G := g.val.restrictScalars ℚ
  let σ : Gal(w.Comp/v.Comp) := Place.decompLift v.toPlace w.toPlace g
  change -Real.log (w.displacement G) / logPrime w.p = Ram.contactR σ / _
  obtain ⟨⟨x, hx⟩, hm⟩ := w.displacement_max G (Ram.isometry σ).continuous
    (Place.decompLift_algebraMap v.toPlace w.toPlace g)
  change ‖σ x - x‖ = _ at hx
  have he : Ram.contact σ = Ram.depth v.Comp (σ x - x) := by
    refine le_antisymm (Ram.contact_le_depth σ x)
      (Ram.le_contact_iff.mpr (fun y => ?_))
    rw [Ram.depth_le_depth, hx]
    exact hm ⟨y, rfl⟩
  rw [Ram.contactR, he]
  by_cases h : σ x - x = 0
  · simp [← hx, h]
  rw [Ram.depth_of_ne_zero _ h, hx, log_norm_uniformizer]
  change _ = (Real.log (w.displacement G) / -(logPrime v.p / v.absRamIdx)) / v.absRamIdx
  have hp : v.p = w.p := by rw [← hv.out, p_restrict]
  have hv0 : (v.absRamIdx : ℝ) ≠ 0 := by exact_mod_cast v.absRamIdx_pos.ne'
  rw [hp]
  field_simp

private theorem transport {A B : Type} [Fintype A] [Fintype B]
    (S : Set A) (e : S ≃ B) (f : A → ℝ) (g : B → ℝ)
    (hf : ∀ a, a ∉ S → f a = 0) (he : ∀ a : S, f a.val = g (e a)) :
    ∑ a, f a = ∑ b, g b := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ S) f,
    Finset.sum_eq_zero (f := fun a : {a // a ∉ S} => f a.val), add_zero]
  · exact Fintype.sum_equiv e _ _ he
  · exact fun a _ => hf a.val a.prop

theorem restrictScalars_mem_decomp (g : Gal(K/F)) :
    g.restrictScalars ℚ ∈ w.decomp ℚ ↔ g ∈ w.decomp F := by
  rw [w.toPlace.mem_decomp_iff (g.restrictScalars ℚ), w.toPlace.mem_decomp_iff g]
  rfl

variable [LocalContactSum] [IsGalois F K]

theorem sum_inertiaNum_relative (hv : w.restrict (algebraMap F K) = v) :
    ∑ g : Gal(K/F), w.inertiaNum (g.restrictScalars ℚ) =
      (diffExp v.Comp w.Comp : ℝ) / w.absRamIdx := by
  have := Fact.mk hv
  have := LocalFld.finiteDimensional v.Comp w.Comp
  let e : w.decomp F ≃* Gal(w.Comp/v.Comp) :=
    Place.decompEquiv v.toPlace w.toPlace
  refine (transport (A := Gal(K/F)) (w.decomp F) e.toEquiv (fun g => w.inertiaNum (g.restrictScalars ℚ))
    (fun σ => Ram.contactR σ / v.absRamIdx)
    (fun g hg => w.inertiaNum_eq_zero (g := g.restrictScalars ℚ) fun h => hg
      ((w.restrictScalars_mem_decomp g).mp (w.inertia_le_decomp ℚ h)))
    (fun g => ?_)).trans ?_
  · change _ = Ram.contactR (Place.decompEquiv v.toPlace w.toPlace g) / _
    rw [Place.decompEquiv_apply]
    exact w.inertiaNum_decompLift v g
  · rw [← Finset.sum_div, LocalContactSum.eq, ramIndex_comp hv, ← absRamIdx_mul hv,
      Nat.cast_mul, div_mul_eq_div_div_swap]

theorem sum_inertiaNum_sub (hv : w.restrict (algebraMap F K) = v) :
    ∑ g : Gal(K/F), w.inertiaNum (g.restrictScalars ℚ) =
      (absDiffExp w.Comp : ℝ) / w.absRamIdx - (absDiffExp v.Comp : ℝ) / v.absRamIdx := by
  have := Fact.mk hv
  rw [w.sum_inertiaNum_relative v hv, absDiffExp_tower v.Comp w.Comp,
    ramIndex_comp hv, ← absRamIdx_mul hv]
  push_cast
  have hv0 : (v.absRamIdx : ℝ) ≠ 0 := by exact_mod_cast v.absRamIdx_pos.ne'
  have hw0 : (w.ramIdx F : ℝ) ≠ 0 := by exact_mod_cast (w.ramIdx_pos F).ne'
  field_simp
  ring

end Relative

variable [LocalContactSum] [IsGalois ℚ K] (w : FinPlace K)

theorem sum_inertiaNum :
    ∑ g, w.inertiaNum g = (absDiffExp w.Comp : ℝ) / w.absRamIdx := by
  have h := w.sum_inertiaNum_sub (w.restrict (algebraMap ℚ K)) rfl
  rw [absDiffExp_rat_null, Nat.cast_zero, zero_div, sub_zero] at h
  exact h

theorem sum_inertiaNum_le :
    ∑ g, w.inertiaNum g ≤ 1 + ((Module.finrank ℚ K).factorization w.p.val : ℝ) := by
  rw [sum_inertiaNum, div_le_iff₀ (by exact_mod_cast w.absRamIdx_pos), mul_comm]
  exact_mod_cast w.absDiffExp_le

theorem sum_contact_le :
    ∑ g, w.contact g ≤ logPrime w.p + Real.log (Module.finrank ℚ K) := by
  let d := Module.finrank ℚ K
  have hp : 1 < (w.p.val : ℝ) := by exact_mod_cast w.p.prop.one_lt
  simp_rw [contact_eq, ← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left w.sum_inertiaNum_le
    (show 0 ≤ logPrime w.p from (Real.log_pos hp).le)).trans
  rw [mul_add, mul_one, add_le_add_iff_left, mul_comm, logPrime, ← Real.log_pow]
  apply Real.log_le_log (pow_pos (zero_lt_one.trans hp) _)
  exact_mod_cast Nat.le_of_dvd (show 0 < d from Module.finrank_pos) (Nat.ordProj_dvd d w.p.val)

end FinPlace
end OAI.NumberTheory.Langlands
