module

public import OAI.NumberTheory.Langlands.LocalChar.LocalL
public import OAI.NumberTheory.Langlands.LocalChar.Conductor
public import OAI.NumberTheory.Langlands.RingEquiv.Iso

/-!
# Transport along local field isomorphisms
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable {K' : Type} [NontriviallyNormedField K'] [LocalFld K']

local notation "U(" e ")" => Units.mapEquiv (RingEquiv.toMulEquiv e)

/-- Local characters corresponding under a field isomorphism. -/
structure Iso (e : K ≃+* K') (χ : LocalChar K) (χ' : LocalChar K') : Prop where
  cont : Continuous e
  apply (x : Kˣ) : χ x = χ' (U(e) x)

variable {e : K ≃+* K'} {χ : LocalChar K} {χ' : LocalChar K'}

omit [LocalFld K] [LocalFld K'] in
private theorem coe_map (x : Kˣ) : (U(e) x : K') = e x := rfl

theorem iso_normPow (he : Continuous e) (s : ℂ) : Iso e (normPow K s) (normPow K' s) :=
  ⟨he, fun x ↦ Units.ext (by
    rw [coe_normPow, coe_normPow, coe_map, e.modulus_eq_of_continuous_local he])⟩

namespace Iso

variable (h : Iso e χ χ')
include h

theorem symm : Iso e.symm χ' χ :=
  ⟨e.continuous_symm_of_continuous_local h.cont, fun x ↦ by
    rw [h.apply, show U(e.symm) x = (U(e)).symm x from rfl, MulEquiv.apply_symm_apply]⟩

omit [LocalFld K] [LocalFld K'] in
theorem inv : Iso e χ⁻¹ χ'⁻¹ :=
  ⟨h.cont, fun x ↦ congrArg Inv.inv (h.apply x)⟩

theorem exponent : χ.exponent = χ'.exponent :=
  exponent_eq fun x ↦ by
    rw [h.apply, χ'.norm_apply, coe_map, e.modulus_eq_of_continuous_local h.cont]

theorem unramified : χ.Unramified ↔ χ'.Unramified := by
  unfold Unramified
  rw [(U(e)).surjective.forall]
  simp only [h.apply, coe_map, e.norm_eq_of_continuous_local h.cont]

section Finite

variable [IsUltrametricDist K] [IsUltrametricDist K']

theorem conductor : χ.conductor = χ'.conductor := by
  apply eq_of_forall_ge_iff
  intro n
  rw [conductor_le, conductor_le]
  change (∀ x ∈ unitFiltration K n, χ x = 1) ↔ ∀ x ∈ unitFiltration K' n, χ' x = 1
  rw [(U(e)).surjective.forall]
  simp only [mem_unitFiltration, h.apply, coe_map, e.norm_eq_of_continuous_local h.cont,
    show ∀ x, e x - 1 = e (x - 1) from fun _ ↦ by simp,
    e.ord_eq_of_continuous_local h.cont]

theorem uniformizer_eq (hu : χ.Unramified) :
    χ (uniformizer K) = χ' (uniformizer K') := by
  rw [h.apply]
  apply (h.unramified.mp hu).apply_eq_of_isUnif
  rw [coe_map, e.isUnif_iff_of_continuous_local h.cont]
  exact isUnif_uniformizer K

theorem roots : χ.roots = χ'.roots := by
  by_cases hu : χ.Unramified
  · rw [hu.roots_eq, (h.unramified.mp hu).roots_eq, h.uniformizer_eq hu]
  · rw [roots_eq_zero hu, roots_eq_zero (h.unramified.not.mp hu)]

end Finite

section Arch

variable [IsArch K] [IsArch K']

theorem eq_arch_of_pos (he : ∀ x, archEmb K' (e x) = archEmb K x) :
    χ = arch K χ'.weight χ'.param := by
  ext x
  rw [h.apply, coe_arch]
  conv_lhs => rw [← χ'.arch_weight_param, coe_arch]
  rw [coe_map, he, e.norm_eq_of_continuous_local h.cont, e.modulus_eq_of_continuous_local h.cont]

open scoped ComplexConjugate

theorem eq_arch_of_neg (he : ∀ x, archEmb K' (e x) = conj (archEmb K x)) :
    χ = arch K (-χ'.weight) χ'.param := by
  ext x
  rw [h.apply, coe_arch]
  conv_lhs => rw [← χ'.arch_weight_param, coe_arch]
  have hx : ‖archEmb K x / (‖(x : K)‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_archEmb, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr x.ne_zero)]
  rw [coe_map, he, e.norm_eq_of_continuous_local h.cont, e.modulus_eq_of_continuous_local h.cont,
    zpow_neg, ← inv_zpow, Complex.inv_eq_conj hx, map_div₀, Complex.conj_ofReal]

private theorem arch_or : χ = arch K χ'.weight χ'.param ∨
    χ = arch K (-χ'.weight) χ'.param := by
  rcases eq_archEmb_or_conj ((archEmb K').comp e.toRingHom)
    ((continuous_archEmb K').comp h.cont) with hp|hp
  · exact .inl (h.eq_arch_of_pos (DFunLike.congr_fun hp))
  · exact .inr (h.eq_arch_of_neg (DFunLike.congr_fun hp))

theorem param : χ.param = χ'.param := by rcases h.arch_or with a|a <;> rw [a, param_arch]

theorem natAbs_weight : χ.weight.natAbs = χ'.weight.natAbs := by
  have hw := χ'.weight_of_real
  rcases h.arch_or with a|a <;>
    rw [a, weight_arch, e.absDegree_eq_of_continuous_local h.cont] <;> split <;> omega

theorem shift : χ.shift = χ'.shift := by
  unfold LocalChar.shift
  rw [h.param, h.natAbs_weight, e.absDegree_eq_of_continuous_local h.cont]

theorem shifts : χ.shifts = χ'.shifts := by
  unfold LocalChar.shifts
  rw [h.shift, e.absDegree_eq_of_continuous_local h.cont]

end Arch

theorem L : χ.L = χ'.L := by
  rcases LocalFld.dichotomy K with ha|ha
  · have := (e.toRingHom.isArch_iff h.cont).mp ha
    rw [L_arch, L_arch, h.shifts]
  · have := (e.toRingHom.ultra_iff h.cont).mp ha
    rw [L_finite, L_finite, h.roots, e.resCard_eq_of_continuous_local h.cont]

end Iso

end OAI.NumberTheory.Langlands.LocalChar
