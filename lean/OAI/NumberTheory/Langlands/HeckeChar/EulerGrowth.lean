module

public import OAI.NumberTheory.Langlands.HeckeChar.Euler
public import OAI.NumberTheory.Langlands.HeckeChar.GlobalUnitary
public import OAI.NumberTheory.Langlands.LocalChar.LocalL
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
import OAI.NumberTheory.Langlands.LocalChar.LocalLBasic
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.EulerData.Algebra
import OAI.NumberTheory.Langlands.EulerData.LFuncEuler
import OAI.NumberTheory.Langlands.LocalEulerFactors

/-!
# Bounds, twists and product of local factors for Hecke characters
-/

public section
noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.HeckeChar

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]
variable (χ : HeckeChar F)

theorem card_roots_le (v : FinPlace F) : (χ.euler.roots v).card ≤ 1 :=
  LocalChar.card_roots_le _

theorem norm_of_mem_roots {v : FinPlace F} {α : ℂ} (h : α ∈ χ.euler.roots v) :
    ‖α‖ = (v.q : ℝ) ^ (-χ.exponent) := by
  rw [← v.resCard_comp, ← χ.exponent_localComponent v.toPlace]
  exact LocalChar.norm_of_mem_roots _ h

theorem hasGrowth : χ.euler.HasGrowth (-χ.exponent) :=
  ⟨⟨1, χ.card_roots_le⟩, fun _ _ h ↦ (χ.norm_of_mem_roots h).le⟩

theorem card_arch (v : InfinitePlace F) : (χ.euler.arch v).card = v.mult := by
  rw [← v.absDegree_comp]
  exact LocalChar.card_shifts _

theorem card_shifts : χ.euler.shifts.card = Module.finrank ℚ F := by
  simp [EulerData.shifts, Multiset.card_sum, card_arch, InfinitePlace.sum_mult_eq]

theorem exponent_le_re_of_mem_shifts {μ : ℂ} (h : μ ∈ χ.euler.shifts) : χ.exponent ≤ μ.re := by
  obtain ⟨v,hv⟩ := χ.euler.mem_shifts.mp h
  rw [← χ.exponent_localComponent v.toPlace]
  exact LocalChar.exponent_le_re_of_mem_shifts _ hv

theorem tempered (h : χ.IsUnitary) : χ.euler.Tempered := by
  rw [isUnitary_iff] at h
  exact ⟨by simpa [h] using χ.hasGrowth,
    fun _ hm ↦ h ▸ χ.exponent_le_re_of_mem_shifts hm⟩

@[simp] theorem conductorNorm_mul_normPow (s : ℂ) :
    (χ * normPow F s).conductorNorm = χ.conductorNorm := by
  simp [conductorNorm]

@[simp] theorem conductorNorm_normPow (s : ℂ) : (normPow F s).conductorNorm = 1 := by
  simp [conductorNorm]

theorem euler_mul_normPow (s : ℂ) :
    (χ * normPow F s).euler = χ.euler.translate s := by
  apply EulerData.ext
  · funext v
    simp only [euler_roots, localComponent_mul, localComponent_normPow, EulerData.translate]
    rw [← v.resCard_comp]
    exact LocalChar.roots_mul_normPow _ _
  · funext v
    simp only [euler_arch, localComponent_mul, localComponent_normPow, EulerData.translate]
    rw [LocalChar.shifts_mul_normPow]
    simp [add_comm]
  · simp [EulerData.translate, euler_conductor]

end OAI.NumberTheory.Langlands.HeckeChar

namespace OAI.NumberTheory.Langlands.HeckeChar

open _root_.NumberField Langlands.MerUnits

variable {F : Type} [Field F] [NumberField F]
variable (χ : HeckeChar F)

theorem euler_localFinite (v : FinPlace F) :
    χ.euler.localFinite v = (χ.localComponent v.toPlace).L := by
  rw [EulerData.localFinite, ← v.resCard_comp]
  exact (LocalChar.L_finite _).symm

theorem euler_localInfinite (v : InfinitePlace F) :
    χ.euler.localInfinite v = (χ.localComponent v.toPlace).L :=
  (LocalChar.L_arch _).symm

theorem archFactor_eq :
    χ.euler.archFactor = ∏ v : InfinitePlace F, (χ.localComponent v.toPlace).L := by
  simp only [EulerData.archFactor_eq_prod, euler_localInfinite]

theorem archFactor_ne_zero {s : ℂ} (hs : 0 < s.re + χ.exponent) :
    χ.euler.archFactor s ≠ 0 :=
  χ.euler.archFactor_ne_zero fun _ h ↦ hs.trans_le
    (add_le_add_right (χ.exponent_le_re_of_mem_shifts h) _)

theorem eulerProduct_ne_zero {s : ℂ} (hs : 1 < s.re + χ.exponent) :
    χ.euler.eulerProduct s ≠ 0 :=
  χ.hasGrowth.eulerProduct_ne_zero (by linarith)

theorem local_L_ne_zero (v : Place F) {s : ℂ} (hs : 0 < s.re + χ.exponent) :
    (χ.localComponent v).L s ≠ 0 :=
  LocalChar.L_ne_zero _ (by rwa [exponent_localComponent])

theorem hasProd_L {s : ℂ} (hs : 1 < s.re + χ.exponent) :
    HasProd (fun v ↦ (χ.localComponent v).L s)
      (χ.euler.archFactor s * χ.euler.eulerProduct s) := by
  rw [← Place.equivSum.symm.hasProd_iff, mul_comm]
  apply HasProd.sum
  · have := χ.hasGrowth.hasProd (s := s) (by linarith)
    simp only [euler_localFinite] at this
    exact this
  · rw [archFactor_eq, prod_apply (fun _ _ ↦
      ((ord_eq_zero_iff _ _).mpr (χ.local_L_ne_zero _ (one_pos.trans hs))).ge)]
    exact hasProd_fintype _

variable (F)

theorem ord_archFactor_neg (s : ℂ) : (normPow F (-s)).euler.archFactor.ord s < 0 := by
  rw [archFactor_eq, ord_prod]
  apply Finset.sum_neg
  · intro v _
    rw [localComponent_normPow]
    exact (LocalChar.ord_L_neg_iff _ (by simp)).mpr rfl
  · exact Finset.univ_nonempty

end OAI.NumberTheory.Langlands.HeckeChar
