module
public import OAI.NumberTheory.RankCircuits.XL.Auto.Injective
public import OAI.NumberTheory.RankCircuits.XL.North.Sky
import Mathlib.Analysis.Normed.Group.Ultra

/-! Listening modulo prime powers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
open North

variable (p : Primes)

def tuning : ℤ_[p] →+* ℂ :=
  (beam p).symm.toAlgHom.toRingHom.comp (algebraMap _ _)

@[simp] theorem beam_tuning (a : ℤ_[p]) : beam p (tuning p a) = algebraMap _ _ a :=
  (beam p).apply_symm_apply _

@[simp] theorem unbeam_int (a : ℤ_[p]) : (beam p).symm (algebraMap _ _ a) = tuning p a := rfl

abbrev Ear := QL p →ₗ[ℤ_[p]] Divs p

def listen {p} (l : Ear p) : ℂ →+ Divs p :=
  l.toAddMonoidHom.comp (beam p).toRingEquiv.toAddMonoidHom

theorem listen_tuning {p} (l : Ear p) (a : ℤ_[p]) (z : ℂ) :
    listen l (tuning p a * z) = a • listen l z := by
  change l (beam p _) = _
  rw [map_mul, beam_tuning, ← Algebra.smul_def, map_smul]; rfl

theorem norm_algebra (a : ℤ_[p]) : ‖(algebraMap _ (QL p)) a‖ = ‖a‖ := by
  rw [IsScalarTower.algebraMap_apply _ ℚ_[p] _, norm_algebraMap']; rfl

theorem exists_ear (r : ℕ) : ∃ l : Ear p, l 1 = Divs.coin p r ∧
    ∀ z, ‖z‖ ≤ (p : ℝ)⁻¹ ^ r → l z = 0 := by
  let M : Submodule ℤ_[p] (QL p) := {
    carrier := {z | ‖z‖ ≤ (p : ℝ)⁻¹ ^ r}
    zero_mem' := by rw [Set.mem_ofPred_eq, norm_zero]; positivity
    add_mem' := fun hx hy => (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
    smul_mem' := by
      intro a z h
      rw [Set.mem_ofPred_eq, Algebra.smul_def, norm_mul, norm_algebra]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans h }
  have hu (a : ℤ_[p]) (h : a • M.mkQ 1 = 0) : a • Divs.coin p r = 0 := by
    rw [← map_smul, Algebra.smul_def, mul_one, ← LinearMap.mem_ker, Submodule.ker_mkQ] at h
    change ‖_‖ ≤ _ at h
    rwa [Divs.smul_coin_eq_zero, ← map_zero (residue p r), residue_eq_iff_norm, sub_zero,
      zpow_neg, zpow_natCast, ← inv_pow, ← norm_algebra]
  obtain ⟨l,hl⟩ := Divs.extend_single p _ _ hu
  refine ⟨l ∘ₗ M.mkQ, hl, fun z h => ?_⟩
  have hk : M.mkQ z = 0 := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact h
  rw [LinearMap.comp_apply, hk, map_zero]

end OAI.NumberTheory.RankCircuits.XL.Classic
