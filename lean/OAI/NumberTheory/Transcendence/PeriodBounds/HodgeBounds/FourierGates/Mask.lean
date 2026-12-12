module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Port
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Growth
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.SubfieldMatrices

/-!
# Coordinate masks

Generic API for the final projections of *Arithmetic estimates* §13.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open Arith PeriodBounds Puiseux OAI.NumberTheory.Transcendence.Schanuel Matrix

section
variable {X : Type*} [DecidableEq X]

def mask (R : Type*) [Zero R] [One R] (s : Set X) : Matrix X X R :=
  diagonal (s.indicator fun _ => 1)

variable (R S : Type*) [Zero R] [One R] [Zero S] [One S]
variable (s : Set X)

lemma mask_apply (x y : X) [Decidable (x = y ∧ x ∈ s)] :
    mask R s x y = if x = y ∧ x ∈ s then 1 else 0 := by
  classical
  by_cases h : x = y <;> simp [h, mask]
  exact Set.indicator_apply _ _ _

lemma map_mask {H : Type*} [FunLike H R S] [ZeroHomClass H R S] [OneHomClass H R S]
    (φ : H) : (mask R s).map φ = mask S s := by
  classical
  ext
  simp [mask_apply, apply_ite φ]

@[simp] lemma mask_empty : mask R (∅ : Set X) = 0 := by simp [mask]

@[simp] lemma mask_univ : mask R (Set.univ : Set X) = 1 := by simp [mask]

end

variable {J K X : Type} [DecidableEq X]
  (f : ValuationType) (s : Set X)

lemma inMat_mask (k : Subfield ℂ) : InMat k (mask ℂ s) := by
  classical
  intro x y
  rw [mask_apply]; split <;> simp

open scoped Matrix.Norms.L2Operator

lemma norm_mask_le [Fintype X] : ‖mask ℂ s‖ ≤ 1 := by
  rw [mask, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => ?_
  classical
  rw [Set.indicator_apply]; split <;> simp

lemma on_mask [Fintype X] : f.On (mask ℂ s) 1 := by
  cases f
  · exact ValuationType.on_arch.mpr (norm_mask_le s)
  · classical
    refine ⟨zero_le_one, fun x y => ?_⟩
    rw [mask_apply]; split <;> simp

lemma opNorm_mask_le [Fintype X] (v) : opNorm v (mask (completedAt v) s) ≤ 1 := by
  classical
  cases v
  · exact norm_mask_le s
  · exact opNorm_some_le _ _ (by simp) zero_le_one (fun x y => by rw [mask_apply]; split <;> simp)

variable [Field K] [Fintype J]
variable {f}

lemma Port.absoluteM_mask (p : Port J K f) : AbsoluteM p.σ p.z (mask (Puiseux J K) s) := by
  rw [← map_mask K _ _ HahnSeries.C]; exact absoluteM_C _

@[simp] lemma Port.evalM_mask (p : Port J K f) :
    p.evalM (mask (Puiseux J K) s) = mask ℂ s := by
  rw [← map_mask K (Puiseux J K) _ HahnSeries.C, Port.evalM, Puiseux.evalM_C,
    map_mask, map_mask]

lemma Puiseux.GrowthBudget.full_mask [Fintype X] [NumberField K] {e : J → ℕ+} (b : GrowthBudget K e) :
    b.Full (mask (Puiseux J K) s) := by
  rw [← map_mask K _ _ HahnSeries.C]
  refine ⟨(pole_C _).mono b.m_nonneg, fun v σ => ?_⟩
  refine (bulk_C ?_).mono (pole_C _) b.m_nonneg (b.b_nonneg v σ) le_rfl (b.h_nonneg v σ)
  rw [map_mask, Real.exp_zero]; exact opNorm_mask_le s _

end OAI.NumberTheory.Transcendence.VolumeComparison
