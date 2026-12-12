module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.ChangeOfSites

/-!
# Stretch with pivots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Test
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type} [Field K]
    [Fintype C] [Nonempty C] (T : Test M Y Q C J K)

def harbor : Q × M.port ↪ (bands M Y C).port where
  toFun z := (fun _ => T.pivot z.1, z.2)
  inj' := by
    obtain ⟨y,hy⟩ := T.nonempty
    intro x z e
    exact Prod.ext (T.pivot.injective (congrFun (congrArg Prod.fst e) ⟨y,hy⟩))
      (by have := congrArg Prod.snd e; exact this)

variable [Fintype J] [Fintype Q] [Nonempty Q]
    (p : Port J K .arch)

theorem fee_base {R : ℝ} (hR : 0 < R) {t} (P : Thermal t) (h : ℝ) :
    R * breadth (Q × M.port) - swell (bands M Y C) R * breadth (bands M Y C).port
      ≤ T.fee p 1 P h := by
  classical
  let U := (policy ℂ T.harbor).transpose
  have e : T.run p 1 * U = 1 := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [U,Matrix.mul_apply,policy]
    -- as in Test.surj
    change T.run p 1 (i,a) ((fun _ => T.pivot j), b) = _
    rw [run, stitch_sync _ _ _ T.nonempty, T.pivoted']
    rw [Matrix.one_apply]
    by_cases h : i = j
    · by_cases h' : a = b <;> simp [h,h',Port.evalM]
    · simp [h,Port.evalM]
  simpa [fee] using stretch_water _ P _ U e (c := 0)
    (Real.exp_zero.symm ▸ (Op.policy T.harbor.injective).transpose) hR h

theorem fee_floor {R : ℝ} (hR : 0 < R) {t} (P : Thermal t) (h : ℝ)
    (w : C → ℂ) (hn : ∀ c, w c ≠ 0)
    {D : ℝ} (hw : ∀ c, -D ≤ t * Real.log ‖w c‖) :
    R * breadth (Q × M.port) - swell (bands M Y C) R * breadth (bands M Y C).port - D
      ≤ T.fee p w P h := by
  rw [sub_le_iff_le_add]
  refine (T.fee_base p hR P h).trans (T.fee_recolor_le p P (w := 1) (fun _ => one_ne_zero) hn ?_ h)
  intro c
  rw [Pi.one_apply, map_one, Real.log_one, mul_zero, ← neg_le_iff_add_nonneg]
  exact hw c

end OAI.NumberTheory.Transcendence.VolumeComparison.Test
