module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.Stretch
public import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.Cost
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Direct
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeBounds

/-!
# Recolor

Routine adapters to mask bound (one flag, so pure), to hub limit.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds
open Filter Topology

variable {M : PortLayout} {Y : Finset ℝ} {Q C : Type} [Fintype C] [Nonempty C]

theorem bands_pure (h : ℝ) (y : Y) (a : C → ℂ) :
    (berth (bands M Y C) Q h).Pure (fun p => a (p.2.1 y)) := by
  refine Layout.At.pure (s := wall y) ?_
  intro x z hx
  exact congrArg a ((hx.2 y rfl).1 y rfl)

namespace Test
variable {J K : Type} [Field K] {f : ValuationType} [Fintype J]
    (T : Test M Y Q C J K) (p : Port J K f)

theorem run_recolor (a w : C → ℂ) (y : Y) :
    vec (T.run p (a * w)) = fun i => a (i.2.1 y) * vec (T.run p w) i := by
  funext ⟨i,k,j⟩
  unfold vec run
  by_cases h : ∃ c, k = fun _ => c
  · obtain ⟨c,rfl⟩ := h
    simp [stitch_sync _ _ _ T.nonempty, mul_assoc]
  · push Not at h
    simp [stitch_off _ _ _ i (k,j) h]

variable [Fintype Q] {t : ℝ} (P : f.Price t)

theorem run_ne [Nonempty Q] (w) (hw : ∀ c, w c ≠ 0) : vec (T.run p w) ≠ 0 :=
  (T.gen p w hw).vec_ne

theorem tends (w) (hw : ∀ c, w c ≠ 0) :
    Tendsto (T.fee p w P) atTop (𝓝 (T.vol p w P)) := by
  cases f with
  | arch => exact T.tends_arch p w P hw
  | frost =>
    rw [fee_frost _ _ _ _ hw, vol_frost _ _ _ _ hw]
    exact Gen.tends_feeₚ ..

variable {w w' : C → ℂ} {d : ℝ}

theorem fee_recolor_le [Nonempty Q] (hw : ∀ c, w c ≠ 0) (hw' : ∀ c, w' c ≠ 0)
    (hd : ∀ c, t * Real.log (f.v (w c)) ≤ t * Real.log (f.v (w' c)) + d)
    (h : ℝ) :
    T.fee p w P h ≤ T.fee p w' P h + d := by
  rw [fee, fee, water_eq, water_eq, sub_add_eq_add_sub, sub_le_sub_iff_right]
  have ht := cost_tpos f P
  let L := berth (bands M Y C) (Q × M.port) h
  have ha (c) : f.v ((w/w') c) ≤ Real.exp (d/t) := by
    rw [Pi.div_apply, map_div₀]
    have h0 : 0 < f.v (w c) := f.v.pos (hw c)
    have h1 : 0 < f.v (w' c) := f.v.pos (hw' c)
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div h0.ne' h1.ne', le_div_iff₀' ht]
    linarith [hd c]
  obtain ⟨y,hy⟩ := T.nonempty
  have := cost_mask f P L (bands_pure h ⟨y,hy⟩ (w/w')) (fun i => ha _) (vec (T.run p w'))
  rw [← run_recolor, show w / w' * w' = w from funext fun c => div_mul_cancel₀ _ (hw' c),
    ← Real.exp_mul, div_mul_cancel₀ _ ht.ne'] at this
  refine (Real.log_le_log (cost_pos f P _ (T.run_ne p _ hw)) this).trans_eq ?_
  rw [Real.log_mul (by positivity) (cost_pos f P _ (T.run_ne p _ hw')).ne', Real.log_exp,
    add_comm]

theorem fee_recolor_abs (hw : ∀ c, w c ≠ 0) (hw' : ∀ c, w' c ≠ 0)
    (hd : ∀ c, |t * Real.log (f.v (w c)) - t * Real.log (f.v (w' c))| ≤ d)
    (h : ℝ) :
    |T.fee p w P h - T.fee p w' P h| ≤ d := by
  cases isEmpty_or_nonempty Q with
  | inl he =>
    obtain ⟨c⟩ := (inferInstance : Nonempty C)
    simpa [fee, water, show ¬ Nonempty (Q × M.port) from fun ⟨x⟩ => he.false x.1] using
      (abs_nonneg _).trans (hd c)
  | inr =>
    have h1 := T.fee_recolor_le p P hw hw' (d := d)
      (fun c => by linarith [(abs_le.mp (hd c)).2]) h
    have h2 := T.fee_recolor_le p P hw' hw (d := d)
      (fun c => by linarith [(abs_le.mp (hd c)).1]) h
    rw [abs_le]
    constructor <;> linarith

theorem fee_recolor {ε ε' : ℝ} (hw : T.Scored f t ε w) (hw' : T.Scored f t ε' w') (h : ℝ) :
    |T.fee p w P h - T.fee p w' P h| ≤ ε + ε' :=
  T.fee_recolor_abs p P hw.nonzero hw'.nonzero
    (fun c => (abs_sub_le _ (T.score c) _).trans
      (add_le_add (hw.bound c) (by rw [abs_sub_comm]; exact hw'.bound c))) _

theorem vol_recolor {ε ε' : ℝ} (hw : T.Scored f t ε w) (hw' : T.Scored f t ε' w') :
    |T.vol p w P - T.vol p w' P| ≤ ε + ε' :=
  le_of_tendsto' ((T.tends p P _ hw.nonzero).sub (T.tends p P _ hw'.nonzero)).abs
    (T.fee_recolor p P hw hw')

end Test
end OAI.NumberTheory.Transcendence.VolumeComparison
