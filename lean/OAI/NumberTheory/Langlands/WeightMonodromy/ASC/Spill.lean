module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Elevator
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.API
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Batch.Stage.Rehearsal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Excluding spill

Apply the finite spill-to-palette construction and pass to the asymptotic
regime of the ASC obstruction.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open Analysis.Langlands ArithmeticGeometry.Langlands

open Real Filter Batch

theorem exp_beats (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, x^n ≤ exp (ε*x) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_exp_mul_div_rpow_atTop n ε he).eventually (eventually_ge_atTop 1)] with x hx h
  rw [rpow_natCast, le_div_iff₀ (pow_pos hx _), one_mul] at h
  exact h

theorem eventual_room (ℓ : ℕ) {ε : ℝ} (he : 0 < ε)
    {g : Set Nat.Primes} (hg : g ∈ cofinite) :
    ∀ᶠ T in atTop, Room ℓ g T ε := by
  have hg' : gᶜ.Finite := hg
  obtain ⟨M, hM⟩ := (hg'.image PNT.primes.L).bddAbove
  let c := 8 * log (2*ℓ + 5)
  have hu := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually
    (eventually_ge_atTop (c/ε))
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop (1/ε), eventually_gt_atTop (M+1),
    eventually_ge_atTop (log ℓ), exp_beats 2 he, hu] with T hT ht h hm many hh
  rw [div_le_iff₀ he, mul_comm] at ht hh
  refine ⟨hT, ht, many, by nlinarith, ?_, ?_⟩
  · have hpos : 0 < T := by linarith
    apply hh.trans_eq
    rw [slack, pow_two, mul_left_comm _ ε, ← rpow_add hpos, ← rpow_add_one hpos.ne']
    norm_num
  intro p hp
  by_contra hv
  have h₁ := hM (Set.mem_image_of_mem PNT.primes.L (show p ∈ gᶜ from hv))
  have h₂ := (Pack.mem_band.mp hp).1
  linarith

section

variable {I : Type} {U : UFrame I} {T : I → ℝ}

theorem ltd (x : ℝ) : Limited (U.std x) := by
  refine limited_iff.mpr ⟨⌈|x|⌉₊, ?_⟩
  rw [← U.std_natCast, ← U.std_abs, U.std_le]
  exact Nat.le_ceil _

theorem tends (h : Huge (U.cls T)) : Tendsto T U.f atTop :=
  tendsto_atTop.mpr (fun x => (U.cls_le (fun _ => x) T).mp ((ltd x).lt h).le)

theorem sublog (h : Huge (U.cls T)) :
    Subpower (U.cls T) (U.cls T).log := by
  apply h.subpower_iff.mpr
  intro n
  apply (U.cls_le (fun i => |log (T i)|^n) T).mpr
  suffices hh : ∀ᶠ x : ℝ in atTop, |log x|^n ≤ x from (tends h).eventually hh
  filter_upwards [eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (exp_beats n zero_lt_one)] with x hx he
  rw [one_mul, exp_log (zero_lt_one.trans hx)] at he
  rwa [abs_of_nonneg (log_nonneg hx.le)]

theorem subbudget (C d : ℝ) (h : Huge (U.cls T)) {R : I → ℝ}
    (hr : Subpower (U.cls T) (U.cls R)) :
    Subpower (U.cls T) (U.cls (fun i => budget C (T i) d (R i))) := by
  have small (x : ℝ) : Subpower (U.cls T) (U.std x) := (ltd x).subpower
  exact ((sublog h).add (small (10*C))).add <|
    (small 16).mul <| ((small 2).mul ((small d).mul (hr.add (small 1)))).add (small 1)

end

public theorem spill [PeriodRings] [EN.PredictionResults]
    (geom : Elevator) (deny : Forbid) : Interp.Spill := by
  intro ℓ _ X I U T a h hr ε he hv
  obtain ⟨C, hC, g, hg, step⟩ := geom ℓ X
  let d : ℝ := Fintype.card (X.ι × X.ι)
  apply deny I U T _ (fun i => slack (T i)) ε C (1/4) h (subbudget C d h hr) he hC
    (by norm_num)
  filter_upwards [hv, (tends h).eventually (eventual_room ℓ he hg)] with i valid room
  let s : Stage ℓ := ⟨X, T i, ε, C, hC, g, room, a i, valid⟩
  exact ⟨⟨s.slack_nn, le_rfl⟩, s.rehearse (step _ s.k_pos)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
