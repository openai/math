module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ThetaComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.HeatControl
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.InitialBound

/-!
# Theta heat step

*Arithmetic estimates* Theorem F.16.
We use the cheap comparisons of CuspComparison.Dawn.
Marker budget similar to CuspComparison.Answer; sample uses
CuspComparison.Shallow (positivity check like SweepEstimates.Split).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open CuspComparison StateSpace SurfaceMetric Filter
open scoped UpperHalfPlane Topology

namespace Steam

lemma sample {α : Type} (l : Filter α) (k : α → ℝ)
    (hk : ∀ i, 1 ≤ k i) (grows : Tendsto k l atTop) :
    Warmup l k (shallow ∘ k) ∧ ∀ i, 1 < k i → 0 < shallow (k i) := by
  refine ⟨⟨fun i => mul_nonneg (zero_le_one.trans (hk i))
    (Real.rpow_nonneg (Real.log_nonneg (hk i)) _), ?_⟩,
    fun i h => mul_pos (zero_lt_one.trans h) (Real.rpow_pos_of_pos (Real.log_pos h) _)⟩
  refine (early_shallow (k := fun i => max 2 (k i))
    (tendsto_atTop_mono (fun _ => le_max_right _ _) grows)
    (fun _ => (one_lt_two.trans_le (le_max_left _ _)))).early.congr' ?_
  filter_upwards [grows.eventually (eventually_ge_atTop 2)] with i hi
  rw [max_eq_right hi]
  rfl

section
open Press
open scoped Boiler NNReal
variable [Boiler] [Digit]
variable {α : Type} {l : Filter α} {k : α → ℝ}
variable {A : α → Arena} [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold]
variable (I : Type) [Finite I]

variable {a : ∀ i, ComplexState (A i) .unit Unit}

private lemma cost (g : Tendsto k l atTop)
    (budget : ∃ C : ℝ, ∀ᶠ i in l, dist (a i).val (AmbientSpace.step _ _ _ 0) ≤
      Therm.unit.width * √(Real.log (k i)) + C) :
    ∃ W > 0, ∀ᶠ i in l,
      dist (echo I (lantern (A i) .unit)) (echo I (a i)) ^ 2 ≤ W * Real.log (k i) := by
  obtain ⟨b,loc⟩ := lantern_close .unit
  obtain ⟨K,tail⟩ := tail_bounds (ι := Duo) Therm.unit.width b
  obtain ⟨C,budget⟩ := budget
  let L : ℝ≥0 := Nat.card I + 1
  refine ⟨((L : ℝ) * 2)^2, by unfold L; positivity, ?_⟩
  have r := Real.tendsto_log_atTop.comp g
  filter_upwards [budget, r.eventually (eventually_ge_atTop 0),
    (Real.tendsto_sqrt_atTop.comp r).eventually (eventually_ge_atTop (K+C))] with i cap hp big
  obtain ⟨low,high⟩ := close_tails_zero (loc (A := A i))
  have h := (tail le_rfl).2 low high
  simp only [Function.comp_apply] at hp big
  rw [← Real.sq_sqrt hp, ← mul_pow]
  refine pow_le_pow_left₀ dist_nonneg ((echo_lip.dist_le_mul ..).trans ?_) _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ L.2
  change dist (lantern (A i) .unit).val (a i).val ≤ _
  refine (dist_triangle_right _ _ _).trans ((add_le_add h cap).trans ?_)
  simp only [Therm.width_unit, one_mul]
  linarith only [big]

end

open Press
open scoped Boiler

theorem thetaHeat_holds [Boiler] [QueryActionLaws] (glow : Glow) : NozzleClaim where
  compare w l m v summer seed I _ _ f bf lf near R _ := by
    obtain ⟨shine,mx,-⟩ := (LocalPriceLaws.applies glow summer .unit).complex seed
    let b i := lantern (w.A i) .unit
    have oa i := QueryActionLaws.orbit (mx i)
    have ob i := QueryActionLaws.orbit (show (b i).Maxwell from lantern_maxwell)
    change Nozzle.Test _ _ _ _ _
      (fun i => echo I ∘ eclipse (complexMaxwell .unit (v i))) (fun i => echo I ∘ eclipse (b i))
    refine transfer R summer.grows bf (fun i => echo_balanced (oa i).2.1)
      (fun i => echo_balanced (ob i).2.1) lf
      (fun i => echo_lip.comp (lightBound (ob i).2.1 (ob i).1)) ?_ ?_
    · simpa only [Function.comp_apply, fun i => (oa i).1] using! near
    · simp only [Function.comp_apply, fun i => (oa i).1, fun i => (ob i).1]
      obtain ⟨C,h⟩ := shine.1.bounds
      exact cost I summer.grows ⟨C, h.mono fun _ hi => hi.2⟩

theorem of_prerequisites [Boiler] [QueryActionLaws] [Dawn] (glow : Glow) : SteamClaim where
  compare w l m v summer seed I _ _ f bf lf near R _ early :=
    gentle R summer.grows early.nonneg early.early (fun i => (bf i).heated (lf i) R)
      ((thetaHeat_holds glow).compare w l m v summer seed I f bf lf near R (coast R))
      (Dawn.rehearsed w l m v summer seed)
  sample := sample

theorem thetaConsequence_holds (steam : SteamClaim) : ThetaConsequence where
  theta W _ blaze R := by
    obtain ⟨-, m, summer, activation⟩ := blaze
    obtain ⟨v, seed, hv⟩ := activation.plus .unit (by simp)
    unfold Activation.Theta
    rw [hv]
    intro I _ _ f bf lf near s early
    exact steam.compare W.sortie W.U m v summer seed I f bf lf near R s
      ⟨fun i => (early.pos i).le, early.early⟩

end Steam
end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
