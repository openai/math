module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayRecovery
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Excess

/-!
# Additional disk API

Routine support to interpret disk estimates.
-/

@[expose] public noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Job

open OAI.NumberTheory.Transcendence.Schanuel CAT Presentation ShiftedLattice Filter MeasureTheory VolumeComparison PriceSelection

variable {K : Type} [Field K] [InterpolationSystem]
variable {j : Job K} {F : Pod ℕ} {σ : K →+* ℂ}
variable {m : Mask (Safe F.b.arch)} [Mask.Full m]
variable {k : ℝ} {n : ℕ} {C' L ε d : ℝ}
variable {f : ℂ → AuxiliaryCompletion F.C m (F.safe j.X)}

def rmsFn (j : Job K) (F : Pod ℕ) (σ : K →+* ℂ)
    (m : Mask (Safe F.b.arch)) [Mask.Full m] (k : ℝ) (n : ℕ)
    (f : ℂ → AuxiliaryCompletion F.C m (F.safe j.X)) (θ : Spin) : ℝ :=
  dist (AuxiliaryCompletion.put m (j.faceA F σ (fun _ => θ)))
    (f (rim (j.S true) (θ true))) / uMac k n

def rms (x : Spin → ℝ) := √(∫ θ, x θ ^ 2 ∂hue Bool)

omit [InterpolationSystem] in
lemma square_integrable {x : Spin → ℝ} (hc : Continuous x) :
    Integrable (fun θ => x θ ^ 2) (hue Bool) :=
  (hc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [InterpolationSystem] in
lemma rms_of_excess {x : Spin → ℝ} (hc : Continuous x) (hx : ∀ θ, 0 ≤ x θ)
    {δ : ℝ} (he : 0 ≤ ε) (hd : δ ≤ ε/2) (h : DiagramBounds.Excess (hue Bool) x (ε/2) δ) :
    rms x ≤ ε := by
  have h₀ : 0 ≤ ε/2 := by positivity
  refine le_trans (Real.sqrt_le_iff.mpr ⟨add_nonneg h₀ h.nonneg,
    (h.integral_sq h₀ hc.aestronglyMeasurable hx).2⟩) ?_
  linarith

lemma rms_iff (hk : 1 < k) (he : 0 ≤ ε) :
    rms (j.rmsFn F σ m k n f) ≤ ε ↔
    ∫ θ : Spin, dist (AuxiliaryCompletion.put m (j.faceA F σ (fun _ => θ)))
      (f (rim (j.S true) (θ true))) ^ 2 ∂(hue Bool) ≤ (ε * uMac k n)^2 := by
  simp only [rms, rmsFn, div_pow, Real.sqrt_le_iff]
  rw [integral_div, and_iff_right he, div_le_iff₀ (pow_pos (uMac_pos hk n) _), mul_pow]

lemma rmsFn_constant (z : AuxiliaryCompletion F.C m (F.safe j.X))
    (h : Continuous (fun θ : Spin => j.faceA F σ (fun _ => θ))) :
    Continuous (j.rmsFn F σ m k n (fun _ => z)) :=
  (((AuxiliaryCompletion.isometry_put _).continuous.comp h).dist continuous_const).div_const _

lemma Disc.rms_le (h : j.Disc F σ m k n C' L ε d f)
    (hk : 1 < k) (hs : 0 ≤ j.S true) (he : 0 ≤ ε) :
    Continuous (j.rmsFn F σ m k n f) ∧ rms (j.rmsFn F σ m k n f) ≤ ε := by
  have c : Continuous (fun θ : Spin => f (rim (j.S true) (θ true))) :=
    h.holo.continuousOn.comp_continuous (by unfold rim; fun_prop) (by
      intro θ; simp [rim, Complex.norm_exp, Metric.mem_closedBall]; linarith)
  exact ⟨(((AuxiliaryCompletion.isometry_put _).continuous.comp h.continuous).dist c).div_const _,
    (rms_iff hk he).mpr h.error⟩

/-- Padded disk, if asked to extend the estimate to small indices with a slack:
finite slack always suffices (and can also pay for any side cost). -/
lemma Disc.pad (hk : 1 < k) (he : 0 ≤ ε) (hl : 0 ≤ L)
    (h : Continuous (fun θ : Spin => j.faceA F σ (fun _ => θ))) (bill : ℝ) :
    ∃ e ≥ 0, bill ≤ ε + e ∧ ∃ g, j.Disc F σ m k n C' L (ε + e) d g := by
  let z := AuxiliaryCompletion.put m (j.faceD F σ (fun _ => 1))
  let a := rms (j.rmsFn F σ m k n (fun _ => z))
  let e := max |d| (max bill a)
  have h₁ : |d| ≤ e := le_max_left ..
  have h₀ := (abs_nonneg d).trans h₁
  have p := add_nonneg he h₀
  have le : e ≤ ε + e := le_add_of_nonneg_left he
  have hb := (le_max_left bill a).trans ((le_max_right ..).trans le)
  have ha := (le_max_right bill a).trans ((le_max_right ..).trans le)
  refine ⟨e,h₀,hb,fun _ => z,WHolo.const ..,
    ⟨z,fun _ _ => Strip.refl _ (mul_nonneg hl (signal_pos hk n).le)⟩,
    h,(rms_iff hk p).mp ha,?_,?_⟩
  · simpa using (fun (s : ℂ) (_ : ‖s‖ ≤ Real.exp (-C' * k)) =>
      mul_nonneg p (uMac_pos hk n).le)
  · simpa [z] using h₁.trans le

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Job
