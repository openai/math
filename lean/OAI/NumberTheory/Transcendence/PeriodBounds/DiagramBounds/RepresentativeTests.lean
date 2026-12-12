module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PaddedDisks

/-!
# Testing alongside a single representative

Triangle slack for the single-target RMS assertion (*Arithmetic estimates* L23314),
also allowing variation in the target.
Interpretive API.
Credits as Addenda. Same method as
LocalEstimates.Cameo.ChoirWarm (see in `Proof`, `error_transfer`):
modified to Spin and pure metric space formulation.
Compare originally `Tail.Shade` `mean`.
We include center comparison and chain lemmas moved from Shade.
-/

public section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Job

open OAI.NumberTheory.Transcendence.Schanuel Presentation VolumeComparison PriceSelection DiagramBounds

lemma rms_le_nearby
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {a : Spin → X} (ha : Continuous a)
    {x : Spin → X} {m ε δ : ℝ} (hm : 0 < m) (he : 0 ≤ ε) (hd : δ ≤ ε/4)
    (h : Excess (hue Bool) (fun θ => dist (a θ) (x θ) / m) (ε/2) δ)
    {i : X → Y} (hi : Isometry i)
    {y : Spin → Y} (cy : Continuous y) (hy : ∀ θ, dist (i (x θ)) (y θ) / m ≤ ε/4) :
    Continuous (fun θ => dist (i (a θ)) (y θ) / m) ∧
    rms (fun θ => dist (i (a θ)) (y θ) / m) ≤ ε := by
  have hc := ((hi.continuous.comp ha).dist cy).div_const m
  have hn : ∀ θ, 0 ≤ dist (i (a θ)) (y θ) / m := fun _ => div_nonneg dist_nonneg hm.le
  refine ⟨hc, rms_of_excess hc hn he le_rfl ?_⟩
  refine (h.add ((Excess.const _ (ε/4)).zero (by positivity))).mono
    (fun θ => ?_) (by simp) (by linarith)
  calc
    _ ≤ (dist (i (a θ)) (i (x θ)) + dist (i (x θ)) (y θ)) / m :=
      div_le_div_of_nonneg_right (dist_triangle ..) hm.le
    _ ≤ dist (a θ) (x θ) / m + ε/4 := by
      rw [hi.dist_eq, add_div]
      exact add_le_add le_rfl (hy θ)

lemma shade_center_compare {X : Type*} [MetricSpace X] (x y z : X)
    {m ε d : ℝ} (hm : 0 < m)
    (hd : |dist x z / m - d| < ε/4)
    (he : dist x y / m ≤ ε/4) :
    |dist y z / m - d| ≤ ε := by
  have : |dist y z / m - dist x z / m| ≤ ε/4 := by
    rw [← sub_div, abs_div, abs_of_pos hm]
    exact (div_le_div_of_nonneg_right
      ((abs_dist_sub_le _ _ _).trans_eq (dist_comm ..)) hm.le).trans he
  exact (abs_sub_le _ (dist x z / m) _).trans (by linarith [abs_nonneg (dist x z / m - d)])

lemma shade_chain {X : Type*} [MetricSpace X] (u v x y : X)
    {m ε d : ℝ} (hm : 0 < m)
    (hd : dist x y / m ≤ d + ε/4) (hle : d ≤ ε/16)
    (hx : dist x u / m ≤ ε/4) (hy : dist y v / m ≤ ε/4)
    (he : 0 < ε) : dist u v ≤ ε * m := by
  apply (div_le_iff₀ hm).mp
  refine (div_le_div_of_nonneg_right (dist_triangle4 u x y v) hm.le).trans ?_
  rw [add_div, add_div, dist_comm u x]
  linarith

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Job
