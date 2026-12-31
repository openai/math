module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Calibration
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Good

import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Gauges
import OAI.NumberTheory.Langlands.EN.ReadingComparisonClosure

/-!
# Dictionary: the defining gauges converge

We spell this out separately for ease of reference (`Gauges` proves
the quantitative versions and in slightly different units).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN _root_.Filter Calibration
open scoped Topology

attribute [local instance] EN.readingComparisonResults

variable {H : Geo finiteKit} {w : ℝ} (g : Good H w)
include g

public theorem cLen_limit :
    Tendsto (fun k : ℕ => lon ((cells k none).thermal H 1) / w - Real.log (k + 1))
      atTop (𝓝 (cLen H w)) :=
  (cal_length g).lim.congr' (.of_forall fun k => by
    have d : (cells k none).w = k + 1 := Nat.cast_add_one _
    rw [length, d])

public theorem c2_limit (u) :
    Tendsto (fun k : ℕ => dist ((boxes k u).state H (u.map smooth) 1) 0 ^ 2 / w - Real.log (k + 1))
      atTop (𝓝 (c2 H w u)) :=
  (cal_energy g u).lim.congr' (.of_forall fun k => by
    have d : (cells k u).w = k + 1 := Nat.cast_add_one _
    rw [energy, d]
    rfl)

public theorem speed_limit (s : Scale) :
    Tendsto (fun k : ℕ =>
      let b := boxes k s
      let x := b.state H (smooth s) 1
      dist x (push (b.shift (smooth s) 1) x) / Real.sqrt w / s.η)
      atTop (𝓝 (speed H w s)) := by
  have h := (cal_pace g s).lim.mul_const (s.d.val : ℝ)
  rw [div_mul_cancel₀ _ (by positivity)] at h
  refine h.congr' (.of_forall fun k => ?_)
  dsimp only
  rw [Calibration.pace, Box.cadence, Box.W_zero]
  let b := boxes k (some s)
  let d := dist (b.state H (some (smooth s)) 1) (b.W H (some (smooth s)) 1 1)
  change d / s.beat / √w * s.d.val = d / √w / s.η
  unfold Scale.η Scale.beat
  rw [one_div, div_inv_eq_mul, div_inv_eq_mul]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Compression

