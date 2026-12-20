module

public import OAI.NumberTheory.ShaFiniteness.Chi.Cover
public import OAI.NumberTheory.ShaFiniteness.Activation.Quiet

/-!
# Shift through charge by the χ argument

The Duo supplies opposite Gaussian marker flags. The charge walk and
weight filtration produce a stable shield on the charged window. Its
overlap errors come from

* the small Gaussian boundary layer, and
* a defect measured on one fixed pair of flags over a sufficiently long
  uncharged window, hence controlled on average by the rebate.

This realizes the leakage criterion; in particular the required displacement
is measured on exactly the screen belonging to this charge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Activation.Scene
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

lemma quiet (low : c.initial.mass ≤ scale c.q * u.L ^ 4)
    {Y : c.Flag} (seed : c.Pulse Y) : c.Quiet Y := by
  obtain ⟨m⟩ : Nonempty c.Duo := inferInstance
  refine ⟨_, fun w => mul_nonneg u.L_pos.le (m.leakage w 0).leak_nonneg,
    m.leak_ave _ low, fun w a => ?_⟩
  rw [← c.iris_day, ← c.iris_day, c.wind_iris]
  have o := m.destination w
  obtain ⟨n,p⟩ := m.orthos seed w
  refine ((m.leakage w a).transport_push (c.day w).grade o.eq n p ?_ ?_).trans
    (add_le_add (by money) le_rfl)
  · rw [size_sq_cadd, p, show (c.day w).depth = u.P from rfl]
    have k := o.small
    rw [c.rate_flag] at k
    money only [seed.size_sq, k]
  · dsimp only
    change dist (push _ ((c.day w).iris _) : F (c.day w).bar.Cut) _ ^ 2 ≤ _
    rw [← c.wind_iris]
    refine ((c.day w).dist_sq ..).trans ?_
    rw [show (c.day w).depth = u.P from rfl]
    money only [m.absorb seed w a]

end Activation.Scene

instance [TapeTheory] [FlagTheory.{1}] : PulseTheory where
  quiet low _ seed := Activation.Scene.quiet _ low seed

end OAI.NumberTheory.ShaFiniteness
