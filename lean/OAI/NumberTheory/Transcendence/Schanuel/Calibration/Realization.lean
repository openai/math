module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Pattern
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Transmission
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Closure

/-!
# Calibration venue

The context for specializing arithmetic diagrams: given a foam,
engines and a family of transmissions, we aim at a séance on this
venue (seeing positive-primitive correspondences between packets).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open DiskDiagram Pairing

variable {p : Plan}

abbrev SelectedScales.venue (f : SelectedScales p) (A : f.I → p.P → StateSpace) : DiagramScale f.I p.P where
  toScale := f.scale
  k := f.n
  arena s i := A i s

abbrev SelectedScales.lens (f : SelectedScales p) (w : Waist p) : Lens f.I where
  Phase := Phase
  sample i := Phase.shrink (w.S (f.n i))
  mem i q := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Phase.norm_shrink_le_one (w.S_pos _).le q
  tiny i C := Real.exp (-C * p.K (f.n i))
  anti i := fun _ _ h => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (p.K_pos _).le)

abbrev Relay (f : SelectedScales p) (E : StateFamily f)
    (B : f.I → p.P → Broadcast) (A : f.I → p.P → StateSpace) :=
  ∀ i s, Transmission (E i s) (p.pattern (f.n i)) (B i s) (A i s)

end OAI.NumberTheory.Transcendence.Schanuel.Calibration
