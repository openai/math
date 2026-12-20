module

public import OAI.NumberTheory.ShaAV.Mark.Slope
public import OAI.NumberTheory.ShaAV.Mark.JetCore
public import OAI.NumberTheory.ShaAV.AG.CI.Arc
import OAI.NumberTheory.ShaAV.Smooth.VelocityArc

/-! ## Testing transversality in translated charts -/

public section

namespace SAV.Mark

variable [NNData] [SmoothKit]

lemma jet_transverse_iff {X : AV} {L : ℕ} {x : X} {k : X.ι}
    {ι : Type*} {f : ι → X → ℂ}
    (hf : ∀ i, f i ∈ X.forms L) (hne : X.coord x k ≠ 0) (hx : x ∈ zeros f) :
    X.TransverseAt x L f ↔ ∀ h, (∀ i, slope h (jet X x k L (f i)) = 0) → h = 0 := by
  have hv : LinearIndependent ℂ (X.lift x + X.param.arc 0).velocity :=
    X.param.linearIndependent_velocity_translate x
  rw [X.transverseAt_iff_velocity hf hx (X.lift x + X.param.arc 0) (by simp) hv hne]
  simp only [slope_apply, jet_eq hne (hf _)]

end SAV.Mark
