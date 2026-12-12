module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Tint
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Net
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Excess

/-!
# Gap bounds for a slot

Both phases (including sheets). All quantities in macro units. We express
the estimates on bounded nets and the full torus.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open OAI.Analysis.Harmonic VolumeComparison MeasureTheory OAI.NumberTheory.Transcendence.Schanuel

abbrev Torus := Bool → Circle

/-- True angle s; false angle w-root. -/
def pair (s w : Circle) : Torus
  | true => s
  | false => w

/-- `a` is the external length, `d` the diagonal. -/
def gap (a : ℝ) (d : Torus → ℝ) (θ : Torus) := 2*a^2 - d θ ^ 2

structure Settlement (s : Finset Torus) (V : Set (Measure Circle))
    (a : ℝ) (d : Torus → ℝ) (ε : ℝ) : Prop where
  continuous : Continuous d
  diag (θ) : -ε ≤ gap a d θ
  slice (ν : Measure Circle) (hν : ν ∈ V) (x : Circle) :
    ∫ w, |gap a d (pair x w)| ∂ν ≤ ε
  mean : ∫ θ, |gap a d θ| ∂(hue Bool) ≤ ε
  mesh (q : Torus → Torus) (hq : Nearest s q) (θ) :
    |d θ ^ 2 - (d (q θ)) ^ 2| ≤ ε
  mean_nearest (q : Torus → Torus) (hq : Nearest s q) (hm : Measurable q) :
    ∫ θ, |gap a d (q θ)| ∂(hue Bool) ≤ ε

/-- Average recovery cost on the net. -/
structure MeshError (s : Finset Torus) (t a : ℝ) (fee : Torus → ℝ) (ε : ℝ) : Prop where
  nearest (q : Torus → Torus) (hq : Nearest s q) :
    Excess (hue Bool) (fun θ => fee (q θ)) (t*a) ε
  rms (q : Torus → Torus) (hq : Nearest s q) (hm : Measurable q) :
    Integrable (fun θ => fee (q θ) ^ 2) (hue Bool) ∧
      ∫ θ, fee (q θ) ^ 2 ∂(hue Bool) ≤ (t*a + ε)^2

lemma Settlement.mono {s V a d ε} (h : Settlement s V a d ε)
    {ε'} (le : ε ≤ ε') : Settlement s V a d ε' where
  continuous := h.continuous
  diag θ := (neg_le_neg le).trans (h.diag θ)
  slice _ w _ := (h.slice _ w _).trans le
  mean := h.mean.trans le
  mesh _ w θ := (h.mesh _ w θ).trans le
  mean_nearest _ w m := (h.mean_nearest _ w m).trans le

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
