module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Paint
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sketch
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.SensorBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorRaw

/-!
# Pictures

Given concrete thermal input to an entropy geometry
(`Thread.Input`), take the readings of valid panels in that geometry.
We extend sensor readings to the **picture**: the polygon base generalizes
to a true tap, and the upgrades generalize to measurable windows.

* `C.showPanel x`: reading of a panel via the beam.
* `C.picture L p g y`: a family of window upgrades `g` on readouts `y`
  from baseline tap profile `p`.
* `C.lens L p`: plain tap.
* `C.ray L p g y`: single window.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open MT Analysis.Langlands.Square Filter EN

namespace MT

/-- Per-window contribution to energy distance squared.
Arguments `p` and `g` are *differences* (between two base profiles
and respectively two upgrade images). -/
def crossEnergy (p : Profile) (g : Image) : ℝ :=
  ∫ x : Xi, ((p x.1 + g x)^2 - (p x.1)^2) ∂rays

end MT

namespace Thread.Input

variable {K : Type} [Field K] {T : Thermal K} {G : Geo finiteKit}
  (C : Input T G)

def showPanel {L : Lab finiteKit} (x : Panel T L) : State G L :=
  C.beam.wk L (x.pt C.M)

variable (L : Lab finiteKit)

def picture {ι : Type} [Fintype ι] (p : Profile) (g : ι → Image)
    (y : T.Tag → ι → L → K) : State G L :=
  limUnder atTop (fun n : ℕ =>
    warm (C.showPanel (T.sensor L (sketch p n) (fun i => paint (g i) n) y)) (-(n:ℝ)))

def lens (p : Profile) : State G L :=
  C.picture L (ι := Empty) p 0 0

def ray (p : Profile) (g : Image) (y : T.Tag → L → K) : State G L :=
  C.picture L p (fun _ : Unit => g) (fun t _ => y t)

end Thread.Input
end OAI.NumberTheory.Langlands.WeightMonodromy
