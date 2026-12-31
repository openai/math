module

public import OAI.NumberTheory.Langlands.EN.Canvas
public import OAI.NumberTheory.Langlands.EN.LowAll
public import OAI.NumberTheory.Langlands.LabelFinite

/-!
# Observables on a compression experiment

The comparisons behind `comp:grid`, `comp:real` work for more than just
extraction and the reduced coordinate. We spell out the interface, so that
in particular it can be reused in Paper 5's transfer with extra pulses.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Lab

/-- Labels for the experiment. -/
abbrev Scene (A N M : Lab finiteKit) : Lab finiteKit :=
  (A.prod N).prod M

def noiseShift (A : Lab finiteKit) (N : ALab finiteKit) (M : Lab finiteKit) :
    Shift (Scene A N.lab M) N :=
  ((Shift.reg N).onSnd A).onFst M

/-- Translate noise by a function of catalyst and message. -/
def wind (A : Lab finiteKit) (N : ALab finiteKit) (M : Lab finiteKit)
    (f : A → M → N) : Gate (Scene A N.lab M) (Scene A N.lab M) :=
  (noiseShift A N M).byMap ⟨(fun r => f r.1.1 r.2), True.intro⟩ fun _ _ => rfl

/-- A compatible readout into any metric space. In `grow` we use catalyst
coordinates (old, pad) and noise coordinates (old, pad), and require that the
new state be the tensor of old state, cold catalyst pad and hot noise pad.
In `steady` we require invariance under the noise gate on inputs with noise
upper cap T and overall lower cap 0. -/
structure Probe (H : Geo finiteKit) (T : ℝ) (M : Lab finiteKit)
    (Z : Type) [MetricSpace Z] where
  read {A N : Lab finiteKit} : State H (Scene A N M) → Z
  lip {A N} (x y : State H (Scene A N M)) : dist (read x) (read y) ≤ dist x y
  grow {A N A' N' P Q : Lab finiteKit} (ea : Gate A' (A.prod P)) (en : Gate N' (N.prod Q))
      (x : State H (Scene A N M)) (y : State H (Scene A' N' M)) :
    tile id y =
      tile (fun r : Scene A' N' M => (((ea r.1.1).1, (en r.1.2).1), r.2)) x *
      tile (fun r : Scene A' N' M => (ea r.1.1).2) (0 : State H P) *
      tile (fun r : Scene A' N' M => (en r.1.2).2) (anchor H Q T) →
    read y = read x
  steady (A : Lab finiteKit) (N : ALab finiteKit) (f : A → M → N)
      (x : State H (Scene A N.lab M)) :
    LowAll x 0 → High (noiseShift A N M) x T →
    read (push (wind A N M f) x) = read x

/-- Predicate version (without introducing a structure map at the boundary). -/
def IsProbe (H : Geo finiteKit) (T : ℝ) (M : Lab finiteKit)
    {Z : Type} [MetricSpace Z]
    (readout : {A N : Lab finiteKit} → State H (Scene A N M) → Z) : Prop :=
  ∃ P : Probe H T M Z, @P.read = @readout

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
