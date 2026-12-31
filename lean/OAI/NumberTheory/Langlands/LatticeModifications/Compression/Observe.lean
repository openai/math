module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Probe
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Limit

/-! # Real values of an observable -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Filter

variable {ι B : Type} [Fintype ι] [AddCommGroup B]
variable {M : Lab finiteKit} {D : ALab finiteKit}
variable {H : Geo finiteKit}

/-- Readout map. -/
abbrev Readout (H : Geo finiteKit) (M : Lab finiteKit) (Z : Type) :=
  {A N : Lab finiteKit} → State H (Scene A N M) → Z

/-- Limiting value. -/
def observe {Z : Type} [MetricSpace Z] [Nonempty Z]
    (P : Readout H M Z)
    (m : Msg ι B M) (J : Mark ι B D) (T : ℝ) (x : State H D.lab) : Z :=
  limUnder (trials m J) fun t => P (t.input m J T x)

@[simp] theorem observe_extract (m : Msg ι B M) (J : Mark ι B D) (T : ℝ)
    (x : State H D.lab) :
    observe (extract T) m J T x = compress m J T x := rfl

@[simp] theorem observe_reduced (m : Msg ι B M) (J : Mark ι B D) (T : ℝ)
    (x : State H D.lab) :
    observe (reduced T) m J T x = red m J T x := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
