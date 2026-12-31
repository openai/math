module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Certification
public import OAI.NumberTheory.Langlands.EN.Zoom.Zoom
public import OAI.NumberTheory.Langlands.EN.EntropyWorld

/-!
# Pressure relay from a world

The transfer map takes the generic minimizer with target references, divides
by total weight, then specializes to the anchor and cools into the zoom.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN

variable {ι V : Type} [Fintype ι]

/-- Reference list for targets at places `v` with weights `w`. -/
abbrev worldSpecs (v : ι → V) (w : ι → ℝ) : RefSpec V where
  ι := ι
  site i := .loc (v i)
  w := w

/-- Pressure relay with zoom around place `a`. -/
def worldRelay (W : World finiteKit V) (a : V) (Z : Zoom (W.loc a))
    (v : ι → V) (w : ι → ℝ) : Relay ι where
  geo i := i.elim Z.geo (fun j => W.loc (v j))
  c := ∑ i, w i
  transfer y := Z.cool (W.sun a (dilate (∑ i, w i)⁻¹ (W.minimizer (worldSpecs v w) y)))

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
