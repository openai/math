module

public import OAI.NumberTheory.ShaFiniteness.Tape.DigitProof
public import OAI.NumberTheory.ShaFiniteness.Tape.GenerationProof

/-!
# Interfaces for assembling the tape proof

* `Patch`: the part of the data describing local towers.
* `Trend`: growth/continuity results obtained during analysis of the local constraints.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable {D : Script}

structure Square.Patch (S : Square D) where
  vert (v) : Tower (S.vertMotion v)
  put (v) (w) : (S.V w).obj →+ vert v

namespace Tape
variable {S : Square D} (t : Tape S)

def patch : S.Patch := ⟨t.vert,t.put⟩

class Trend : Prop where
  sec_growth (B) {X} (hX : t.Small X) :
    Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X))
  close_history {B : t.Hist} (hB : B.On t.Adm) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : t.Cut → t.Cut,
      B.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ) →
        (∀ w, dist (t.sol (B.instCut f) w) (t.sol B w) < ε) ∧
        (∀ X, |t.deg (B.instCut f) X - t.deg B X| < ε)

end Tape
end OAI.NumberTheory.ShaFiniteness
