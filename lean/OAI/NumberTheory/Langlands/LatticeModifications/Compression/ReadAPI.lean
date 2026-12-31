module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RealAPI

/-!
# API specification: compression readouts
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

/-- The readout hypotheses hold for extraction and the reduced coordinate,
used to define `compress` and `red`. -/
class ReadAPI : Prop where
  extract_ok {H : Geo finiteKit} {w : ℝ} (g : Good H w) {T : ℝ} (h : 0 ≤ T)
      (M : Lab finiteKit) :
    IsProbe H T M (extract T)
  reduced_ok {H : Geo finiteKit} {w : ℝ} (g : Good H w) {T : ℝ} (h : 0 ≤ T)
      (M : Lab finiteKit) :
    IsProbe H T M (reduced T)

variable [RealAPI] [ReadAPI]
variable {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
variable {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
variable {w : ℝ} {m : Msg ι B M} {J : Mark ι B D} {T : ℝ} {x : State H D.lab}

/-- Stability of `compress` (which is `observe (extract T) ...`). -/
lemma OK.y (h : OK w m J T x) :
    RealLaws realC w m J T x (extract T) :=
  RealAPI.laws.2 h (ReadAPI.extract_ok h.good h.nonneg M)

/-- Stability of `red` (which is `observe (reduced T) ...`). -/
lemma OK.r (h : OK w m J T x) :
    RealLaws realC w m J T x (reduced T) :=
  RealAPI.laws.2 h (ReadAPI.reduced_ok h.good h.nonneg M)

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
