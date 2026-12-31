module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ArcTests

/-! # Through-site consequence -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.Arc

open AlgebraicGeometry.Langlands
open Scene

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}
variable {ct : Y.Activation r C}
variable {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T} {j : Y.Chart b}
variable {U : Finset K.Places} {δ : ℝ} {a : j.Arc ct U δ}

lemma Through.strings {z d f v} (h : a.Through z d f v) :
    a.path.strings z = f.strings := by
  funext i
  suffices (a.path.strings z i).map (C.toMer F.osc i) = (f.strings i).map (C.toMer F.osc i) from
    Tags.String.map_toMer_injective _ _ this
  rw [Path.match_strings, ← Path.evalTune, h.1]
  exact Tags.Framed.map_string _ (f i)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.Arc
