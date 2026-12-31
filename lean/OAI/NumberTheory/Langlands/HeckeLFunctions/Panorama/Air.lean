module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Dress
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama

/-!
# Open air panoramas for unary wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama

open FundamentalCurve

variable {C : Ac.{0}} [Tensor C] {S T : Scope C}
  {G : Ground} {A : Arena G} {k : Type} [Field k] {ι : Type} {n : ℕ}

/-- Inputs for tracking all background operators. -/
structure Air (P : Panorama S T ι (Fin n → G.Z)) (d : T.Dress A k) : Prop where
  escape (s : Set G.Z) : IsCompact s →
    P.Often fun p => ∀ i j, i ≠ j → p i / p j ∉ s
  unary {X Y} (i) {f : T.A X Y} : d.W.rat f →
    P.Visible fun p => d.W.tr (p i) f

end OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama
