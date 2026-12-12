module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Monoidal
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Tate

/-!
# Twist cancellation interface
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open DAgm

/-- Cancellation and vanishing of negative weight. Restricted to affine cells. -/
class TwistCancel : Prop where
  cancel {k : Type} [Field k] [CharZero k] {A : Cell (SmFT k)} (h : A.AllAffine) (n : ℕ) :
    Function.Bijective fun f : (Q k).obj A ⟶ (Q k).obj (Tpow k n) =>
      (Q k).obj (T k) ◁ f
  negative {k : Type} [Field k] [CharZero k] {A : Cell (SmFT k)} (h : A.AllAffine) :
    Subsingleton ((Q k).obj (T k) ⊗ (Q k).obj A ⟶ 𝟙_ _)

end OAI.NumberTheory.Transcendence.MixedTate.DAK
