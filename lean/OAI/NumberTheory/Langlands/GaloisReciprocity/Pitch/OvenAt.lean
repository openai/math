module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Kitchen

/-! Producing a payload relative to one given base. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
open ArithmeticIntersections Arith

def OvenAt (E : Base) (P : Payload) : Prop :=
  ∀ {B : Base} [Ambient B.R] [Full B.R] [Trimmed B.R] [B.Valid],
    ∀ {I : Type} {U : UFrame I} (s : Frame U) (g : I → Geo)
      (r : ∀ i, Kitchen B E (g i)) (C : ℝ),
    U.Strong ℝ → s.Budget g → 0 < C → (∀ i, (r i).Valid C) →
      P s g (fun i => (r i).κ)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
