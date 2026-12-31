module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.OvenAt
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bakery

/-! Magma service with payload choice. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

class MagmaSync : Prop where
  serve (u : Stem) (hu : u.Valid) (P : Payload) (h : OvenAt u.E P) :
    ∃ Q, Magma Q P ∧ ∀ (c : Backdrop u.T) [c.Valid] (s : u.Shoot c)
      (p : Pixel c.sky), p.FiniteSpan → Q (s.geo p)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
