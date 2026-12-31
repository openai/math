module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bakery
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Magma
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.BakeAPI

/-! Closure interface for Magma. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

class MagmaService : Prop where
  serve (u : Stem) (hu : u.Valid) :
    ∃ Q, Magma Q Bake ∧ ∀ (c : Backdrop u.T) [c.Valid] (s : u.Shoot c)
      (p : Pixel c.sky), p.FiniteSpan → Q (s.geo p)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

