module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bakery
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.AirwavesAPI

/-! Closure interface for Airwaves. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch

class AirwavesService : Prop where
  serve (u : Stem) (hu : u.Valid) :
    ∃ Q, Airwaves Q ∧ ∀ (c : Backdrop u.T) [c.Valid] (s : u.Shoot c)
      (p : Pixel c.sky), p.FiniteSpan → Q (s.geo p)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

