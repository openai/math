module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Amplitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Visibility
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RainDrops

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}


open Filter

namespace Shape
lemma eclipses_eventually (S : Shape R)
    [ClosedMarkerAPI R.p R.k R.n R.E] [BasicMarkAPI R.p R.k R.n R.E] :
    ∀ᶠ a in atTop, S.Eclipses a := by
  obtain ⟨a,v⟩ := S.visibility
  refine (eventually_ge_atTop a).mono fun a' ge K _ _ _ _ b => ?_
  obtain ⟨c,e,h⟩ := S.visible_replace v (VClosed.field K) b
  obtain ⟨j,rfl⟩ := b.smul_domain c e.symm
  exact ⟨j,h.mono ge⟩

end Shape

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
