module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Amplitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

open GD Rain Ordnance
variable {R : Roster} {S : Shape R}
  {D : Setting R}


/-- Generation by sections on reduced pieces. -/
def Clasp.Shine (c : Clasp S) (X : Film D S) (e : (X.O.level : ℕ∞) ≤ c.l)
    (s : X.Y.gd.Pixel) (L : EPicR s.gd) : Prop :=
  ∀ d t, t = X.home c e d ∩ ptMap (X.leave c e) ⁻¹' s.set →
    ∀ h : Set.MapsTo (ptMap (X.leave c e)) t s.set,
      ((X.hearth c e).gd.red t).Radiant
        (EPicR.pull (Crystal.restrict (X.leaveMap c e) h) L)

/-- Theorem: true-piece hypothesis suffices for the fully basic
generation test on finite pieces. -/
def Film.Sundog (X : Film D S) : Prop :=
  ∀ (s : X.Y.gd.Pixel) (L : EPicR s.gd),
    RealCoeff.Rational L → X.r.PieceGenerated s L →
    ∃ (a : ℕ) (q : Eon) (h : q.Valid (S.arrow Set.univ) a)
      (e : (X.O.level : ℕ∞) ≤ q.l),
      X.Tempered h.brooch e Set.univ ∧ h.brooch.Shine X e s L

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
