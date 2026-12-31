module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cross
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
public import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.AG.Spread
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG _root_.CategoryTheory Space

variable {R : Roster} [ChartDimAPI R.k] {S : Shape R}
  [S.CrossingLaw] [S.BedAPI] {l : ℕ} [NeZero l]

/-- Lift two full points meeting a common finite-level eye to a common full orbit. -/
public lemma crossEye {s} (e : (S.gd l).Eye (S.overhead l) s)
    {y y' : S.atlas ⊤ (baseAlg R.k)}
    (h : ratPt ((S.forget le_top).app y) ∈ s)
    (h' : ratPt ((S.forget le_top).app y') ∈ s) :
    ∃ (a : S.Actor ⊤ (baseAlg R.k)) (ha : a.Fits 0), ha.act y = y' := by
  have t := (S.bed l).charted
  have hx := t.red e.closed.isLocallyClosed
  obtain ⟨x,ex⟩ := hx.exists_ratPt_lift t ((range_red s).symm.subset h)
  obtain ⟨x',ex'⟩ := hx.exists_ratPt_lift t ((range_red s).symm.subset h')
  have hi := spread_irred (t.red_closed e.closed).pt.isInducing (by rw [range_red]; exact e.irred)
  have hc := Cup.cart_red t (S.bed l).fresh.toAiry e.closed e.stable
  obtain ⟨_,_,_,_,_,_,eq⟩ := S.crossing_cart hc hx e.dim hi x x' y y' ex.symm ex'.symm
  exact ⟨_,_,eq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
