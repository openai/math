module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.PointedArc

/-!
# Refining sprigs

In the *Arithmetic estimates* setting: simultaneous pointed refinement over any common
desk; and refinement through étale maps with a chosen lift of the
marked center (e.g., principal neighborhoods).

We also record that the sprig model can use an arbitrary split étale
parameter neighborhood in affine form, after principal restriction
retaining the section.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace PointedArc

/-- Geometry of refinement. -/
structure ThermalShift (K : IntermediateField ℚ ℂ) : Prop where
  affine (D : Desk K) {B : Type} [CommRing B]
      (f : D.A →+* B) (s : B) (q : B →+* D.A)
      (et : (Polynomial.eval₂RingHom f s).Etale) (split : q.comp f = .id _)
      (cut : q s = 0) :
    ∃ (S : PointedArc D) (g : B →+* S.J.A),
      g.comp f = S.base.ψ ∧ g s = S.tip ∧ S.sect.ψ.comp g = q ∧
      ∃ b : B, (letI := g.toAlgebra; IsLocalization.Away b S.J.A) ∧ IsUnit (q b)
  gather {ι : Type} [Finite ι] {D : ι → Desk K} (D' : Desk K)
      (S : ∀ i, PointedArc (D i)) (h : ∀ i, D i ≤ D') :
    ∃ T : PointedArc D', ∀ i, Nonempty ((S i).Amplifies T (Desk.arrow (h i)))
  through {D : Desk K} (S : PointedArc D) {J : Hall}
      (f : Pass J S.J) (y : J.Mark) (et : f.ψ.Etale) (center : f.lift y = S.J.zero) :
    ∃ (D' : Desk K) (h : D ≤ D') (T : PointedArc D')
      (a : S.Amplifies T (Desk.arrow h)) (b : Pass T.J J),
      a.g = f.comp b ∧ b.lift T.J.zero = y
  pointed_etale {D D' : Desk K} {S : PointedArc D} {T : PointedArc D'} {h : D ≤ D'}
      (a : S.Amplifies T (Desk.arrow h)) :
    a.g.Pointed ∧ a.g.ψ.Etale
  unique {D D' : Desk K} {S : PointedArc D} {T : PointedArc D'} {h : D ≤ D'}
      (a b : S.Amplifies T (Desk.arrow h)) :
    a = b
  trans {D D' D'' : Desk K} {S : PointedArc D} {T : PointedArc D'} {U : PointedArc D''}
      {h : D ≤ D'} {k : D' ≤ D''}
      (a : S.Amplifies T (Desk.arrow h)) (b : T.Amplifies U (Desk.arrow k)) :
    ∃ c : S.Amplifies U (Desk.arrow (h.trans k)), c.g = a.g.comp b.g

end PointedArc

class ArcRefinementLaws : Prop where
  canopy (K : IntermediateField ℚ ℂ) [IsAlgClosed K] :
    PointedArc.ThermalShift K

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
