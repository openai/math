module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import OAI.NumberTheory.Transcendence.Geo.PD.Defs
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Defs

/-!
# A projective smooth slice

Interface convenient for induction on dimension.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles

open AlgebraicGeometry

/-- Smooth projective slice by a very ample line bundle (Bertini). -/
class Slicing : Prop where
  slice {k : Type} [Field k] [Infinite k] {X : SchFT k}
      (hs : Smooth X.π) (hp : IsProper X.π) (hne : Nonempty X.X)
      {d : ℕ} (hd : ∀ x, X.π.rdim x = d + 1)
      {L : X.X.Line} (ha : L.IsVeryAmple X.π) :
    ∃ (I : X.X.IdealSheafData) (s : X.X.Raw),
      L.Reg s ∧ (∀ x, I.stalk x = Ideal.span {s x}) ∧
      Nonempty (X.closedSub I).X ∧
      Smooth (X.closedSub I).π ∧
      (∀ x, (X.closedSub I).π.rdim x = d) ∧
      (∀ x, IsMax x → IsUnit (s x))

end OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles
