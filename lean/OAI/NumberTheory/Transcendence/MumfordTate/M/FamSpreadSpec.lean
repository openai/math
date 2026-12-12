module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkBeacon
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCharts

/-! # Spreading the measuring line: interface -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

namespace NcfLine.Cart

variable {α ι : Type} [Fintype ι] {r : ℕ}
variable {R R' : Type} [CommRing R] [CommRing R']
variable {C : NcfLine (Cube α) ι R} {C' : NcfLine (Cube α) ι R'}
variable {f : R →+* R'}

/-- Pull back a beacon across base change. -/
def beacon (a : Cart f C' C) (b : C.Beacon r) : C'.Beacon r :=
  b.baseChange a.affine (by simp)

lemma beacon_face (a : Cart f C' C) (b : C.Beacon r) (i) :
    (a.beacon b).face i = ((a.affine.app Cube.empty).hom : _ → _) ⁻¹' b.face i := rfl

end NcfLine.Cart

class BeaconSpread : Prop where
  spread
    {α ι : Type} [Finite α] [Fintype ι] {r : ℕ}
    (C : NcfLine (Cube α) ι ℚ) (b : C.Beacon r) :
    ∃ (N : ℤ) (_ : N ≠ 0) (R : Type) (_ : CommRing R) (_ : IsLocalization.Away N R)
      (f : R →+* ℚ) (C₀ : NcfLine (Cube α) ι R) (b₀ : C₀.Beacon r)
      (a : NcfLine.Cart f C C₀), a.beacon b₀ = b

end OAI.NumberTheory.Transcendence.MumfordTate.M
