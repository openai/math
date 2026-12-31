module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Volume
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Haar measures for markings
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open MeasureTheory

abbrev Ground.Valid (G : Ground) := J.Valid G.p G.k G.n G.σ

abbrev Ground.Haar (G : Ground) : Measure G.J := J.haar _ _ _ _

abbrev Roster.Haar (R : Roster) : Measure R.JAll :=
  Measure.pi (fun _ ↦ R.toGround.Haar)


end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.J

/-- Bundle for working with varying grounds. -/
class HaveValid : Prop where
  valid (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
      (n : ℕ) {E : Type} [Finite E] (σ : Equiv.Perm E) :
    Valid p k n σ

attribute [instance] HaveValid.valid

example [HaveValid] (R : Wall.Roster) : R.Valid := inferInstance

end OAI.NumberTheory.Langlands.LatticeModifications.J
