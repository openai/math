module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.PeriodPair
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Rep
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiSchemeDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.PI
public import OAI.NumberTheory.Transcendence.Eff.ModuleDefs

/-!
# Interface: PI oracle on tuples of geometric periods over ℚ

Entries are periods of cells over ℚ: the pairing of a de Rham class with a
rational Betti functional. Degrees assumed common (one can always shift).
Intermediate step for the KZ algorithm.
-/

@[expose] public noncomputable section

open AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Effective

open Cell

class QEPI : Prop where
  oracle [HBFinite] : Can (
    ALL (ι : Type) [Fintype ι] [ERep ι] (X : ι → Cell (SchFT ℚ)) [∀ j, CellRep (X j)],
    finData ι ⟶ₑ (INPUT j, cellData (X j)) ⟶ₑ
    INPUT (i : ℤ) (x : ∀ j, (X j).HD i)
      (φ : ∀ j, (X j).HB (Sp.pt (algebraMap ℚ ℂ)) ℚ i →ₗ[ℚ] ℚ),
    PIOracle (fun j => (X j).periodPair (algebraMap ℚ ℂ) i (x j) (φ j)))

end OAI.NumberTheory.Transcendence.Effective
