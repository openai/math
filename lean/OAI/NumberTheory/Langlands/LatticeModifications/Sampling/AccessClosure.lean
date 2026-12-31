module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ThirdAccess
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.DegreePositiveAPI.Degree
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Access
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RainDrops
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.DegreeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Room
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePruning
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SpreadProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedCut
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.QC.FreeRank

/-!
Access and degree positivity closure.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Wall

open AG

open scoped AG.Concrete

attribute [local instance]
  ampleAPI wingIsolationTheorem Ground.meadowQPTheorem
  roomLawTheorem pruning

private lemma prism (R : Roster) : Ark.Prism R.toGround := by /- proof -/
  intro X hx ι _ f g y x h m
  exact hx.cut (by simpa [Nat.card_eq_fintype_card] using QC.free_hasRank X ι) h m

private lemma dye {R : Roster} (S : Shape R) : Ark.Dye S := by /- proof -/
  intro K _ _ _ a b h
  have : CharP K R.p := CharP.of_ringHom_of_ne_zero (algebraMap R.k K) _ (NeZero.ne _)
  exact a.smul_domain b h

private lemma shared (R : Roster) :
    AccessAPI R ∧ ThirdAccessAPI R ∧ DegreePositiveAPI R := by
  have := chowField R.k R.p
  have := Concrete.courtyard R.k
  have land (S : Shape R) : LandAPI S := landAPI S
  have orb (S : Shape R) : S.OrbitLaw := Concrete.orbitLaw S
  have sp (S : Shape R) : Ark.Spreads S := fun _ x w => exists_backdrop x w
  exact ⟨Ark.access orb (prism R) dye sp, Ark.third orb (prism R) dye sp,
    Ark.degree orb (prism R) dye⟩

public theorem accessAPI (R : Roster) : AccessAPI R := by
  exact (shared R).1

public theorem thirdAccessAPI (R : Roster) : ThirdAccessAPI R := by
  exact (shared R).2.1

public theorem degreePositiveAPI (R : Roster) : DegreePositiveAPI R := by
  exact (shared R).2.2

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
