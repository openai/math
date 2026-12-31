module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shore

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

variable (F : FieldOver R.toGround) (t : Tag R.p F.K) (D : ℝ)

/-- Pebble target, as algebra over W(k). -/
abbrev shingle : CommAlgCat.{0} (WittVector R.p R.k) :=
  letI := (((F.sieve t D).comp (F.ashore D)).comp
    (WittVector.map (algebraMap R.k (unitBall F.K)))).toAlgebra
  CommAlgCat.of _ (F.pebble t D)

abbrev castaway : F.W →+* (shingle F t D) :=
  (F.sieve t D).comp (F.ashore D)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
