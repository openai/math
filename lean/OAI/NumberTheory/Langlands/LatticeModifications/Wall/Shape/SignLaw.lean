module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Spell
public import OAI.NumberTheory.Langlands.AG.ChartedDefs

/-!
Perfect QP law for signs
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

class SignLaw : Prop where
  pqp {a : ℕ} {q : Eon} (h : q.Valid S a) : PerfectQP h.sign

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
