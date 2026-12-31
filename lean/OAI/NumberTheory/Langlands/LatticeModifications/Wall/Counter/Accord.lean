module

public import OAI.NumberTheory.Langlands.LatticeModifications.CounterLedger
public import OAI.NumberTheory.Langlands.LatticeModifications.Ledger.Heading

/-!
# Alignment of tester marks with a payment direction

The charge counter's effective fees map additively to yaws. We use
this map to request relief and separate-support squares.
Unlike identifying yaws with fee coordinates this also permits
further degrees of freedom in the yaws.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open PIT Lab Supply

variable {R : Roster} {S : Shape R} {σ D : Type} [Finite σ] [AddCommGroup D]
  (Q : Counter S σ)

/-- Label agreement for the bill map from fees to yaws. -/
structure Accord (H : Heading D Q.ι) (bill : Q.E →+ D) : Prop where
  cone : H.cone = Q.cone
  eff (d) : H.eff (bill d)
  move (d) : H.label 0 (-bill d) = Q.relax d

/-- Relief squares for disjoint fees. -/
inductive Squares (bill : Q.E →+ D) : {n : ℕ} → (Fin n → D) → Prop
| mk {δ : Fin 2 → Q.E} (apart : Q.desk.apart (δ 0) (δ 1)) :
    Squares bill (fun i => bill (δ i))

variable {F : Face}

/-- Unary bill map. -/
def bill (Q : Counter S F) : Q.E →+ Q.Yaw :=
  Q.costs.E.subtype.toAddMonoidHom

theorem accord (Q : Counter S F) :
    Q.Accord Q.ledger.heading Q.bill where
  cone := rfl
  eff d := d.property
  move d := Q.label_relax d

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
