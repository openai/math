module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.Flow

/-!
# Local assembly step on gears
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch

open _root_.CategoryTheory AG Wall Polynomial

variable {R : Roster} {S : Shape R}

structure Compatible (b : Branch R.toGround) (T : Trait S) (N : Precision S)
    (T' : Trait S) (N' : Precision S) : Prop where
  tags (i) : Precision.power X (b.prec N i) ∣ T'.q i - (b.trait T).q i
  prec (i) : Precision.power (X : R.k[X]) (b.prec N i) ∣ Precision.power X (N' i)

def Pour (S : Shape R) : Prop :=
  ∀ (b : Branch R.toGround) {T T' : Trait S} {N N'} {O : Layer S} {X : Model O T},
    b.Compatible T N T' N' → X.Nice → X.Loose N →
    ∀ D : VDivR X.param, ∃ (Y : Model O T') (E : VDivR Y.param) (d : Trickle b O),
      Y.Nice ∧ Y.Loose N' ∧ Flows d D E

end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch
