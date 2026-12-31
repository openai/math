module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Price
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI

/-! # Elliptic height for metered readings -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading

open CategoryTheory Forms

variable {k L B : Type} [Field k] [Ring L] [Algebra k L] [CommRing B] [Algebra k B]

/-- Bundled local coefficient ring. -/
abbrev localAlg (r : Reading k L B) := CommAlgCat.of k r.Local

/-- Map to the bundled local coefficient ring. -/
abbrev toLocal (r : Reading k L B) : CommAlgCat.of k B ⟶ r.localAlg :=
  CommAlgCat.ofHom r.inc

variable [Points k]

/-- Elliptic height for a reading, via the price on local coefficients. -/
def q (r : Reading k L B) (m : Meter k L) : RatPSD (Phi (CommAlgCat.of k B)) :=
  (Trop.Price.q (R := r.localAlg) (r.localize.price m)).comp (Phi.map r.toLocal)

instance (r : Reading k L B) (m : Meter k L) : (r.q m).TurnInvariant :=
  RatPSD.turnInvariant_comp _ _ (Phi.map_i r.toLocal)

lemma q_i (r : Reading k L B) (m : Meter k L) (p) :
    r.q m (Phi.i p) = r.q m p :=
  RatPSD.eval_turn _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Reading
