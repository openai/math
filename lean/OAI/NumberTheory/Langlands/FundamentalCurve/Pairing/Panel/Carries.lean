module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel

/-! # Metered movement along a route -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel

open CategoryTheory Forms

variable {k : Type} [Field k] [Points k] {K L : Kit k}
variable {n n' : ℕ} {b : Bunch K.G.Z n} {c : Bunch L.G.Z n'}
  {B C : CommAlgCat.{0} k}

/-- A route is realized on a panel map. -/
def Carries (F : Panel K b B) (G : Panel L c C)
    (m : Metering K) (m' : Metering L)
    (u : Route K L n n') (g : B ⟶ C) : Prop :=
  ∃ r, F.Maps G r g ∧ r.Metered m m' ∧ r.toRoute = u

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
