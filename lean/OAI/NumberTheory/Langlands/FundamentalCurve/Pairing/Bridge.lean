module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Folio

/-! # Transport by a map of displays with a bridge on the ordinary charts -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms

variable {k : Type} [Field k] [Points k] {n n' : ℕ} {K K' : Kit k}
variable {D D' : Display k}

section

variable (X : D.Test) (F : Panel K (K.ord n) X.base.unop) (m : Metering K)
variable (X' : D'.Test) (F' : Panel K' (K'.ord n') X'.base.unop) (m' : Metering K')
variable (A : DisplayMap D' D) (u : Route K K' n n')

/-- Availability of a bridge on ordinary charts. -/
def Bridge : Prop :=
  ∃ f : A.obj X' ⟶ X, F.Carries F' m m' u (baseMap f).unop

end

theorem bridge_id (A : DisplayMap D' D) (X : D'.Test) (F : Panel K (K.ord n) X.base.unop) (m) :
    Bridge (A.obj X) F m X F m A (K.route (𝟙 _)) :=
  ⟨𝟙 _, by rw [baseMap_id]; exact F.carries_id m⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
