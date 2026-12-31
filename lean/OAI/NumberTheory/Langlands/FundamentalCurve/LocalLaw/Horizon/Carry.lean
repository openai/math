module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Spin
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Packet

/-!
# Transport condition for one row
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open scoped RealInnerProductSpace Analysis.Langlands.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [Group A] [TopologicalSpace A]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- A matrix row carries a second-order angular equation for the
restriction representation. -/
def Carries (J : Wheel A V) (ρ : A →* Box n) (d : ℝ) (T : Box n) : Prop :=
  ∃ D, Spins ρ D ∧ ∀ v a,
    T * ρ a * pulse J D v = (-(d*(d+1)) * ‖v‖^2) • (T * ρ a)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
