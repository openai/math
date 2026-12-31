module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.Classification
public import OAI.NumberTheory.Langlands.WireSys.Screen.ScreenAct

/-!
# Classification including intervals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


universe u

variable {C : Ac.{u}} [Tensor C] {R S : WireSys C} {X : C}

variable {K : Type} [Group K] [TopologicalSpace K]

/-- Classification on wires and also on all intervals. -/
structure RightAct.IntervalClassification (a : S.RightAct K) (e : R.Emb S) : Prop
    extends a.Classification e where
  intervals (N : Screen e) :
    ∃ b, N.Moves a b ∧ b.Classification N.rise

end OAI.NumberTheory.Langlands.WireSys
