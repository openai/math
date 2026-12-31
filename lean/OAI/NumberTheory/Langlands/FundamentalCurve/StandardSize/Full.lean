module

public import OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize.Game
public import OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize.Span
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack

/-!
# Strict inventory bound for game and standard span
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize

open Cardinal Standard

/-- Simultaneous bound over all game levels and contexts and standard span retained
stages (even arbitrary middle and right data of these types). Color and finite-word
ring element counts use `Inventory`; see `realize_compare`. -/
theorem combined
    {B : Base} [B.Valid] [B.R.NeutralTensor]
    (T : Tower B) [SecondCountableTopology T.K] [T.Valid]
    {G G' : Ground} {A : Arena G} {A' : Arena G'}
    (D : SpanData A B.model)
    (D' : StageData (Tower.Evaluations B) A' B.model) :
    (sum fun L : T.Level => sum fun c => #(Inventory (L.gameStage c))) +
      (sum fun S => #(Inventory (D.stage S))) +
      (sum fun S => #(Inventory (D'.stage S))) ≤ B.capacity := by
  have := HaveSupply.proved
  have h := capacity_large B
  exact add_le_of_le h (add_le_of_le h (game_budget T) (mid_budget D))
    (standard_budget T D')
