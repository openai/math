module

public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.IsCharge

/-!
# The single-score tilt — statement
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits

variable {C : TriCat.{0}}

/-- Cut in a window adjusted to a score. -/
structure ScoreCut (P : Price C) (S : C → ℝ) (a b : ℝ) where
  High : C → Prop
  Low : C → Prop
  high_in {X} : P.High b X → High X
  high_out {X} : High X → P.High a X
  low_in {X} : P.Low a X → Low X
  low_out {X} : Low X → P.Low b X
  orth {X Y} : High X → Low Y → ∀ f : X ⟶ Y, f = 0
  cut (X : C) : ∃ A B, High A ∧ Low B ∧ C.ext A X B
  pos {X} : High X → P.Low b X → ¬ IsZero X → 0 < S X
  nonpos {X} : Low X → P.High a X → S X ≤ 0

class ScoreAPI : Prop where
  exists_cut {C : TriCat.{0}} {P : Price C} {S : C → ℝ} {a b : ℝ} :
    P.Complete → IsCharge S → (∃ K : ℝ, ∀ X, |S X| ≤ K * P.mass X) →
    a ≤ b → b < a + 1 → (∀ X, P.Ioc b (a+1) X → 0 ≤ S X) →
    Nonempty (ScoreCut P S a b)

end OAI.NumberTheory.Langlands.Price
