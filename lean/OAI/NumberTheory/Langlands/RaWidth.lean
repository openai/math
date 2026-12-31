module

public import OAI.NumberTheory.Langlands.BiproductWidth
public import OAI.Probability.Langlands.Bipolar

/-!
# Rademacher width and comparison interface
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Probability.Langlands

open scoped BigOperators

def raCharge {S A : Type*} [Fintype A] (x : S → A → ℝ) (b : A → Bool) (s : S) : ℝ :=
  ∑ i, bipolar (b i) * x s i

theorem raCharge_sq {S A : Type*} [Fintype A] [DecidableEq A] (x : S → A → ℝ) (s : S) :
    (𝔼 b, (raCharge x b s)^2) = ∑ i, (x s i)^2 :=
  bipolar_sum_sq Function.injective_id _

def Score.raWidth {C : Ac} [Abel C] [Measured C] [LengthComplete C]
    {S : Type*} [Fintype S] {X : S → C} (F : Score (Sb (bipro X)))
    {A : Type*} [Fintype A] [DecidableEq A] (x : S → A → ℝ) : ℝ :=
  𝔼 b, F.width (raCharge x b)

universe u

class HasRaCompare : Prop where
  compare : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {C : Ac.{u}} [Abel C] [Measured C] [LengthComplete C]
      {S : Type} [Fintype S] {X : S → C}
      (F : Score (Sb (bipro X)))
      {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (x : S → A → ℝ) (y : S → B → ℝ),
    F.InRange (-1) 1 →
    (∀ s, ∑ i, (y s i)^2 ≤ 1) →
    (∀ s t, ∑ i, (x s i - x t i)^2 ≤ ∑ i, (y s i - y t i)^2) →
    ε ≤ F.raWidth x → δ ≤ F.raWidth y

end OAI.NumberTheory.Langlands
