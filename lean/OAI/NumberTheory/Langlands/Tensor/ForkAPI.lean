module

public import OAI.NumberTheory.Langlands.Tensor.Sheet.Fork
public import OAI.NumberTheory.Langlands.Tensor.Price.Eval
public import OAI.NumberTheory.Langlands.Tensor.ESoft
public import OAI.NumberTheory.Langlands.Tensor.Law

/-! # Switch inequalities -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K : Type} [Field K]

namespace Price

/-- Exponentiated joint price at width `W`. -/
def joint {A B : Type} (p : Price X K) (W : ℝ) (f : A → B → K)
    (x : Sheet X A) (y : Sheet X B) : ENNReal :=
  EReal.exp (p.cost (x.zipWith y f) / W)

/-- Two-by-two price inequalities. -/
structure ForkLaw (p : Price X K) (τ : Tariff K) : Prop where
  left : ∀ {s v : Finset X}, s.Nonempty → s ⊆ v →
    ∀ {A B} {x x' : Sheet X A} {y : Sheet X B},
    x.support ⊆ s → x'.support ⊆ s → y.support ⊆ v →
    ∀ {W}, W = p.width τ v → 0 < W → ∀ f,
    p.joint W f (.fork s x x') y ≤ p.joint W f x y + p.joint W f x' y
  right : ∀ {s v : Finset X}, s.Nonempty → s ⊆ v →
    ∀ {A B} {x : Sheet X A} {y y' : Sheet X B},
    x.support ⊆ v → y.support ⊆ s → y'.support ⊆ s →
    ∀ {W}, W = p.width τ v → 0 < W → ∀ f,
    p.joint W f x (.fork s y y') ≤ p.joint W f x y + p.joint W f x y'
  switch : ∀ [DecidableEq X] {s t : Finset X}, s.Nonempty → t.Nonempty →
    ∀ {A B} {x x' : Sheet X A} {y y' : Sheet X B},
    x.support ⊆ s → x'.support ⊆ s → y.support ⊆ t → y'.support ⊆ t →
    ∀ {W}, W = p.width τ (s ∪ t) → 0 < W → ∀ f,
    p.joint W f x y + p.joint W f x' y' ≤
      p.joint W f (.fork s x x') (.fork t y y') + p.joint W f x y'

end Price

class ForkAPI : Prop where
  fork : ∀ {X K} [Field K] {p : Price X K} {τ}, p.Law τ → τ.side = 0 → p.ForkLaw τ

alias Price.Law.fork := ForkAPI.fork

end OAI.NumberTheory.Langlands.Tensor
