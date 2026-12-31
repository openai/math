module

public import OAI.NumberTheory.Langlands.Tensor.Price
public import OAI.NumberTheory.Langlands.Tensor.Tariff

/-! # Laws for a tensor price -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α β γ : Type} [Field K]

/-- Apply a finite matrix to the first component of a pair, leaving a
spectator component unchanged. -/
def act (M : Matrix β α K) (t : α × γ → K) (k : β × γ) : K :=
  ∑ᶠ a, M k.1 a * t (a, k.2)

namespace Price

/-- Uniform increase bound for an operation (allowing arbitrary spectator legs).
For sparse input formats we consider inputs supported in the specified indices.
For full formats, this is the uniform increase test of I Definition 28.1.4. -/
def CostLE (p : Price X K) [Finite α] [Finite β] (A : Format X α) (B : Format X β)
    (M : Matrix β α K) (c : WithBot ℝ) : Prop :=
  ∀ ⦃γ⦄ [Finite γ] (C : Format X γ) (t : α × γ → K),
    p.eval (B.prod C) (act M t) ≤ p.eval (A.prod C) t + c

open Classical in
/-- Width read off from the price of a shared binary index,
minus any archimedean contribution. -/
def width (p : Price X K) (τ : Tariff K) (s : Finset X) : ℝ :=
  if hs : s.Nonempty then
    (p.eval (Format.diag s hs) (fun _ : Bool => (1 : K))).unbotD 0 / Real.log 2 - τ.side
  else 0

open Classical in
/-- Width between two sites. -/
def gap (p : Price X K) (τ : Tariff K) (x y : X) : ℝ := p.width τ {x, y}

/-- Local maps at a site incur at most the matrix charge. -/
structure MatrixLaw (p : Price X K) (τ : Tariff K) : Prop where
  matrix : ∀ {α β} [Finite α] [Finite β] (x : X) (M : Matrix β α K),
    p.CostLE (.single x) (.single x) M (τ.op M)

/-- The rules not including movement or nonnegativity of width. -/
structure WeakLaw (p : Price X K) (τ : Tariff K) : Prop extends MatrixLaw p τ where
  bot_iff : ∀ {α} [Finite α] {A : Format X α} {t : α → K},
    p.eval A t = ⊥ ↔ t = 0
  prod : ∀ {α β} [Finite α] [Finite β] (A : Format X α) (B : Format X β)
    (t : α → K) (u : β → K),
    p.eval (A.prod B) (fun i => t i.1 * u i.2) = p.eval A t + p.eval B u
  scalar (x : K) :
    p.eval .triv (fun _ : Unit => x) = τ.charge x
  single : ∀ {α} [Finite α] (x : X) (t : α → K),
    p.eval (.single x) t = τ.vec t
  direct : ∀ {ι} {α : ι → Type} [Finite ι] [∀ i, Finite (α i)]
    (s : Finset X) (hs : s.Nonempty) (A : ∀ i, Format X (α i))
    (hA : ∀ i, (A i).On s) (t : ∀ i, α i → K),
    p.eval (Format.direct s hs A hA) (fun z => t z.1 z.2) =
      soft (p.width τ s + τ.side) (fun i => p.eval (A i) (t i))
  sum_le : ∀ {ι α : Type} [Finite ι] [Finite α] (s : Finset X) (_ : s.Nonempty)
    {A : Format X α} (_ : A.On s) (t : ι → α → K),
    p.eval A (fun a => ∑ᶠ i, t i a) ≤
      soft (p.width τ s + (s.card + 1) * τ.side) (fun i => p.eval A (t i))

/-- Common rules for tensor functionals. No geometry on the sites is
presupposed here. We include some consequent but frequently used rules. -/
structure Law (p : Price X K) (τ : Tariff K) : Prop extends WeakLaw p τ where
  width_nonneg : ∀ s, 0 ≤ p.width τ s
  move : ∀ {α β} [Finite α] [Finite β] (x y : X) (B : Format X β)
    (t : α × β → K),
    p.eval ((Format.single y).prod B) t ≤
      p.eval ((Format.single x).prod B) t +
        ↑(p.gap τ x y * Real.log (Nat.card α))

end Price
end OAI.NumberTheory.Langlands.Tensor
