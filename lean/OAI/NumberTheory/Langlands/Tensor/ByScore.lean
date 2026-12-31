module

public import OAI.NumberTheory.Langlands.Tensor.Price
public import OAI.Analysis.Langlands.WithBotToEReal
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Notation.Indicator

/-!
# Scored price via sectors of fixed total *score* per leg

Paper VII, `Wv:price:sector`. `ByScore.formula` in
`ByScore.ByScoreProof` identifies this with our usual `Price.score`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.ByScore

open Analysis.Langlands

variable {X K α L : Type} [Field K]

def sector (f : L → α → ℝ) (ι : Type) [Fintype ι] (s : L → ℝ) : Set (ι → α) :=
  {w | ∀ l, ∑ i, f l (w i) = s l}

variable [Finite α] [Fintype L]
  (p : Price X K) (A : Format X α) (v : α → K) (f : L → α → ℝ)

def amount (ι : Type) [Fintype ι] (s : L → ℝ) : WithBot ℝ :=
  p.eval (.pi fun _ : ι => A) ((sector f ι s).indicator (fun w => ∏ i, v (w i)))
  + ↑(∑ l, s l)

def price : EReal :=
  ⨆ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (s : L → ℝ),
    wExtend (WithBot.map (fun x => x / Fintype.card ι) (amount p A v f ι s))

end OAI.NumberTheory.Langlands.Tensor.ByScore
