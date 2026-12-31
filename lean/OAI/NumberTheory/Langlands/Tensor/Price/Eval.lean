module

public import OAI.NumberTheory.Langlands.Tensor.Sheet.Basic
public import OAI.NumberTheory.Langlands.Tensor.Price.ScoresDef
public import OAI.Analysis.Langlands.WithBotToEReal

/-! # Evaluation on countable sheets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor

namespace Price

open Analysis.Langlands

variable {X K α : Type} [Field K]

/-- Price as supremum over finite boxes, in an explicit format. -/
def total (p : Price X K) (s : SFormat X α) (v : α → K) : EReal :=
  ⨆ (b : Finset α) (_ : s.fmt.IsBox ↑b),
    wExtend (p.score (s.fmt.pull (Function.Embedding.subtype (· ∈ b)))
      (fun i => v i) (fun i => s.score i))

/-- Price of a countable sheet. We do not require finiteness. -/
def cost (p : Price X K) (x : Sheet X K) : EReal :=
  p.total x.shape x.val

end Price
end OAI.NumberTheory.Langlands.Tensor
