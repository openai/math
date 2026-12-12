module

public import OAI.NumberTheory.Transcendence.Exponential.R2.PathSpec
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Defs


@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential.R2

open Matrix Groups Curves Drive

variable {K : IntermediateField ℚ ℂ} [NumberField K] {S : Set Nat.Primes}

def Letter : RSys.Pred qbar (↥S × ↥(GK K)) :=
  fun ι _ _ X =>
    PathLetter K S X ∨
    ∃ (P : Peak K ι) (W : Vertex K ι), P.IsLetter W ∧ W.sys S = X

abbrev Expression : RSys.Pred qbar (↥S × ↥(GK K)) :=
  RSys.Pred.Generate Letter

def Archimedean : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (S : Set Nat.Primes)
    {ι : Type} [DecidableEq ι] [Fintype ι] (X : RSys qbar (↥S × ↥(GK K)) ι),
    Expression X →
    Qualitative X ∧ Quantitative X

end OAI.NumberTheory.Transcendence.Exponential.R2
