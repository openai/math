module

public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof.Push
import OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof.LocalOps

/-! # Closure for Scores -/

namespace OAI.NumberTheory.Langlands.Tensor

namespace Price.ScoreProof

variable {X K : Type} [Field K] {p : Price X K} {τ : Tariff K}

theorem assemble (hp : p.Law τ) : p.ScoreLaw τ where
  sector f _ t := sector hp f t
  const := const hp
  bot_iff := bot_iff hp
  mono := mono hp
  pad := pad hp
  prod t u := prod hp t u
  pi := pi hp
  direct s hs A hA := direct hp s hs A hA
  sum_le := sum_le hp
  diag s hs t := diag hp s hs t
  entry_le := entry_le hp
  mask_le := mask_le hp
  face_le t := face_le hp t
  site_scale x t d := site_scale hp x t d
  scalar_mul := scalar_mul hp
  convex t := convex hp t
  move := move hp
  contract hz := contract hp hz
  sep hz := sep hp hz
  push_le hz := push_le hp hz
  matrix_le hz := matrix_le hp hz

end Price.ScoreProof

public theorem scoreAPI : ScoreAPI := ⟨Price.ScoreProof.assemble⟩

end OAI.NumberTheory.Langlands.Tensor
