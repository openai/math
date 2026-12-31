module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires

/-! # Abundance of wires -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

class Interchange (W : Wires A k) : Prop where
  exists_size {r : ℝ} : 0 ≤ r → ∃ X, W.size X = r
  compare_size {X Y} : W.size X ≤ W.size Y →
    ∃ (S : W.C) (i : Mor (X ⊗ₒ S) (Y ⊗ₒ S)) (p : Mor (Y ⊗ₒ S) (X ⊗ₒ S)),
      0 < W.size S ∧ W.score.Clear i ∧ W.score.Clear p ∧ i ≫ₐ p = aid _

export Interchange (exists_size compare_size)

