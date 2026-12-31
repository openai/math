module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires

/-! Packing requirement used in binary closure under limits. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

class AmpPack (W : Wires A k) : Prop where
  amp_pack (V : ℕ → W.C) (h : ∀ i, 0 < W.size (V i)) :
    ∃ T, 0 < W.size T ∧ ∀ i, ∃ Z, 0 < W.size Z ∧ ∃ e : IsoA (V i ⊗ₒ Z) T, W.score.Clear e.hom

export AmpPack (amp_pack)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires
