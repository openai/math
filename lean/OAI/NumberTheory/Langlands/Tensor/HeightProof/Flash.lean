module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Defs

/-! 
# A local opportunity

At a neighborhood U on the boundary spectrum, at arbitrarily
small tradeoff, there is a resource giving an apparent arbitrage
(high modular price, low structural menu cost); away from the
neighborhood still a uniform upper bound.
 -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

@[expose] section

noncomputable def upper {I : Type} (U : Set I) (h b : ℝ) (p : I) : ℝ :=
  if p ∈ U then h - 30 else b

def Flash {X K : Type} [Finite X] [Nonempty X] [Field K] [NumberField K]
    (S : Stage K) {w : ℝ} (U : Set (spectrum X K w)) (h b : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (M : ℕ) (Z : Type) (_ : Finite Z) (_ : Nonempty Z) (j : X → Z)
      (R : Test Z K) (σ : spectrum X K w → Price Z K) (l : ℝ),
      0 < M ∧ R ≠ 0 ∧ 0 < l ∧ l ≤ δ ∧
      (∀ q : Price Z K, q.Law .trivial → q.Respects Modular →
        ∀ mem : q.along j ∈ spectrum X K w, ⟨_,mem⟩ ∈ U →
          M * (h-1) ≤ value q R) ∧
      (∀ p, (σ p).Law .trivial ∧ (σ p).along j = p.1) ∧
      Menu S σ l R (fun p => M * upper U h b p)

end
end OAI.NumberTheory.Langlands.Tensor.HeightProof
