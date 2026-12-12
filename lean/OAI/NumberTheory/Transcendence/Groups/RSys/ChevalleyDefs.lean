module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MatrixApprox

/-- Chevalley theorem on the line stabilizer. -/
class Chevalley : Prop where
  line {n : Type} [DecidableEq n] [Fintype n]
    (K : Type) [Field K] [Algebra K ℂ] (G : Subgroup (GL n ℂ)) :
    ZClosed (SetLike.coe G) → DefinedOver K (SetLike.coe G) →
    ∃ (e : TensorExpr) (v : e.idx n → ℂ),
      IsRationalPoint K v ∧ v ≠ 0 ∧
      ∀ g, g ∈ G ↔ (e.eval g).val *ᵥ v ∈ ℂ ∙ v
  powers {n : Type} [DecidableEq n] [Fintype n]
    (K : Type) [Field K] [Algebra K ℂ] (G : Subgroup (GL n ℂ)) :
    ZClosed (SetLike.coe G) → DefinedOver K (SetLike.coe G) →
    ∃ (ι : FI) (d : ι → ℕ) (v : ∀ i, (Fin (d i) → n) → K),
      v ≠ 0 ∧ ∀ g, g ∈ G ↔
        ∃ a : ℂ, ∀ i, piKronecker (fun _ : Fin (d i) => g.val) *ᵥ (algebraMap K ℂ ∘ v i)
          = a • (algebraMap K ℂ ∘ v i)
  homogeneous {n : Type} [DecidableEq n] [Fintype n]
    (K : Type) [Field K] [Algebra K ℂ] (G : Subgroup (GL n ℂ)) :
    ZClosed (SetLike.coe G) → DefinedOver K (SetLike.coe G) →
    (∀ t : ℂˣ, t • (1 : GL n ℂ) ∈ G) →
    ∃ (ι : FI) (d : ℕ) (v : ι → (Fin d → n) → K),
      v ≠ 0 ∧ ∀ g, g ∈ G ↔
        ∃ a : ℂ, ∀ i, piKronecker (fun _ : Fin d => g.val) *ᵥ (algebraMap K ℂ ∘ v i)
          = a • (algebraMap K ℂ ∘ v i)
  transpose {n : Type} [DecidableEq n] [Fintype n]
    (K : Type) [Field K] [Algebra K ℂ] (G : Subgroup (GL n ℂ)) :
    ZClosed (SetLike.coe G) → DefinedOver K (SetLike.coe G) →
    ∃ (ι : FI) (d : ι → ℕ) (v : ∀ i, (Fin (d i) → n) → K),
      v ≠ 0 ∧ ∀ g, g ∈ G ↔
        ∃ a : ℂ, ∀ i, piKronecker (fun _ : Fin (d i) => g.valᵀ) *ᵥ (algebraMap K ℂ ∘ v i)
          = a • (algebraMap K ℂ ∘ v i)

end OAI.NumberTheory.Transcendence.Groups
