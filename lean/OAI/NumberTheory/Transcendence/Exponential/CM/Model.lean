module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Spec
public import OAI.NumberTheory.Transcendence.Exponential.CM.Data

/-! # Theta CM models with simultaneous periods

Interface for Fermat applications. We choose periods v(x) simultaneously
for x in a CM type. After suitable algebraic coordinates on Lie,
v is itself a lattice vector and so are its transforms by powers of
a prescribed root of unity in the CM field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential
open NumberField Siegel

class CMModel : Prop where
  realizes {E : Type} [Field E] [NumberField E] [IsCMField E]
    (p : CMType E) [DecidableEq p] (z : E) (hz : IsOfFinOrder z) :
    ∃ (g : ℕ) (τ : Mat g) (M : Theta.Model τ cmPt)
      (D : CMData E) (j : (p → ℂ) ≃ₗ[ℂ] M.A.Lie cmPt) (v : p → ℂ),
      D.A = M.A ∧ D.HasType p ∧
      (∀ x : p, D.Eigenperiod x.val (v x)) ∧
      (∀ x : p, ∃ w : M.A.ratLie, M.A.extend cmPt w = j (Pi.single x 1)) ∧
      (∀ k : ℕ, j (fun x => (x.val z) ^ k * v x) ∈ M.A.lattice cmPt)

end OAI.NumberTheory.Transcendence.Exponential
