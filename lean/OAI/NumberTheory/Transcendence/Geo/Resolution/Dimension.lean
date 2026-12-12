module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-! # Dimension of a resolution model
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Resolution.Model

variable {k : Type} [Field k] {U : Scheme} {u : U ⟶ Sp k} (M : Resolution.Model u)

lemma rdim_eq {d : ℕ} (h : ∀ x, u.rdim x = d) (y : M.Y) : M.π.rdim y = d := by
  refine M.dense.induction_on y
    (isClosed_eq M.π.isLocallyConstant_rdim.continuous continuous_const) (fun x => ?_)
  have hx : (M.j ≫ M.π).rdim x = d := by rw [M.over,h]
  rwa [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add] at hx
end OAI.NumberTheory.Transcendence.Resolution.Model
