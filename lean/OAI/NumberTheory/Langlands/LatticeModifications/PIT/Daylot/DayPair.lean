module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fan

/-! # Day plus full-palette stencil -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Daylot

open Supply

/-- Extend on the right by palette coordinates. -/
@[instance_reducible]
def pair {σ : Type} (D : Daylot σ) (F : Face) (s : ℕ → ℕ) : Daylot (σ ⊕ F) :=
  ⟨Sum.elim D.ray F.rays, Sum.elim D.degree (F.degrees s)⟩

variable {σ : Type} {D : Daylot σ} {F : Face} {s : ℕ → ℕ}

theorem Ok.pair (h : D.Ok F s) : (D.pair F s).Ok F s where
  sun
    | .inl i => h.sun i
    | .inr i => F.sun_rays i
  height
    | .inl i => h.height i
    | .inr i => F.degrees_eq s i
