module

public import OAI.NumberTheory.Transcendence.Exponential.CharObstruction
public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness

/-!
# Ruling out witnesses suffices

This is our internal interface for the character obstruction proof in P4.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement

open Matrix Groups Arith

/-- No algebraic displacement witness can occur over `P`. Here the
matrix and extra blocks of `x` are `M*P` (with `P` viewed in the sequence
field) and `z`, respectively. -/
def Cancels {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (GL ι ℂ)) (P : GL ι ℂ) : Prop :=
  ∀ (σ : Scale) (M : GL ι ℂ), (∀ i j, M i j ∈ σ.S) →
  ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ j, z j ∈ σ.S) →
  ∀ (β : qbar) (a : ℂ), a ∈ σ.S →
  ∀ (x : Coord ι ν → ℂ) (y : ℂ),
    x = glueCoords (M.val * P.val.map σ.ι) z →
    y = a * σ.ι (Complex.exp β) →
    Witness G x y → False

def CancelToChar : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Subgroup (GL ι ℂ)) (P : GL ι ℂ),
    ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
    DefinedOver qbar (G : Set (GL ι ℂ)) →
    Cancels G P → TorsorCharObstruction G P

end OAI.NumberTheory.Transcendence.Exponential.Displacement
