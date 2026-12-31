module

public import OAI.NumberTheory.Langlands.Fock.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Book
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Reed

/-! # Reading a cube corner in the auditorium -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Fock
open scoped Ac
open Fock Recording Obstruction

variable {C M E : Ac.{0}} [Abel C] [Abel M] [Abel E] [Tensor C]
variable {A : Auditorium C M} {b : Reed E}
variable {I L : Type} [Fintype I]


/-- From raw to any corner ξ. -/
structure Facet (A : Auditorium C M) (b : Reed E) (I : Type) where
  roll : (I → Bool) → AF E M
  exact (ξ) : (roll ξ).Exact
  rank (ξ X) : A.m (roll ξ X) = b.r X
  scales (ξ) : b.toBelt.Scales A.b (roll ξ) 1

namespace Facet

/-- Signed scaled raw reading extends, with movements jointly
small. We allow both signs (users request positive response). -/
def Tilts (f : Facet A b I) (d : E → ℝ) (c δ : ℝ) : Prop :=
  ∀ s : ℝ, |s| = 1 → ∃ z : I → M → ℝ,
    (∀ i, Functional A.w A.r (z i)) ∧
    (∀ Y, (∑ i, |z i Y|) ≤ A.b.mass Y / 2 ∧ ∀ i, |z i Y| ≤ δ * (A.b.mass Y / 2)) ∧
    ∀ ξ X, (∑ i, corner ξ i * z i (f.roll ξ X)) = s * d X / c

variable {T : E}

structure Pair (f : Facet A b I) (T : E) where
  left : (I → Bool) → C
  right : M
  u ξ : IsoA (f.roll ξ T) (A.w.act (left ξ) right)


@[instance_reducible]
def Pair.reader {f : Facet A b I} (g : f.Pair T) (P : Layers T L) : Reader A.w I L where
  left := g.left
  right := g.right
  page ξ := (P.map (f.roll ξ)).move (g.u ξ)

end Facet
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
