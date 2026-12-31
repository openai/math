module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Last
public import OAI.NumberTheory.Langlands.TensorMeasured

/-! # Listening by PP projections -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

variable {D : Ac.{0}} [Tensor D]
variable {K J : Type}
variable {B : D} {M : Layout B} {X : K → D}

/-- Sensor acting on an input wire. -/
def tap (M : Layout B) {X Y : D} (l : M.Λ → Mor X Y) : Mor (X ⊗ₒ B) (Y ⊗ₒ M.D) :=
  ∑ i, l i ⊗ₐ (M.r ≫ₐ M.e i)

abbrev Beats (B : D) (X : K → D) (U : D) := ∀ i, Mor U (X i ⊗ₒ B)
abbrev Test (B : D) (X : K → D) := (U : D) → Beats B X U → ℝ

/-- Layout shared, but left wires specific. -/
structure Circuit (M : Layout B) (X : K → D) where
  Y : D
  inp (i : K) : M.Λ → Mor (X i) Y
  S : Type
  [fin : Fintype S]
  Z : S → D
  aux (i : S) : M.Λ → Mor (Z i) Y

attribute [instance] Circuit.fin

namespace Circuit

variable [Abel D] [Measured D] [Fintype K]

def loss (c : Circuit M X) {U} (x : Beats B X U) (z : Beats B c.Z U) : ℝ :=
  (len D).rk ((∑ i, x i ≫ₐ tap M (c.inp i)) + ∑ i, z i ≫ₐ tap M (c.aux i))


def Heard (M : Layout B) (f : Test B X) (p ε : ℝ) : Prop :=
  ∃ c : Circuit M X, len D c.Y ≤ p ∧ (∑ i, len D (c.Z i)) ≤ p ∧
    (∀ U x z, f U x ≤ c.loss x z + ε) ∧
    (∀ U x, ∃ z, c.loss x z ≤ f U x + ε)

end Circuit

/-- Bundle extra beats to extend a test.
Use with a test on a sum-indexed family.
-/
def Beats.both {U} {Z : K ⊕ J → D}
    (x : Beats B (fun i => Z (.inl i)) U)
    (y : Beats B (fun i => Z (.inr i)) U) : Beats B Z U :=
  fun | .inl i => x i | .inr i => y i

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
