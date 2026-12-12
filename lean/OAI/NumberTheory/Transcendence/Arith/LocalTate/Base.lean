module

public import OAI.NumberTheory.Transcendence.Arith.Local.Action
public import Mathlib.Topology.Instances.ZMod

/-!
# Residual local Tate pairing (interface)

A modest finite-coefficient result enabling upper bounds for rational
coefficients (see following files).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.LocalTate

open Local

variable {p : ℕ} [Fact p.Prime]

/-- Continuous additive characters to the prime field. -/
def chars (G : Subgroup (GQp p)) : Submodule (ZMod p) (G → ZMod p) where
  carrier := {x | Continuous x ∧ ∀ g h, x (g*h) = x g + x h}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    exact ⟨hx.add hy, fun g j => by simp [h, k, add_add_add_comm]⟩
  smul_mem' := by
    rintro a x ⟨hx,h⟩
    exact ⟨hx.const_smul a, fun g j => by simp [h, mul_add]⟩

structure ResidualPair (G : Subgroup (GQp p)) : Prop where
  finite : FiniteDimensional (ZMod p) (chars G)
  dim : Module.finrank (ZMod p) (chars G) = G.index + 2
  pair : ∃ L : (G → G → ZMod p) →ₗ[ZMod p] ZMod p,
    (∀ (b : G → ZMod p), Continuous b → L (fun g h => b h - b (g*h) + b g) = 0) ∧
    ∀ x ∈ chars G, (∀ y ∈ chars G, L (fun g h => x g * y h) = 0) → x = 0
  lift : ∀ x ∈ chars G, ∃ b : G → ℤ_[p], Continuous b ∧
    (∀ g h, b (g*h) = (cyc p g).val * b h + b g) ∧
    ∀ g, PadicInt.toZMod (b g) = x g

class Residual : Prop where
  atG {p : ℕ} [Fact p.Prime] (G : Subgroup (GQp p)) :
    IsOpen (G : Set (GQp p)) →
    (∀ g ∈ G, PadicInt.toZMod (cyc p g).val = 1) →
    ResidualPair G

end OAI.NumberTheory.Transcendence.Arith.LocalTate
