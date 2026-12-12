module

public import OAI.NumberTheory.Transcendence.Exponential.Probe.Valid
public import OAI.NumberTheory.Transcendence.Exponential.Braid.Spec

/-!
# Interface for readout

A two-gate arithmetic circuit which behaves like a pair of
Vandermonde phase oracles at the reference embedding cannot exhibit
the clean savings on the other side of the argument.

This is the interface with the construction of the gate approximations.
The proof will construct a readout at the reference place and appeal
to the obstruction in `Braid`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Readout

open Probe MatrixApprox
open Arith

/-- Coordinates on state space at the reference embedding:
one digit for each probe and an arbitrary extra index. -/
abbrev Slots (B : Board) (Aux : Type) :=
  (B.Ia → ZMod B.n) × (B.Ib → ZMod B.n) × Aux

section

variable (B : Board) (a : ZMod B.n → ℂ) (D : ℝ) {S : Type} [Fintype S]

/-- In compatible gauges, the raw gates are near the diagonal phase
gates, allowing also rank errors. -/
def Reference (ga : B.RailA → Matrix S S ℂ) (gb : B.RailB → Matrix S S ℂ) : Prop :=
  let r := (B.s : ℝ)^(-2000000 : ℤ) * Nat.card S
  let h := -(D ^ (0.9 : ℝ))
  ∃ (Aux : Type) (_ : Fintype Aux) (_ : DecidableEq Aux)
      (g₀ g₁ g₂ : Coord (Slots B Aux) S ℂ),
    (∀ x, Near r h (g₁.change g₀ (ga x))
      (Matrix.diagonal (fun i => ∏ j, a (i.1 j) ^ (x j).val))) ∧
    (∀ y, Near r h (g₂.change g₁ (gb y))
      (Matrix.diagonal (fun i => ∏ j, a (i.2.1 j) ^ (y j).val)))

def Save (ga : B.RailA → Matrix S S ℂ) (gb : B.RailB → Matrix S S ℂ) : Prop :=
  (∀ x, MatSmall ((B.s : ℝ)^200 * D) (ga x)) ∧
  (∀ y, MatSmall ((B.s : ℝ)^200 * D) (gb y)) ∧
  Braid.CleanNear B.s B.n B.payloadA B.N
    ((B.s : ℝ)^(-2000000 : ℤ) * Nat.card S) (-((B.s : ℝ)^2000000 * D)) ga gb

end

open Filter

def NoApprox : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ B : Board, B.s = s → B.Valid →
    ∀ a : ZMod B.n → ℂ, Function.Injective a → (∀ z, ‖a z‖ = 1) →
    ∀ᶠ D : ℝ in atTop, ∀ (S : Type) [Fintype S] [Nonempty S],
      logCard S ≤ D ^ (0.0001 : ℝ) →
      ∀ (A : B.RailA → Matrix S S qbar) (C : B.RailB → Matrix S S qbar),
      affineHeight (fun i : B.RailA × S × S => A i.1 i.2.1 i.2.2) ≤ (B.s : ℝ)^100 * D →
      affineHeight (fun i : B.RailB × S × S => C i.1 i.2.1 i.2.2) ≤ (B.s : ℝ)^100 * D →
      Reference B a D (fun x => (A x).map (↑)) (fun y => (C y).map (↑)) →
      ¬ Often (1 / B.s) (fun σ => Save B D
        (fun x => (A x).map (fun z => (σ z : ℂ))) (fun y => (C y).map (fun z => (σ z : ℂ))))

end OAI.NumberTheory.Transcendence.Exponential.Readout
