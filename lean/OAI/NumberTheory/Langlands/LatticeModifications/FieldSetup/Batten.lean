module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Input

/-!
# Main exposures in piecewise integral bases

At absolute times within a single period. Although bases may be independent
between components and between intervals, each *single* component extends
to a globally Galois-stable set of lines by using that same integral basis
on every other embedding. Intended to include the center stencils at
creation time in the main representation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix

variable {F : Type} [Field F] [NumberField F]

structure Batten (S : FieldSetup F) where
  Λ : Period S.Main
  lo : ℝ
  hi : ℝ
  basis : ℝ → S.Rows ℤ × S.Rows ℤ
  power : ℝ → S.Main → ℕ

namespace Batten

variable {S : FieldSetup F} (b : S.Batten) {p : Nat.Primes} (l : S.Scope p)

def Step : Prop :=
  StepOn b.basis (Set.Ioc b.lo b.hi) ∧ StepOn b.power (Set.Ioc b.lo b.hi)

def frame (u : ℝ) : Fr p S.Main :=
  if u ∈ Set.Ioc b.lo b.hi then
    l.Bf⁻¹ * GeneralLinearGroup.map (Int.castRingHom _) (S.splitW (b.basis u)) *
      gdiag (fun i => (Coil.beta p).z ^ b.power u i)
  else 1

def traj : Traj p S.Main where
  Λ := b.Λ
  M u :=
    let k := after p b.lo u
    Coil.twist p k (b.frame l (u + k * Digit.logP p))

structure Reads (x : Traj p S.Main) : Prop where
  span : b.hi ≤ b.lo + Digit.logP p
  integral : Period.lat (b.Λ.fin p) = Period.lat 1
  full : (b.traj l).Fully x 1

end Batten

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

