module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Adic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Format
public import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Lattice

/-!
# Reconstructing an orbit span

Paper 3: prop:reconstruct-span.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction

open External Marked

variable {K : IntermediateField ℚ ℂ}

/-- A ℤ-basis of L(e). -/
def IsOrbitBasis {n : Type} [DecidableEq n] [Fintype n] (Y : MumfordTate.Sys K n)
    (e : n → ℤ) {d : ℕ} (B : Fin d → n → ℤ) : Prop :=
  LinearIndependent ℤ B ∧
    Submodule.span ℤ (Set.range B) = Orbit.satOrbit (adicHom Y) e

def Output.orbit {r : ℕ} (Y : MumfordTate.Sys K (Fin r)) (e : Fin r → ℤ) : Token :=
  GIVE (d : ℕ) (B : Fin d → Fin r → ℤ), requiring (IsOrbitBasis Y e B) <|
    unary d ⊞ₜ array (fun i => array fun j => integer (B i j))

/-- Compute the saturated orbit lattice, given also the binary-encoded e. -/
def ReconstructSpan : Prop :=
  ∀ F : Format, ∃ f : Solver,
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
      (θ : ℂ), primitive K θ →
    ∀ (p : F.Input K) (e),
      f.does (root θ ⊞ₜ p.token θ ⊞ₜ array fun i => integer (e i))
        (Output.orbit p.sys e)

end OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction
