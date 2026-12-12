module

public import OAI.NumberTheory.Transcendence.Torsion.Summand
public import OAI.NumberTheory.Transcendence.Torsion.Realize

/-!
# Integral span of the Galois orbit: certificate format

The integral module in Mumford–Tate paper §E, eq. (E-span), here called
`orbitSpan`. `OrbitIso` asks that this span is always (sandwiched with)
the completion of a rational subspace up to *one* integer multiplier.

`Extract` and `Sandwich` record a relation between representations that will
let us transport this condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E
open Matrix

variable {G n m : Type*} [Group G]
  [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Closed span in profinite coordinates. -/
def orbitSpan (ρ : G →* GL n ZHat) (e : n → ℤ) : Submodule ZHat (n → ZHat) :=
  (Submodule.span ZHat (Set.range (fun g => (ρ g).val *ᵥ (Int.cast ∘ e)))).topologicalClosure

/-- The data of (E-span). The saturated lattice is represented by split
coordinates `W`; see `Summand`. -/
structure OrbitCert (ρ : G →* GL n ZHat) (e : n → ℤ) (W : Summand n) (d : ℕ) : Prop where
  d_pos : 0 < d
  lower : ∀ ⦃x⦄, x ∈ W.over ZHat → d • x ∈ orbitSpan ρ e
  upper : orbitSpan ρ e ≤ W.over ZHat

/-- Isogeny sandwich for every integral vector. -/
def OrbitIso (ρ : G →* GL n ZHat) : Prop :=
  ∀ e : n → ℤ, ∃ W d, OrbitCert ρ e W d

variable (ρ : G →* GL n ZHat) (τ : G →* GL m ZHat)
variable (A : Matrix n m ℚ) (B : Matrix m n ℚ)

/-- Matrices of ρ are obtained from those of τ by fixed rational
pre- and post-processing. E.g., an étale subquotient in rational coordinates. -/
def Extract : Prop :=
  ∀ (g : G) (p : Nat.Primes), (realize ρ p g).val =
    A.map (algebraMap ℚ ℂ) * (realize τ p g).val * B.map (algebraMap ℚ ℂ)

/-- Like `Extract`, also allowing scalar twists. -/
def Sandwich : Prop :=
  ∀ g : G, ∃ u : ZHatˣ, ∀ p : Nat.Primes, (realize ρ p g).val =
    ZHat.std p u • (A.map (algebraMap ℚ ℂ) * (realize τ p g).val * B.map (algebraMap ℚ ℂ))

variable {ρ τ A B} in
lemma Extract.sandwich (h : Extract ρ τ A B) : Sandwich ρ τ A B :=
  fun g => ⟨1, fun p => by rw [Units.val_one, map_one, one_smul]; exact h g p⟩

end OAI.NumberTheory.Transcendence.MumfordTate.E
