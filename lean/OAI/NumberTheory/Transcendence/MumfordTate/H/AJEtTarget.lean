module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJCycleTarget
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJEtRecipe
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJGeomBETZ

/-!
# Étale Abel–Jacobi map

Using continuous cocycles with torsion-free coefficients; see
`EtRecipe` / `Space` / `H1` for the spaces and actions. In particular
`geometricEt` uses the usual identification of Tate with ℤ_p
via a tower of roots of unity. Use the integral supported
cycle class via Betti–étale comparison; see also separate
normalized characterization via tests.

`etAJ` is defined here on C_ℤ. For base changes (ℤ_p resp. ℚ_p map,
the latter changing coefficients) see `Kernels`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Cell

variable {k : Type} [Field k] [NumberField k] (X : SchFT k) (a : ℕ) (s : k →+* ℂ)
  (p : Nat.Primes)

variable {X a} in
/-- Geometric étale class supported on Z. -/
def etSupported (c : X.Cycles a) (Z : Closeds X.X) :
    (supp X Z).geomETZ (emb s) p (2*a) :=
  (supp X Z).geomBETZ (landsQ s) p (2*a) (supported s c Z)

/-- Cohomology twisted by a, in degree 2a−1. -/
def Et : EtSpace (Γ s) p :=
  geometricEt s (single X) a p (degree a)

def restrictEt (Z : Closeds X.X) :
    (Et X a s p).M →ₗ[ℤ_[p]] (Et (X.complSub Z) a s p).M :=
  geomETZpull (emb s) p (degree a) (inclOpen X Z)

variable {X a} in
/-- Étale lift of supported class. -/
def EtLift (c : X.Cycles a) (Z : Closeds X.X) (u : (Et (X.complSub Z) a s p).M) : Prop :=
  geomETZδ (emb s) p (inclOpen X Z) (next_degree a) u = etSupported s p c Z

/-- Formula for étale Abel–Jacobi. -/
structure EtLaw (f : nullCycles X a →ₗ[ℤ] (Et X a s p).H1) : Prop where
  inj {Z} : X.CodimGE a Z → Function.Injective (restrictEt X a s p Z)
  lift {x c Z} : Represents (X := X) (a := a) x c Z → ∃ u, EtLift s p c Z u
  eq {x c Z} (r : Represents x c Z) {u} (hu : EtLift s p c Z u) (y) :
    (Et X a s p).Sol (Et (X.complSub Z) a s p) (restrictEt X a s p Z) u y ↔ y = f x

variable {X a s p} in
lemma EtLaw.unique {f g} (hf : EtLaw X a s p f) (hg : EtLaw X a s p g) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c,Z,r⟩ := exists_represents X a x
  obtain ⟨u,h⟩ := hf.lift r
  exact (hg.eq r h _).mp ((hf.eq r h _).mpr rfl)

/-- Étale AJ (totalized). -/
def etAJ : nullCycles X a →ₗ[ℤ] (Et X a s p).H1 :=
  Classical.epsilon (EtLaw X a s p)

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
