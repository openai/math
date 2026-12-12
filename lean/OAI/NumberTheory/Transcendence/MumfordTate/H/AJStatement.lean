module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJEtTarget
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJKernels
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJContinuous
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge


@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Cell

variable {k : Type} [Field k] (X : SchFT k) (a : ℕ) (s : k →+* ℂ)

/-- Betti in degree 2a−1 and the a-th Hodge filtration step. -/
def Arch : ArchSpace where
  M := (single X).HB (Sp.pt s) ℤ (degree a)
  D := (single X).HB (Sp.pt s) ℂ (degree a)
  j := ((single X).castB (Sp.pt s) (degree a) ℤ ℂ).toAddMonoidHom
  F := (single X).F s (degree a) a

/-- Intermediate Jacobian. -/
abbrev Jacobian := (Arch X a s).J

def restrictArch (Z : Closeds X.X) :
    (Arch X a s).D →ₗ[ℂ] (Arch (X.complSub Z) a s).D :=
  pullB (Sp.pt s) ℂ (degree a) (inclOpen X Z)

/-- Hodge Abel–Jacobi formula (integral lift minus Hodge lift). -/
structure ArchLaw (f : nullCycles X a →ₗ[ℤ] Jacobian X a s) : Prop where
  inj {Z} : X.CodimGE a Z → Function.Injective (restrictArch X a s Z)
  eq {x c Z} (r : Represents x c Z) {u} (hu : BettiLift s c Z u) (z) :
    (Arch X a s).Sol (Arch (X.complSub Z) a s) (restrictArch X a s Z) u z ↔ z = f x

variable {X a s} in
lemma ArchLaw.unique (h : ClassClaims X a s) {f g}
    (hf : ArchLaw X a s f) (hg : ArchLaw X a s g) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c,Z,r⟩ := exists_represents X a x
  obtain ⟨_,hu⟩ := h.lift _ _ _ r
  exact (hg.eq r hu _).mp ((hf.eq r hu _).mpr rfl)

/-- Abel–Jacobi (totalized). -/
def archAJ : nullCycles X a →ₗ[ℤ] Jacobian X a s :=
  Classical.epsilon (ArchLaw X a s)

variable [NumberField k]

/-- All claims at s, with common kernel K. -/
structure AtEmbedding (K : Submodule ℤ (nullCycles X a)) : Prop where
  cycle : ClassClaims X a s
  arch : ArchLaw X a s (archAJ X a s)
  etale (p : Nat.Primes) : EtLaw X a s p (etAJ X a s p)
  coefficients (p : Nat.Primes) : (Et X a s p).Nice
  arch_claims : ArchClaims K (archAJ X a s)
  etale_claims (p : Nat.Primes) : (Et X a s p).Claims K (etAJ X a s p)

def Statement : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (X : SchFT k) [Smooth X.π] [IsProjective X.π] (a : ℕ) (_ : 1 ≤ a),
    ∃ K : Submodule ℤ (nullCycles X a),
      QuotientClaims K ∧ ∀ s : k →+* ℂ, AtEmbedding X a s K

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
