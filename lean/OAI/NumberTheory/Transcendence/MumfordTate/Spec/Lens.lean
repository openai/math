module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-!
# Systems for Mumford–Tate and monodromy comparison

Here systems carry just the Hodge and étale slots. The base is ℂ: we impose
no requirement from the P slot of the system.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Groups Matrix

variable {R : Type} [CommRing R]

/-- Galois slots indexed by automorphisms of ℂ over the embedded base. -/
def GalAt (s : R →+* ℂ) : Subgroup GalC where
  carrier := {σ | ∀ x, σ (s x) = s x}
  one_mem' _ := rfl
  mul_mem' := by
    intro σ τ h k x
    change σ (τ _) = _
    rw [k, h]
  inv_mem' := by
    intro σ h x
    apply σ.injective
    change σ (σ.symm _) = _
    rw [σ.apply_symm_apply, h]

theorem mem_galAt {s : R →+* ℂ} {σ : GalC} :
    σ ∈ GalAt s ↔ ∀ x, σ (s x) = s x := .rfl

/-- Slots. -/
inductive LI (s : R →+* ℂ) where
  | hod (t : HT)
  | et (p : Nat.Primes) (g : GalAt s)

/-- Lens for comparison. -/
abbrev Lens (s : R →+* ℂ) := RSys ⊤ (LI s)

variable {s : R →+* ℂ} {n : Type} [DecidableEq n] [Fintype n]


/-- Algebraic monodromy. -/
def Mono (X : Lens s n) (p : Nat.Primes) : Subgroup (GL n ℂ) :=
  zSubgroupClosure (Set.range (fun g => X.T (.et p g)))

/-- Mumford–Tate inside connected monodromy. -/
def Contained (X : Lens s n) : Prop :=
  ∀ p : Nat.Primes, X.mt LI.hod ≤ zIdentityComponent (Mono X p)

/-- Mumford–Tate equals connected monodromy. -/
def Compared (X : Lens s n) : Prop :=
  ∀ p : Nat.Primes, X.mt LI.hod = zIdentityComponent (Mono X p)

/-- Every invariant subspace has invariant complement. -/
def Semisimple {I : Type*} {L : Type*} [Field L] (f : I → GL n L) : Prop :=
  ∀ U : Submodule L (n → L), (∀ i, MatStable (f i).val U) →
    ∃ V, IsCompl U V ∧ ∀ i, MatStable (f i).val V

/-- Semisimplicity over ℂ. -/
def EtSemisimple (X : Lens s n) : Prop :=
  ∀ p : Nat.Primes, Semisimple (fun g => X.T (.et p g))

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
