module

public import OAI.NumberTheory.Transcendence.Arith.CentralLift.Spec
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Patching condition for inertia characters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CentralLift

open Filter Topology Local

variable {K : IntermediateField ℚ ℂ}

structure Patchable {A : Type} [Group A] (s : Report K A) : Prop where
  local_ext {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    ∃ t : localGal K ι →* A, (∀ᶠ g in 𝓝 1, t g = 1) ∧
      ∀ g : localInertia K ι, t ⟨g,g.prop.2⟩ = s ι g
  equivariant {p : ℕ} [Fact p.Prime] {ι ι' : qbar →+* Qpbar p}
      (h : GQp p) (σ : GK K) (g : localInertia K ι) (g' : localInertia K ι') :
    (∀ y, h (ι y) = ι' ((σ : GQ) y)) →
    h * (g : GQp p) * h⁻¹ = g' →
    s ι g = s ι' g'
  almost : ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) g, s ι g = 1

def Patch (K L : IntermediateField ℚ ℂ) (N : ℕ) : Prop :=
  ∀ (m : ℕ), m ∣ N →
    ∀ s : Report K (rootsOfUnity m qbar), Patchable s →
      ∃ t : GK K →* rootsOfUnity m qbar, (∀ᶠ g in 𝓝 1, t g = 1) ∧
        ∀ {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (g : localInertia K ι),
          (g : GQp p) ∈ localGal L ι →
          t (resK K ι ⟨g,g.prop.2⟩) = s ι g

end OAI.NumberTheory.Transcendence.Arith.CentralLift
