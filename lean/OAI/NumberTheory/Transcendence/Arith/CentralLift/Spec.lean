module

public import OAI.NumberTheory.Transcendence.Arith.Local.Defs

/-!
# Global lifting for central covers

Suppose `μ_N, i ⊂ K`. Consider a continuous representation of the absolute
Galois group and a central extension (σ-compact, finite kernel of exponent
dividing N). Suppose it admits equivariant continuous local lifts on inertia,
almost all trivial.

Then it has a continuous global lift. Moreover it can be chosen matching
all the prescribed local lifts on restriction to inertias for L, a fixed
finite extension of K depending only on K and N.

This file is a proof-independent spec. Qualitative existence throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CentralLift

open Local Filter

variable {K : IntermediateField ℚ ℂ} {G H : Type} [Group G] [Group H]

abbrev Report (K : IntermediateField ℚ ℂ) (G : Type) [Group G] :=
  ∀ {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p), localInertia K ι →* G

structure Compatible [TopologicalSpace G] (q : G →* H) (ρ : GK K →* H) (s : Report K G) :
    Prop where
  continuous {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : Continuous (s ι)
  projects {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (g : localInertia K ι) :
    q (s ι g) = ρ (resK K ι ⟨g, g.prop.2⟩)
  equivariant {p : ℕ} [Fact p.Prime] {ι ι' : qbar →+* Qpbar p}
      (h : GQp p) (σ : GK K) (x : G) (g : localInertia K ι) (g' : localInertia K ι') :
    (∀ y, h (ι y) = ι' ((σ : GQ) y)) →
    q x = ρ σ →
    h * (g : GQp p) * h⁻¹ = g' →
    x * s ι g * x⁻¹ = s ι' g'
  almost : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : qbar →+* Qpbar p), ∀ g, s ι g = 1

/-- The matching property of L; quantifies over all the groups and representations. -/
def Works (K L : IntermediateField ℚ ℂ) (N : ℕ) : Prop :=
  ∀ {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [T2Space G] [T2Space H] [SigmaCompactSpace G]
    (q : G →* H) (ρ : GK K →* H),
    Continuous q → Continuous ρ → Finite q.ker → q.ker ≤ Subgroup.center G →
    (∀ x ∈ q.ker, x ^ N = 1) → ρ.range ≤ q.range →
    ∀ s : Report K G, Compatible q ρ s →
    ∃ r : GK K →* G, Continuous r ∧ (∀ σ, q (r σ) = ρ σ) ∧
      ∀ {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (g : localInertia K ι),
        (g : GQp p) ∈ localGal L ι → r (resK K ι ⟨g, g.prop.2⟩) = s ι g

def Ready (K : IntermediateField ℚ ℂ) (N : ℕ) : Prop :=
  Complex.I ∈ K ∧ ∀ x : ℂ, x ^ N = 1 → x ∈ K

lemma Ready.mono {N : ℕ} {L : IntermediateField ℚ ℂ} (h : Ready K N) (hle : K ≤ L) :
    Ready L N :=
  ⟨hle h.1, fun x hx => hle (h.2 x hx)⟩

class Theory : Prop where
  exists_ready (K : IntermediateField ℚ ℂ) [NumberField K] (N : ℕ) (hN : 0 < N) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ Ready L N
  exists_works (K : IntermediateField ℚ ℂ) [NumberField K] (N : ℕ)
      (hN : 0 < N) (hK : Ready K N) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ Works K L N

end OAI.NumberTheory.Transcendence.Arith.CentralLift
