module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Spec

/-!
# Local-lifting interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open J Groups Matrix Arith.Local Deep

variable {K : IntermediateField ℚ ℂ}
  {n : Type} [DecidableEq n] [Fintype n] {G : Model n}
  {p : Nat.Primes}

/-- A global lift at p. -/
structure GlobalLift (c : Cover G) (ρ : GK K →* GL n ℚ_[p])
    (r : GK K →* GL (Fin c.m) ℚ_[p]) : Prop where
  continuous : Continuous r
  mem (g : GK K) : r g ∈ c.H.pts ℚ_[p]
  projects (g : GK K) : c.q (r g) = ρ g

/-- Compatible inertia lifts at p. -/
structure Compatible (c : Cover G) (ρ : GK K →* GL n ℚ_[p])
    (s : ∀ ι : qbar →+* Qpbar p, localInertia K ι →* GL (Fin c.m) ℚ_[p]) : Prop where
  continuous ι : Continuous (s ι)
  mem ι g : s ι g ∈ c.H.pts ℚ_[p]
  projects (ι) (g : localInertia K ι) :
    c.q (s ι g) = ρ (resK K ι ⟨g, g.prop.2⟩)
  equivariant {ι ι' : qbar →+* Qpbar p}
      (h : GQp p) (σ : GK K) (x : GL (Fin c.m) ℚ_[p]) (hx : x ∈ c.H.pts ℚ_[p])
      (g : localInertia K ι) (g' : localInertia K ι') :
    (∀ y, h (ι y) = ι' ((σ : GQ) y)) →
    c.q x = ρ σ →
    h * (g : GQp p) * h⁻¹ = g' →
    x * s ι g * x⁻¹ = s ι' g'

def Matches (r : GK K →* GL n ℚ_[p])
    (s : ∀ ι : qbar →+* Qpbar p, localInertia K ι →* GL n ℚ_[p]) : Prop :=
  ∀ ι (g : localInertia K ι), r (resK K ι ⟨g, g.prop.2⟩) = s ι g

def AtAll (G : Model n) (B : Subalgebra ℚ_[p] (BD p))
    (ρ : GK K →* GL n ℚ_[p]) : Prop :=
  ∀ ι : qbar →+* Qpbar p,
    PeriodProperty (p := p) G B (fun g => ρ (resK K ι g))

def Potential (c : Cover G) (ρ : GK K →* GL n ℚ_[p]) : Prop :=
  ∀ r, GlobalLift c ρ r →
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      AtAll c.H (BS p) (r.comp (Subgroup.inclusion (GK_antitone h)))

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
