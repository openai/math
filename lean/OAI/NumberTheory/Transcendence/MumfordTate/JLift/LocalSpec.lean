module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.LocalDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GeoSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameHT

/-!
# Local lifting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open J Groups Matrix Arith.Local Deep

variable {K : IntermediateField ℚ ℂ}
  {n : Type} [DecidableEq n] [Fintype n] {G : Model n}
  {p : Nat.Primes}

def GoodLift (c : Cover G) (μ' : Cochar (Fin c.m) qbar) (ρ : GK K →* GL n ℚ_[p])
    (N L : ℕ) : Prop :=
  (∀ σ, ρ σ ∈ c.star ℚ_[p]) →
  ∃ s, Compatible c ρ s ∧
    ∀ r, GlobalLift c ρ r → Matches r s →
      AtAll c.H (BC p) r ∧
      ∀ ι : qbar →+* Qpbar p,
        Tame.Labelled c.H μ' N L ι (fun g => r (resK K ι g))

structure LocalGood (c : Cover G) (μ' : Cochar (Fin c.m) qbar)
    (ρ : GK K →* GL n ZHat) : Prop where
  potential (p : Nat.Primes) : Potential c ((rationalize p).comp (localRep ρ p))
  large : ∃ N, ∀ L, ∀ᶠ p : Nat.Primes in Filter.cofinite,
    GoodLift c μ' ((rationalize p).comp (localRep ρ p)) N L

def LocalTheorem : Prop :=
  ∀ {F : IntermediateField ℚ ℂ} [NumberField F]
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys F n}
    {ρ : GK F →* GL n ZHat} {G : Model n} {μ z}
    {c : Cover G} {μ' : Cochar (Fin c.m) qbar},
    TameSetup X ρ G μ z → ACGood X → c.Good →
    G.Reduced → c.H.Reduced → c.IsLift μ μ' →
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (h₀ : F ≤ K₀),
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (h : K₀ ≤ K),
        LocalGood c μ'
          (ρ.comp (Subgroup.inclusion (GK_antitone (h₀.trans h))))

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
