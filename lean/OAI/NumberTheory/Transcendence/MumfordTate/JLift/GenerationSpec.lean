module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameHT

/-!
# Inertia generation upstairs

Paper 1, `thm:J-lift`. Given a lift of the representation to the maximal
cover with local labelled data, show generation by inertia above p of the
integral point group at p. We require downstairs `GeneratedAt` (for
integral layers) and `RB` in degree two (for residual generation).
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Arith.Local Filter Matrix

class GenerationLift : Prop where
  generation {n : Type} [DecidableEq n] [Fintype n] {G : Model n}
      {μ : Cochar n qbar} {c : Cover G} {μ' : Cochar (Fin c.m) qbar}
      (gen : Generating G μ) (maximal : c.IsMaximal μ) (lift : c.IsLift μ μ') (N : ℕ) :
    ∃ L : ℕ, ∀ᶠ (p : Nat.Primes) in cofinite,
      ∀ {K : IntermediateField ℚ ℂ} (ρ : GK K →* GL n ZHat) (ρ' : GK K →* GL (Fin c.m) ℤ_[p]),
        GeneratedAt c ρ p → RB G ρ p 2 →
        (∀ g, ρ' g ∈ c.H.pts ℤ_[p] ∧ c.q (ρ' g) = localRep ρ p g) →
        (∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι) →
        (∀ ι : qbar →+* Qpbar p, Tame.Labelled c.H μ' N L ι
          (fun g => GeneralLinearGroup.map PadicInt.Coe.ringHom (ρ' (resK K ι g)))) →
        closure (((globalInertia K p).map ρ') : Set _) = c.H.pts ℤ_[p]

end OAI.NumberTheory.Transcendence.MumfordTate.J
