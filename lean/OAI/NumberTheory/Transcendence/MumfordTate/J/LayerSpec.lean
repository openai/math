module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.ResidualBase
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.DepthBasic

/-!
# Openness and principal layers in Paper 1 §J

Interface for two conclusions:

* openness in GL over each ℤ_p relative to the group G; moreover, computation
  of the limiting slope dimension of that integral point group.
* exact inertia generation `GeneratedAt` on all sufficiently large primes with
  computable threshold; assuming the residual and density statements, and labeled
  Hodge–Tate data.

We explicitly return a degree for the bounded-degree density test needed.
The effective data for this step are very modest: just the equations and
finite presentation of the cocharacter over qbar.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Effective

variable {n : Type} [DecidableEq n] [Fintype n]

structure LayerResult (G : Model n) (μ : Cochar n qbar) (d deg b : ℕ) : Prop where
  local_result {K : IntermediateField ℚ ℂ} {ρ : GK K →* GL n ZHat}
    (rep : IsRep G ρ) (ht : HT G μ ρ) (p : Nat.Primes) :
    slopeDim p (G.group ℤ_[p]) = d ∧
    slopeDim p (localRep ρ p).range = d ∧ OpenAt G ρ p
  inertia_result {K : IntermediateField ℚ ℂ} {ρ : GK K →* GL n ZHat}
    {p : Nat.Primes} {c : Cover G}
    (large : b < p.val)
    (rep : IsRep G ρ) (ht : HTLarge G μ ρ p)
    (res : ResidualPlus c ρ p) (rb : RB G ρ p deg) :
    GeneratedAt c ρ p

class LayerAlgorithm : Prop where
  can : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT (G : Model n) (μ : Cochar n qbar),
      ALL (_ : Generating G μ),
        FIND t : ℕ × ℕ × ℕ, LayerResult G μ t.1 t.2.1 t.2.2)

end OAI.NumberTheory.Transcendence.MumfordTate.J
