module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.DatumAxioms

/-!
# Adjoint factor criteria, analytic retractions, and adapter pushforward

* SV3 equivalently tests *all* factors.
* Adapters work simultaneously with adjoint projections.
* The analytic structure in slice coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura

open Groups Matrix Exponential.Siegel Set
open scoped Matrix.Norms.Elementwise Topology

/-- The nontriviality axiom can be tested on all nontrivial adjoint direct factors. -/
def AllFactorsNontrivial : Prop :=
  ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {G : Subgroup (GL n ℂ)} {x : HMap n} (_ : QRed G) (_ : HodgeMap G x)
    {H : Subgroup (GL m ℂ)} (p : CentralProj G H) (_ : IsAdjointProjection p),
    NoTrivial G x ↔
    ∀ f : H →* GL m ℂ, IsDirectFactorProjection f → f.range ≠ ⊥ →
      ¬ (∀ s, extendGL f (p.push x s) = 1)

/-- Pushforward of a Siegel adapter along an adjoint projection, preserving its domain coordinates. -/
def PushforwardDatum : Prop :=
  ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {G : Subgroup (GL n ℂ)} {x : HMap n} {g : ℕ} (A : Adapter G x g)
    {H : Subgroup (GL m ℂ)} (p : CentralProj G H) (_ : IsAdjointProjection p),
    ∃ B : Adapter H (p.push x) g, B.H = A.H ∧ B.base = A.base ∧
      (∀ (t : loc A.D) (u : loc B.D), u.val = t.val →
        (B.ident u).val = p.push (A.ident t).val) ∧
      (∀ a ∈ G, ∀ b ∈ A.H, A.M.left.proj a = A.M.right.proj b →
        B.M.left.proj (p.proj a) = B.M.right.proj b)

/-- Each point of an adapter domain admits a local complex analytic retraction. -/
def LocalAnalyticRetraction : Prop :=
  ∀ {g : ℕ} {D : Loc g} {x}, x ∈ loc D →
    ∃ r : Mat g → Mat g, AnalyticAt ℂ r x ∧
      ∀ᶠ z in 𝓝 x, r z ∈ loc D ∧ (z ∈ loc D → r z = z)

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura
