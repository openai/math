module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Based
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Differential
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LatticeQ

/-!
# Conditions and conclusion for Jac realization

Given g from rational relative homology to Lie of a semiabelian
variety over ℂ, respecting weight, Hodge, and rational lattice,
realize its kernel by an algebraic map. Hodge condition here is
relative to a submodule P (intended: the first Hodge filtration).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jac

open AlgebraicGeometry CategoryTheory Cell Betti

variable {U X D : SchFT qbar} {d : D ⟶ U} {G : AGp (Sp ℂ)}

/-- All linear projections are in P. -/
def HodgeCondition (P : Submodule ℂ ((pair d).HB qfiber ℂ 1))
    (g : H1 d qfiber →ₗ[ℚ] G.Lie cfiber) : Prop :=
  ∀ ℓ : Module.Dual ℂ (G.Lie cfiber), ∃ c ∈ P,
    ∀ (x : H1 d qfiber) (xc : Module.Dual ℂ ((pair d).HB qfiber ℂ 1)),
      (∀ y, xc ((pair d).castB qfiber 1 ℚ ℂ y) = (x (pairB qfiber ℚ 1 d y) : ℂ)) →
        xc c = ℓ (g x)

/-- Weight ≤ -2 goes to toric part. -/
def WeightCondition (s : G.SemiData) (j : U ⟶ X)
    (g : H1 d qfiber →ₗ[ℚ] G.Lie cfiber) : Prop :=
  ∀ x, (pullH ℚ (j.an qfiber) 1).dualMap x = 0 →
    s.p.d cfiber (g ((πH ℚ (d.an qfiber) 1).dualMap x)) = 0

/-- Kernel realization by an algebraic map (and surjective pushforward
if the image contains rational lattice). -/
def IsRealized (g : H1 d qfiber →ₗ[ℚ] G.Lie cfiber) : Prop :=
  ∃ f : Based d G.zeroHom cfiber, f.IsAlg ∧ (∀ x, f.push x = 0 ↔ g x = 0) ∧
    (G.latticeQ cfiber ≤ LinearMap.range g → Function.Surjective f.push)

end OAI.NumberTheory.Transcendence.MixedTate.Jac
