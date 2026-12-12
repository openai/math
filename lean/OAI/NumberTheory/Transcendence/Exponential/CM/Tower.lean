module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Polar
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Defs
public import OAI.NumberTheory.Transcendence.Drive.RSys
public import OAI.NumberTheory.Transcendence.Exponential.CM.Torus
public import OAI.NumberTheory.Transcendence.Groups.Motion.Defs

/-!
# Division tower for a giant CM type

An abelian variety over a sufficiently large number field, realizing
the giant type, and a vertex whose adelic action is by division.
`GiantMotion`: desired asymptotic residual action property.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Matrix Module Groups Drive Peak AGp AlgebraicGeometry

section

variable {K : IntermediateField ℚ ℂ} [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
variable {A : AGp (Sp K)} (m : A.Mark (fiber K) n)

/-- Data witnessing the division action mod k. -/
structure DivisionGrid (hi : m.Integral) (V : Vertex K n) (k : ℕ) [NeZero k] where
  point : (n → ZMod k) → A.pt (bar K)
  cast (v : n → ℤ) : A.includeBar (point (fun i => v i)) = divide k (m.int hi v)
  gal (σ) (x) : point ((V.galMod k σ).val *ᵥ x) = A.galPt σ (point x)

/-- The action is by division. -/
def OnDivision (hi : m.Integral) (V : Vertex K n) : Prop :=
  ∀ k, ∀ [NeZero k], Nonempty (DivisionGrid m hi V k)

end

structure CMTower (G : GiantField) (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : Type) [Fintype n] [DecidableEq n] where
  contains : G.K ≤ K
  A : AGp (Sp K)
  av : A.AbVar
  m : A.Mark (fiber K) n
  integral : m.Integral
  b : Basis n ℚ G.K
  pure : G.giant.Pure m.J b
  r : G.K
  separates : Function.Injective (fun x : G.K →+* ℂ => x r)
  f : A.End
  rep : m.Rep m (f.d _) (dualAction b r)
  V : Vertex K n
  division : OnDivision m integral V

def GiantMotion : Prop :=
  ∀ (G : GiantField) (K : IntermediateField ℚ ℂ) [NumberField K] [Normal ℚ K]
    (n : Type) [Fintype n] [DecidableEq n] (t : CMTower G K n),
    Motion (CMTorus.torus t.b) Set.univ (t.V.sys Set.univ).T

end OAI.NumberTheory.Transcendence.Exponential
