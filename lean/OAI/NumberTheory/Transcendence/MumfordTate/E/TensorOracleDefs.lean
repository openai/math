module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.OracleDefs
public import OAI.NumberTheory.Transcendence.Eff.TensorDefs

/-!
# Interface: orbit algorithm on tensor spaces

This interface isolates the passage from a source representation to an
output representation given by a tensor expression and linear processing,
following §E.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Effective Groups Matrix

section

variable {G n : Type} [Group G] [DecidableEq n] [Fintype n] [ERep n]
variable (ρ : G →* GL n ZHat)

/-- Solve the finite candidate problem in every tensor space. -/
def TensorOracle : ETask :=
  INPUT e : TensorExpr, OrbitOracle (e.eval.comp ρ)

/-- Solve the orbit problem in every tensor space. -/
def TensorExact : ETask :=
  INPUT e : TensorExpr, OrbitExact (e.eval.comp ρ)

end

class TensorToolkit : Prop where
  /-- Passage to an output representation along a rational matrix coefficient
  transformation from a tensor expression on the input representation. -/
  extract : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
    (m : Type) [DecidableEq m] [Fintype m] [ERep m]
    (G : Type) [Group G] (ρ : G →* GL n ZHat) (τ : G →* GL m ZHat),
    finData n ⟶ₑ finData m ⟶ₑ
    INPUT (e : TensorExpr) (A : Matrix n (e.idx m) ℚ) (B : Matrix (e.idx m) n ℚ),
      ALL (_ : Extract ρ (e.eval.comp τ) A B), TensorOracle τ ⟶ₑ TensorOracle ρ)
  rho : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
    (G : Type) [Group G] (ρ : G →* GL n ZHat),
    finData n ⟶ₑ rhoData ρ ⟶ₑ INPUT e : TensorExpr, rhoData (e.eval.comp ρ))
  exactOf : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
    (G : Type) [Group G] (ρ : G →* GL n ZHat),
    finData n ⟶ₑ rhoData ρ ⟶ₑ TensorOracle ρ ⟶ₑ TensorExact ρ)

end OAI.NumberTheory.Transcendence.MumfordTate.E
