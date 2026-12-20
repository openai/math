module
public import Mathlib.Data.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Irreducible
public import Mathlib.Data.Prod.Lex

/-!
# Classical projective geometry over the complex field

We work directly on points, retaining normalized homogeneous coordinates.
This file contains the lightweight core only.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV

/-- First nonzero coordinate is 1. -/
def PV.Normalized {ι : Type} [LinearOrder ι] (u : ι → ℂ) : Prop :=
  ∃ i, u i = 1 ∧ ∀ j < i, u j = 0

/-- Classical projective algebraic set over ℂ (not assumed irreducible). -/
structure PV where
  pts : Type
  ι : Type
  [fin : Fintype ι]
  [ord : LinearOrder ι]
  coord : pts → ι → ℂ
  coord_injective : Function.Injective coord
  normalized : ∀ x, PV.Normalized (coord x)
  cut : ∀ {u}, PV.Normalized u →
    (∀ (d : ℕ) (P : MvPolynomial ι ℂ), P.IsHomogeneous d →
      (∀ x, P.eval (coord x) = 0) → P.eval u = 0) →
    ∃ x, coord x = u

namespace PV

attribute [instance] fin ord

instance : CoeSort PV Type := ⟨pts⟩

variable (X Y : PV)

def lead (x : X) : X.ι :=
  (X.normalized x).choose

abbrev var (i : X.ι) (x : X) : ℂ := X.coord x i

/-- Evaluate on normalized coordinates. -/
def ev : MvPolynomial X.ι ℂ →ₐ[ℂ] (X → ℂ) :=
  AlgHom.pi fun x => MvPolynomial.aeval (X.coord x)

/-- Homogeneous polynomials as functions on normalized coordinates. -/
def forms (d : ℕ) : Submodule ℂ (X → ℂ) :=
  (MvPolynomial.homogeneousSubmodule X.ι ℂ d).map X.ev.toLinearMap

/-- Ideal of the punctured cone. -/
def I : Ideal (MvPolynomial X.ι ℂ) :=
  ⨅ x : X, ⨅ c : ℂ, RingHom.ker (MvPolynomial.eval (c • X.coord x))

/-- Zariski topology; not an instance. Product topology is not Zariski. -/
@[implicit_reducible] def top : TopologicalSpace X :=
  TopologicalSpace.generateFrom {s | ∃ d f, f ∈ X.forms d ∧ s = Function.support f}

protected abbrev nhds (x : X) : Filter X := @_root_.nhds _ X.top x

protected abbrev IsClosed (s : Set X) : Prop := @_root_.IsClosed _ X.top s

protected abbrev IsOpen (s : Set X) : Prop := @_root_.IsOpen _ X.top s

protected abbrev Dense (s : Set X) : Prop := @_root_.Dense _ X.top s

protected abbrev closure (s : Set X) : Set X := @_root_.closure _ X.top s

abbrev Irred : Prop := @_root_.IrreducibleSpace _ X.top

/-- Regularity of a scalar function at a point. -/
def RegAt (x : X) (f : X → ℂ) : Prop :=
  ∃ d g, g ∈ X.forms d ∧ g x ≠ 0 ∧ g * f ∈ X.forms d

/-- Regularity of a map. -/
def Reg (f : X → Y) : Prop :=
  ∀ x, ∃ (d : ℕ) (g : X → ℂ), g x ≠ 0 ∧ ∀ i, g * (Y.var i ∘ f) ∈ X.forms d

end PV

end SAV
