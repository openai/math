module

public import OAI.NumberTheory.Langlands.Format
public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.ActionA.Internal
public import OAI.NumberTheory.Langlands.Calibration.Defs
public import OAI.NumberTheory.Langlands.IsCharge

/-!
# Pairing engine

Single faster component, in which probes are required to have compatible
laws against all external coefficients. See P4 `pair:system` and `pair:fast`.
The ultraproduct of such engines is meant to receive a station. We use
`Theta` over the component explicit box wire, only on the seed.

A `Spark` may come through a further envelope; it suffices
to have a price-exact display with a movement (not necessarily
a module functor) into a complete, locally calibrated price.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open ActionA Calibration


/-- One fast priced system with external action and observation at the box.
No explicit wires or generation required. -/
structure Engine (A : Ac.{0}) [Tensor A] (s : Format) where
  cat : TriCat.{0}
  price : Price cat
  coeff : Ac.{0}
  [abel : Abel coeff]
  [measured : Measured coeff]
  action : ActionA cat.ac A
  coeffAction : ActionA coeff A
  screen : Screen s cat coeff
  boxData : action.ModData coeffAction (screen.view s.box)
  seed : cat.ac
  one : coeff

attribute [instance] Engine.abel Engine.measured

variable {A : Ac.{0}} [Tensor A] {s : Format}

namespace Engine
variable (e : Engine A s)

abbrev box := e.screen.view s.box
abbrev w := e.action.left e.seed
abbrev real := e.coeffAction.left e.one


/-- Comparison span on `X`. -/
structure Theta (X : A) where
  src : e.coeff
  left : Mor src (e.real X)
  right : Mor src (e.box e.seed)

section
variable {e} {X : A}

abbrev Theta.forward (f : Mor (e.real X) (e.box e.seed)) : e.Theta X :=
  ⟨_, aid _, f⟩

def Theta.inWire (t : e.Theta X) (a : A) :
    Mor (e.coeffAction t.src a) (e.real (X ⊗ₒ a)) :=
  e.coeffAction.map t.left (aid a) ≫ₐ (e.coeffAction.assoc e.one X a).hom

def Theta.inBox (t : e.Theta X) (a : A) :
    Mor (e.coeffAction t.src a) (e.box (e.w a)) :=
  e.coeffAction.map t.right (aid a) ≫ₐ (e.boxData.move e.seed a).hom

end

/-- Criteria local to the fast component. -/
structure Good [Abel A] [Measured A] : Prop where
  projects : e.screen.Projects e.price
  length : len e.coeff e.one = 1
  coherent : e.action.Coherent
  coeffCoh : e.coeffAction.Coherent
  exact (a : A) : TriCat.Exact (e.action.right a).untri
  real : e.coeffAction.IsRealizable

end Engine

/-- Input to an engine: charge with narrow probe.
Not the same as `Lab.Chart.Quotes`, where differences and scaling are allowed. -/
structure Spark [Abel A] [Measured A] {C : TriCat.{0}}
    (S : ActionA C.ac A) (P : Price C) (χ : C → ℝ) : Prop where
  charge : IsCharge χ
  bound : Bound P χ 4
  probe : ∃ v, Probe S v ∧ Bound P v 4 ∧
    Supported P v (-3/5) (3/5) ∧
    ∀ X, P.Icc (-1/5) (1/5) X → χ X = v X

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
