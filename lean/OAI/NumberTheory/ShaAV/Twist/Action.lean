module

public import OAI.NumberTheory.ShaFiniteness.Twist.Fixer

/-!
# Actions and twists

We use the ambient-field convention of the earlier Sha proof: all
automorphisms of ℂ over a subfield, and local field embeddings by
means of isomorphisms ℂ ≃ ℂ_p. We model twists by modifying the
Galois action on points. Only local solubility at finite places is
required here.

This file concerns an additive group `X` with action by the
automorphisms fixing `F`. We also use general actions in this setting
to state results about fields of definition once for twisted and
untwisted points.

Adapted from `ShaFiniteness.Twist`, `ShaFiniteness.Descent`.
-/

@[expose] public section
noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness

variable {F K : Amb} {X Y : Type*}

/-- Action of automorphisms of ℂ fixing `F`. -/
structure Action (F : Amb) (X : Type*) where
  act : fixer F → X → X
  act_one (x) : act 1 x = x
  act_mul (g h) (x) : act (g*h) x = act g (act h x)

namespace Action

variable (A : Action F X)

/-- Fixed by automorphisms fixing both F and K. -/
def Defined (K : Amb) (x : X) : Prop :=
  ∀ g : fixer F, Fixes g.val K → A.act g x = x

/-- The point has open stabilizer (smoothness in the sense of smooth representations). -/
def Smooth (x : X) : Prop :=
  ∃ K : Amb, NumberField K ∧ A.Defined K x

/-- Orbit over K. -/
def orbit (K : Amb) (x : X) : Set X :=
  {y | ∃ g : fixer F, Fixes g.val K ∧ A.act g x = y}

/-- Field of definition (when smooth), relative to F ⊔ K. -/
def field (K : Amb) (x : X) : Amb :=
  ⨅ (L : Amb) (_ : F ≤ L) (_ : K ≤ L) (_ : A.Defined L x), L

/-- Base change. -/
def rest (h : F ≤ K) : Action K X where
  act g := A.act ⟨g.val, fixer_le.mpr h g.property⟩
  act_one := A.act_one
  act_mul g i := A.act_mul ⟨_, fixer_le.mpr h g.property⟩ ⟨_, fixer_le.mpr h i.property⟩

end Action

/-- Additive group with action. -/
structure GAction (F : Amb) (X : Type*) [AddCommGroup X] extends Action F X where
  act_add (g) (x y) : act g (x + y) = act g x + act g y

variable [AddCommGroup X]

namespace GAction

variable (A : GAction F X)

/-- Base change. -/
def rest (h : F ≤ K) : GAction K X where
  toAction := A.toAction.rest h
  act_add _ := A.act_add _

/-- Action bundled as an additive homomorphism. -/
def actHom (g : fixer F) : X →+ X where
  toFun := A.act g
  map_zero' := add_left_cancel (show A.act g 0 + A.act g 0 = A.act g 0 + 0 by
    rw [← A.act_add, add_zero, add_zero])
  map_add' := A.act_add g

/-- Coboundary. -/
def boundary : X →+ (fixer F → X) where
  toFun x g := A.act g x - x
  map_zero' := funext fun g => by change A.actHom g 0 - 0 = 0; simp
  map_add' x y := funext fun g => by
    change A.act g (x+y) - (x+y) = A.act g x - x + (A.act g y - y)
    rw [A.act_add]
    abel

/-- All functions on the automorphism group modulo coboundaries. -/
abbrev Class := (fixer F → X) ⧸ A.boundary.range

def mkClass : (fixer F → X) →+ A.Class := QuotientAddGroup.mk' _

end GAction

/-- Twisted action, locally soluble at every finite place, with chosen centers. -/
structure Twist (A : GAction F X) extends Action F X where
  act_add_auto (g) (x y) : act g (x+y) = act g x + A.act g y
  smooth_zero : toAction.Smooth 0
  ctr {p : Nat.Primes} : Pad p → X
  cov {p} (e e' : Pad p) (g : fixer F) (h : ∀ z, ‖e' (g.val z)‖ = ‖e z‖) :
    act g (ctr e) = ctr e'
  defined_ctr {p} (e : Pad p) : toAction.Defined (padQ e) (ctr e)

namespace Twist

variable {A : GAction F X} (T : Twist A)

/-- Cocycle. -/
def coc (g : fixer F) : X := T.act g 0

def Killed (m : ℕ) : Prop := ∀ g, m • T.coc g = 0

/-- Class of cocycle modulo coboundaries. -/
def toClass : A.Class := A.mkClass T.coc

/-- Period of twist. -/
def period : ℕ := addOrderOf T.toClass

/-- Every finite set containing a twisted orbit has large cardinality. -/
def Hard (r : ℝ) : Prop :=
  ∀ (x : X) (S : Finset X), (∀ g, T.act g x ∈ S) → r ≤ S.card

end Twist

/-- There are twists of arbitrarily large period. -/
def GAction.Unbounded (A : GAction F X) : Prop :=
  ∀ n : ℕ, ∃ T : Twist A, n ≤ T.period

end SAV
