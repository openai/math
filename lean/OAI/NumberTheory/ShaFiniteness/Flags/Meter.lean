module

public import OAI.NumberTheory.ShaFiniteness.Flags.Bits
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory
open scoped ENNReal

abbrev Vec := ℕ →₀ ℝ

def varianceBits (a : Vec) : ℝ := Real.log 2 * ∑ i ∈ a.support, (a i) ^ 2

def ones (S : Finset ℕ) : Vec := ∑ i ∈ S, Finsupp.single i (1 : ℝ)

/-- Syntax for chambers, evaluated in any meter. Includes the recoding gate. -/
@[ext] structure Chamber where
  gate : Gate
  vec : Vec

/-- Supported on addresses I. -/
structure Chamber.On (z : Chamber) (I : Set ℕ) : Prop where
  gate : z.gate.On I
  support : ↑z.vec.support ⊆ I

/-- Action on cut lattice L. -/
abbrev GateAction (L : Type*) [RankLat L] := Gate →* RIso L L

/-- Action on flags induced by action on cuts. -/
def gateAct {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate) : X → X :=
  push (ρ g)

structure Meter (X : Type*) [Flags X] where
  action : GateAction (Obj X)
  dial : Vec → X
  dial_zero : dial 0 = 0
  dial_dist_sq (a b) : dist (dial a) (dial b) ^ 2 = rate X * varianceBits (a - b)
  dial_law (a) : displ 0 (dial a) =
    ENNReal.ofReal (rate X) • gaussianReal 0 (varianceBits a).toNNReal
  pos (S T : Finset ℕ) (g : Gate) :
    (∀ x y, Agree S x y ↔ Agree T (g x) (g y)) →
      gateAct action g (dial (ones S)) = dial (ones T)
  neg (S T : Finset ℕ) (g : Gate) :
    (∀ x y, Agree (S : Set ℕ)ᶜ x y ↔ Agree (T : Set ℕ)ᶜ (g x) (g y)) →
      gateAct action g (dial (-ones S)) = dial (-ones T)

variable {α : Type*}

/-- A gate recoding presents the reading fiber partition as a coordinate partition. -/
def Presents (r : TapeBits → α) (g : Gate) (S : Finset ℕ) : Prop :=
  ∀ x y, Agree S x y ↔ r (g x) = r (g y)

/-- Syntax for the reading ray. Arbitrary if no such presentation. -/
def reading (r : TapeBits → α) : Chamber := by
  classical
  exact if h : ∃ g S, Presents r g S ∧
      ∀ I, DependsOn r I → Chamber.On ⟨g,ones S⟩ I then
    ⟨h.choose, ones h.choose_spec.choose⟩
  else ⟨1,0⟩

namespace Meter
variable {X : Type*} [Flags X] (m : Meter X)

abbrev act : Gate → X → X := gateAct m.action

def eval (z : Chamber) : X := m.act z.gate (m.dial z.vec)

/-- Reading flag of a balanced reading. -/
def read (r : TapeBits → α) : X := m.eval (reading r)

/-- The part of tensorization needed for the rare-bit bound. -/
def Tensor : Prop :=
  ∀ ⦃I J : Set ℕ⦄, Disjoint I J →
  ∀ ⦃x x' y y' : Chamber⦄, x.On I → x'.On I → y.On J → y'.On J →
    dist (cadd (m.eval x) (m.eval y)) (cadd (m.eval x') (m.eval y')) ^ 2 =
      dist (m.eval x) (m.eval x') ^ 2 + dist (m.eval y) (m.eval y') ^ 2

end Meter
end OAI.NumberTheory.ShaFiniteness
