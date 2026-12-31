module

public import OAI.Tactic.FiniteModel.Ground.GroundingBack

/-!
# Lifting along child-to-parent maps

`Lift` lets higher rules request columns pulled back through expansion.
Typically computed by lookup of several fields together.
-/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Ground
open SIMD

def Lift (n : Nat) (p : Col 32) {w} (x y : Col w) : Prop :=
  ∀ i j, (p j).toNat = i → i < n → x i = y j

namespace Lift

variable (n : Nat) (p : Col 32)

theorem gather (w : Nat) (x : Col w) : Lift n p x (Col.lookup w 32 n x p) := by
  rintro _ j rfl h
  rw [Col.lookup, Col.get, ite_eq_left h]

theorem left (w k : Nat) (x : Col w) (z : Col k) (y)
    (h : Lift n p (Col.app w k x z) y) :
    Lift n p x (Col.extract (w+k) k w y) := by
  intro i j e hi
  rw [Col.extract, ← h i j e hi, Col.app, BitVec.extractLsb'_append_eq_left]

theorem right (w k : Nat) (x : Col w) (z : Col k) (y)
    (h : Lift n p (Col.app w k x z) y) :
    Lift n p z (Col.extract (w+k) 0 k y) := by
  intro i j e hi
  rw [Col.extract, ← h i j e hi, Col.app, BitVec.extractLsb'_append_eq_right]

end Lift

def LiftBase (n : Nat) (p : Col 32) (x y : Base) : Prop :=
  ∀ i j, (p j).toNat = i → i < n →
    x.lot i = y.lot j ∧ (x.arg i).toNat = (y.arg j).toNat

theorem liftBase (n : Nat) (p : Col 32) (w) (l l' : Col 32) (a a' : Col w)
    (hl : Lift n p l l') (ha : Lift n p a a') :
    LiftBase n p ⟨l,w,a⟩ ⟨l',w,a'⟩ :=
  fun i j h hi => ⟨hl i j h hi, congrArg BitVec.toNat (ha i j h hi)⟩

end OAI.Tactic.FiniteModel.Ground
