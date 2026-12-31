module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting

/-!
# Wide and narrow lamps

A shade compares a wide lamp (scalar τ) with a narrow lamp (scalar 0).
This happens when we want to study a readout at a depth, but need a
wide eye looking further for tracking other measurements. We keep
costs (computed modulo τ) the same, so the same geometry may apply.

The **heart** comparison is by exact inclusion from the narrow side.
The **bench** comparison on wires goes the *other* way: reduction modulo
τ; natural on all active arrows.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp

open scoped Ac

/-- An inner scalar, compatible with whiskering, with kernel the deep cut on wires. -/
def Inner {B : Bench} (p : Lamp B) (a : Scalar p.C) : Prop :=
  p.Compatible a ∧ ∀ X, (a.app (p.eval X)).ker = p.deep (p.eval X)

structure Shade {B : Bench} (p q : Lamp B) where
  incl : AF q.C p.C
  reduce (X : B.N) : Mor (p.eval X) (incl (q.eval X))

namespace Shade

variable {B : Bench} {p q : Lamp B} (S : Shade p q)

structure Sound : Prop where
  wide : p.Good
  narrow : q.Good
  zero (X : q.C) : q.τ.app X = 0
  exact : S.incl.Exact
  length (X : q.C) : p.factor * len _ (S.incl X) = q.factor * len _ X
  kills (X : q.C) : p.τ.app (S.incl X) = 0
  epic (X : B.N) : (S.reduce X).Epic
  ker (X : B.N) : (S.reduce X).ker = p.deep _
  natural {X Y : B.N} (f : B.Arr X Y) :
    p.eye.map f ≫ₐ S.reduce Y = S.reduce X ≫ₐ S.incl.map (q.eye.map f)

/-- A narrow cut, seen by the wide lamp. -/
def lift {X} (u : q.Cut X) : p.Cut X := (S.reduce X).pull (S.incl.sub u)

/-- Wide cut reduces to the narrow one. It needn't contain the deep cut. -/
def Reduces {X} (U : p.Cut X) (u : q.Cut X) : Prop :=
  (S.reduce X).push U = S.incl.sub u

/-- Wide cut is the pullback of the narrow one. Or (when sound): reduces
and contains the deep cut. -/
def Matches {X} (U : p.Cut X) (u : q.Cut X) : Prop :=
  U = S.lift u

instance : Nonempty (Shade p q) := by
  let F : AF q.C p.C := {
    obj _ := 0, map := fun _ => 0
    map_aid := by simp [Mor.aid_zero]
    map_seq := by simp
    map_add := by simp
  }
  exact ⟨⟨F,fun _ => 0⟩⟩

end Shade
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp
