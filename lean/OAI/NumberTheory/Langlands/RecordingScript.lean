module

public import OAI.NumberTheory.Langlands.Recording.Desk
public import OAI.CategoryTheory.Langlands.AllLast
public import OAI.NumberTheory.Langlands.Backstage.Lift.BackstageCuts
public import Mathlib.Basic.Real.Basic

/-! # Desk given by active pair layers

This file concerns the P4 width obstruction's algebraic data only.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

variable {C M : Ac} [Tensor C] {W : Backstage C M}
variable {I L S : Type}

namespace Backstage

open Equiv

variable [Finite I] [Finite S]

/-- Lift a piece, with the given position active (peeled last). -/
@[instance_reducible]
def pieceLift (X : C) {Y : I → C} (D : ∀ i, W.Lift (Y i)) (i : I) :
    W.Lift (X ⊗ₒ tAll Y) :=
  ((D i).pad (X ⊗ₒ tRest Y i)).move (tLastWith X Y i).symm

/-- Lift the sum of pieces with right position j active. -/
@[instance_reducible]
def blockLift (X : S → C) (p : S → Perm I) {Y : I → C} (D : ∀ i, W.Lift (Y i)) (j : I) :
    W.Lift (bipro fun s => X s ⊗ₒ tAll Y) :=
  Lift.sum fun s => pieceLift (X s) D ((p s).symm j)

end Backstage

namespace Recording

structure Script (W : Backstage C M) (I L : Type) where
  left : I → C
  right : M
  page : ∀ i, Layers (W.act (left i) right) L

namespace Script

variable (T : Script W I L)

open Equiv

/-- Realize pages as sheets. -/
@[instance_reducible]
def desk : Desk C I L where
  left := T.left
  right := W.see T.right
  sheet i := ((T.page i).map W.see).move (W.over _ _)

def Ready [Abel M] [Finite L] [LinearOrder L] := ∀ i, (T.page i).Valid

lemma ready_desk [Abel C] [Abel M] [Finite L] [LinearOrder L]
    (h : T.Ready) (hw : W.Good) :
    T.desk.Ready :=
  fun i => (Layers.link_move _ _).valid ((h i).map hw.see_exact)

abbrev cells (l : I → L) (i : I) : W.Lift (T.desk.cell l i) :=
  W.plain ((T.page i).obj (l i))

variable [Finite I] [Finite S]

abbrev stage (X : S → C) (p : S → Perm I) (j : I) (l : I → L) :
    W.Lift (T.desk.block X l) :=
  Backstage.blockLift X p (T.cells l) j

def back (j : I) : C :=
  tAll T.left ⊗ₒ tRest (fun _ => W.see T.right) j

variable [LinearOrder I] [Finite L] [LinearOrder L] [Abel C] [Abel M]

/-- For each active position and each answer, the induced cut lifts;
totals over answers preserve every additive invariant. -/
structure Reading (X : S → C) (p : S → Perm I) (j : I) where
  cut (l : I → L) : Sb (bipro X) → Sb (T.stage X p j l).obj
  mono l : Monotone (cut l)
  bot l : cut l ⊥ = ⊥
  top l : cut l ⊤ = ⊤
  realizes l U : (T.stage X p j l).cut (cut l U) = T.desk.cut p l U
  total (d : M → ℝ)
    (hd : ∀ {U V Z} {i : Mor U V} {q : Mor V Z}, ShortExactA i q → d V = d U + d Z)
    (U : Sb (bipro X)) [Fintype (I → L)] :
    ∑ l, d (cut l U).obj = d (W.act (U.obj ⊗ₒ T.back j) T.right)

end Script

/-- Algebraic reading step for width; does not involve parity or costs. -/
class CanRead : Prop where
  reading : ∀ {C M : Ac.{0}} [Tensor C] [Abel C] [TensorExact C] [Abel M] {W : Backstage C M},
    W.Good →
    ∀ {I L S : Type} [Finite I] [LinearOrder I] [Finite L] [LinearOrder L] [Finite S]
      (T : Script W I L), T.Ready →
      ∀ (X : S → C) (p : S → Equiv.Perm I) (j : I), Nonempty (T.Reading X p j)

end Recording
end OAI.NumberTheory.Langlands
