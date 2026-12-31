module

public import OAI.NumberTheory.Langlands.TFun.Ink
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.AF.AFPair

/-!
# Scopes

A realized wire system viewed through its full image category.
Objects are (literally) the original wires; arrows are (literally)
arbitrary morphisms in the realization. This is our arrow-level
model for §12.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open scoped Ac

structure Scope (C : Ac.{0}) [Tensor C] where
  D : Ac.{0}
  [abel : Abel D]
  [ten : Tensor D]
  [meas : Measured D]
  [tm : TensorMeasured D]
  F : TFun C D
  ink : F.Ink := F.ink
  match_ : ink = F.ink := by rfl

attribute [instance] Scope.abel Scope.ten Scope.meas Scope.tm

namespace Scope
variable {C : Ac.{0}} [Tensor C] (S : Scope C)

@[instance_reducible]
def cat := S.ink.cat S.match_
instance : Tensor S.cat := S.ink.tensor S.match_

/-- Enlargement to the arrow category. -/
@[instance_reducible]
def i : AF C S.cat where
  obj X := X
  map := S.F.map
  map_seq := S.F.map_seq
  map_add := S.F.map_add
  map_aid := S.F.map_aid

/-- Arrows. -/
abbrev A (X Y) := Mor (S.i X) (S.i Y)

variable {X X' Y Y' Z : C}

abbrev val (f : S.A X Y) : Mor (S.F X) (S.F Y) := f

theorem val_tensor (f : S.A X X') (g : S.A Y Y') :
    S.val (f ⊗ₐ g) = S.F.tm (S.val f) (S.val g) := by
  change S.ink.map (S.val f) (S.val g) = _
  rw [S.match_]
  rfl

/-- Strictness for tensors. -/
theorem i_tensor (f : Mor X X') (g : Mor Y Y') :
    S.i.map (f ⊗ₐ g) = S.i.map f ⊗ₐ S.i.map g := by
  change S.F.map _ = S.ink.map (S.F.map _) (S.F.map _)
  rw [S.match_]
  exact (S.F.tm_map ..).symm

theorem i_assoc (X Y Z : C) :
    S.i.iso (tAssoc X Y Z) = tAssoc (S.i X) (S.i Y) (S.i Z) := by
  apply IsoA.ext
  change S.F.map _ = (S.ink.assoc X Y Z).hom
  rw [S.match_]
  rfl

theorem i_braid (X Y : C) :
    S.i.iso (tBraid X Y) = tBraid (S.i X) (S.i Y) := by
  apply IsoA.ext
  change S.F.map _ = (S.ink.braid X Y).hom
  rw [S.match_]
  rfl

theorem i_left (X : C) :
    S.i.iso (tLUnit X) = tLUnit (S.i X) := by
  apply IsoA.ext
  change S.F.map _ = (S.ink.left X).hom
  rw [S.match_]
  rfl

theorem i_right (X : C) :
    S.i.iso (tRUnit X) = tRUnit (S.i X) := by
  apply IsoA.ext
  change S.F.map _ = (S.ink.right X).hom
  rw [S.match_]
  rfl

abbrev sys := S.F.wireSys
abbrev Cut := S.sys.pred
abbrev sub (p : S.Cut X) : Sb (S.F X) := p

def rank (f : S.A X Y) := (len S.D).rk (S.val f)
def push (f : S.A X Y) (p : S.Cut X) : S.Cut Y := (S.val f).push p
def pull (f : S.A X Y) (p : S.Cut Y) : S.Cut X := (S.val f).pull p

def graph (f : S.A X Y) : S.Cut (bip X Y) := S.F.graphSb (S.val f)

end Scope

end OAI.NumberTheory.Langlands.HeckeLFunctions
