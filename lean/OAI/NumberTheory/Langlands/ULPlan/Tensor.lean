module

public import OAI.NumberTheory.Langlands.ULPlan.Map
public import OAI.NumberTheory.Langlands.Serre.Quo.TensorRightExact
public import OAI.CategoryTheory.Langlands.PiExact
public import OAI.NumberTheory.Langlands.FullSub.FullSubExact

/-!
# Tensor on a measured ultralimit

Assume tensor on input categories.
* The condition `P.full.MulClosed` says tensor preserves admissibility;
  `P.Seq` inherits tensor.
* The condition `P.Monoidal` then says tensor preserves weak isomorphisms;
  `P.cat` inherits tensor.
Unitless supported; use also `P.full.UnitClosed` to get the unit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open CategoryTheory.Langlands

open Filter
open scoped Ac ENNReal Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)

section

variable [∀ i, SemTensor (C i)] [P.full.MulClosed]

@[instance_reducible]
def evalST (i : I) : STFun P.Seq (C i) where
  toAF := P.eval i
  mul _ _ := IsoA.refl _
  mul_nat _ _ := by apply StrictTFun.mul_nat; rfl
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl

class Monoidal : Prop where
  keeps : P.negligible.Monoidal

variable [Serre.Available.{max u v}] [P.Monoidal]

omit [Serre.Available] in
theorem monoidal : P.negligible.Monoidal := Monoidal.keeps

instance : SemTensor P.cat :=
  P.quo.semTensor P.monoidal

/-- Quotient tensor functor, strict. -/
@[instance_reducible]
def qST : STFun P.Seq P.cat :=
  P.quo.stFun P.monoidal

instance [∀ i, TensorExact (C i)] : TensorExact P.cat :=
  P.quo.tensorExact P.monoidal

instance [∀ i, TensorRightExact (C i)] : TensorRightExact P.cat :=
  P.quo.tensorRightExact P.monoidal

end

section

variable [∀ i, Tensor (C i)] [P.full.MulClosed] [P.full.UnitClosed]

@[instance_reducible]
def evalT (i : I) : TFun P.Seq (C i) where
  toSTFun := P.evalST i
  unit := IsoA.refl _
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

variable [Serre.Available.{max u v}] [P.Monoidal]

instance : Tensor P.cat :=
  P.quo.tensor P.monoidal

/-- Quotient tensor functor, strict. -/
@[instance_reducible]
def qT : TFun P.Seq P.cat :=
  P.quo.tFun P.monoidal

end

/-! ## Raw maps and tensor -/

variable [Serre.Available.{max u v}]

section

variable [∀ i, SemTensor (C i)] [P.full.MulClosed] [P.Monoidal]
variable (X X' Y Y' Z : P.cat)

@[simp] theorem rep_tensor (i : I) :
    (X ⊗ₒ Y).rep i = X.rep i ⊗ₒ Y.rep i := rfl

theorem q_tensor {A A' B B' : P.Seq} (f : Mor A A') (g : Mor B B') :
    P.q.map (f ⊗ₐ g) = P.q.map f ⊗ₐ P.q.map g :=
  (P.quo.tensor_map P.monoidal f g).symm

theorem map_tensor (f : ∀ i, Mor (X.rep i) (X'.rep i)) (g : ∀ i, Mor (Y.rep i) (Y'.rep i)) :
    P.map (X ⊗ₒ Y) (X' ⊗ₒ Y') (fun i => f i ⊗ₐ g i) =
      P.map X X' f ⊗ₐ P.map Y Y' g :=
  P.q_tensor (P.raw X X' f) (P.raw Y Y' g)

theorem map_whiskerLeft (g : ∀ i, Mor (Y.rep i) (Y'.rep i)) :
    P.map (X ⊗ₒ Y) (X ⊗ₒ Y') (fun i => X.rep i ◁ₐ g i) =
      X ◁ₐ P.map Y Y' g :=
  P.map_tensor X X Y Y' (fun i => aid (X.rep i)) g

theorem map_whiskerRight (f : ∀ i, Mor (X.rep i) (X'.rep i)) :
    P.map (X ⊗ₒ Y) (X' ⊗ₒ Y) (fun i => f i ▷ₐ Y.rep i) =
      P.map X X' f ▷ₐ Y :=
  P.map_tensor X X' Y Y f (fun i => aid (Y.rep i))

theorem map_tAssoc_hom :
    P.map ((X ⊗ₒ Y) ⊗ₒ Z) (X ⊗ₒ (Y ⊗ₒ Z))
      (fun i => (tAssoc (X.rep i) (Y.rep i) (Z.rep i)).hom) = (tAssoc X Y Z).hom := rfl

theorem map_tAssoc_inv :
    P.map (X ⊗ₒ (Y ⊗ₒ Z)) ((X ⊗ₒ Y) ⊗ₒ Z)
      (fun i => (tAssoc (X.rep i) (Y.rep i) (Z.rep i)).inv) = (tAssoc X Y Z).inv := rfl

theorem map_tBraid_hom :
    P.map (X ⊗ₒ Y) (Y ⊗ₒ X)
      (fun i => (tBraid (X.rep i) (Y.rep i)).hom) = (tBraid X Y).hom := rfl

theorem map_tBraid_inv :
    P.map (Y ⊗ₒ X) (X ⊗ₒ Y)
      (fun i => (tBraid (X.rep i) (Y.rep i)).inv) = (tBraid X Y).inv := rfl

end

variable [∀ i, Tensor (C i)] [P.full.MulClosed] [P.full.UnitClosed] [P.Monoidal]
variable (X : P.cat)

@[simp] theorem rep_tUnit (i : I) : (tUnit P.cat).rep i = tUnit (C i) := rfl

theorem map_tLUnit_hom :
    P.map (tUnit P.cat ⊗ₒ X) X
      (fun i => (tLUnit (X.rep i)).hom) = (tLUnit X).hom := rfl

theorem map_tLUnit_inv :
    P.map X (tUnit P.cat ⊗ₒ X)
      (fun i => (tLUnit (X.rep i)).inv) = (tLUnit X).inv := rfl

theorem map_tRUnit_hom :
    P.map (X ⊗ₒ tUnit P.cat) X
      (fun i => (tRUnit (X.rep i)).hom) = (tRUnit X).hom := rfl

theorem map_tRUnit_inv :
    P.map X (X ⊗ₒ tUnit P.cat)
      (fun i => (tRUnit (X.rep i)).inv) = (tRUnit X).inv := rfl

end OAI.NumberTheory.Langlands.ULPlan
