module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Pass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Mount a passive alphabet rack on an arithmetic

The passive cuts have rank-one neutral registers; cuts embed into
clear cuts of the register, functorially under gates and fresh cylinders.

* `Mount S R`, `Mount.Valid`: arithmetic in emitter orientation
* `MountOp S R`, `MountOp.Valid`: arithmetic in primal orientation
  (passive cuts represented order-reversingly on the arithmetic side).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections

structure Mount (S : Static) (R : Arith) where
  r : Regs finiteKit.groupoid R
  trait {A : Alphabet} : S.Cut A → (r.tile A).Cut

structure MountOp (S : Static) (R : Arith) where
  r : Regs finiteKit.groupoid R
  trait {A : Alphabet} : S.Cut A → (r.tile A).Cut

variable {S : Static} {R : Arith}

structure Mount.Valid (M : Mount S R) : Prop where
  top {A} : M.trait (⊤ : S.Cut A) = ⊤
  bot {A} : M.trait (⊥ : S.Cut A) = ⊥
  sup {A} (x y : S.Cut A) : M.trait (x ⊔ y) = M.trait x ⊔ M.trait y
  inf {A} (x y : S.Cut A) : M.trait (x ⊓ y) = M.trait x ⊓ M.trait y
  rk_trait {A} (x : S.Cut A) : rk (M.trait x) = rk x
  clear {A} (x : S.Cut A) : (M.r.tile A).Clear (M.trait x)
  push {A B} (p : Port A B) (x) : M.trait (S.push p x) = M.r.pass p (M.trait x)

structure MountOp.Valid (M : MountOp S R) : Prop where
  top {A} : M.trait (⊤ : S.Cut A) = ⊥
  bot {A} : M.trait (⊥ : S.Cut A) = ⊤
  sup {A} (x y : S.Cut A) : M.trait (x ⊔ y) = M.trait x ⊓ M.trait y
  inf {A} (x y : S.Cut A) : M.trait (x ⊓ y) = M.trait x ⊔ M.trait y
  rk_trait {A} (x : S.Cut A) : rk (M.trait x) = 1 - rk x
  clear {A} (x : S.Cut A) : (M.r.tile A).Clear (M.trait x)
  push {A B} (p : Port A B) (x) : M.trait (S.push p x) = M.r.pass p (M.trait x)

namespace Mount.Valid

variable {M : Mount S R} (h : M.Valid)

/-- Static embedding. -/
def hom (A : Alphabet) : RankHom (S.Cut A) (M.r.tile A).Cut where
  toFun := M.trait
  map_top' := h.top
  map_bot' := h.bot
  map_sup' := h.sup
  map_inf' := h.inf
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by rw [one_mul]; exact h.rk_trait x

@[simp] theorem hom_scale (A : Alphabet) : (h.hom A).scale = 1 := rfl

@[simp] theorem hom_apply {A : Alphabet} (x : S.Cut A) :
    h.hom A x = M.trait x := rfl

end Mount.Valid

end OAI.NumberTheory.Langlands.GaloisReciprocity
