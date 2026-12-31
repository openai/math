module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Voucher
public import OAI.NumberTheory.Langlands.AG.GD.FF

/-!
# The rim of an exchange

The exceptional stamp cuts out (topologically) the second limb.
The first limb is the closure away from this stamp. Both admit
calibration after transition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Tower
open _root_.CategoryTheory AG Space
variable {k : Type} [Field k] {A : Type} [Preorder A]
variable (Y : Node.Tower k A)

structure Limb where
  tower : Node.Tower k A
  inc (a) : (tower.obj a).Map (Y.obj a)
  strict (a) : (inc a).Strict
  square {a b} (h : a ≤ b) :
    ((inc b).trans (Y.step h)).Agrees ((tower.step h).trans (inc a))
  closed (a) : ClosedImm (inc a).f
  ff (a) : (inc a).map.FF
  reduced (a) : Reduced (tower.obj a).space

variable [ChowBM k] [Biv (Space k)] [ChowCharge k]

def Rim (e : ∀ a, EStamp (Y.obj a).gd) :=
  (∀ a, Charted (Y.obj a).space ∧ (Y.obj a).gd.Airy ∧ Flat (Y.obj a).gd.src) ∧
  (∀ ⦃a b⦄ (h : a ≤ b), ptMap (Y.step h).f ⁻¹' (e a).supp = (e b).supp) ∧
  (∃ s : Y.Limb, s.tower.Warm ∧
    ∀ a, Set.range (ptMap (s.inc a).f) = closure (e a).suppᶜ) ∧
  ∃ q : Y.Limb, q.tower.Warm ∧ ∀ a, Set.range (ptMap (q.inc a).f) = (e a).supp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Tower
