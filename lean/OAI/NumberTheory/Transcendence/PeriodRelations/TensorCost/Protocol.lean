module

public import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Modular
public import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Rotation

/-!
# A criterion for the modular price inequality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

variable {X : Type} [Fintype X] [AddCommGroup X]

/-- Sufficient data to deduce the modular price inequality for an indicator
Y of a subgroup on X, with a desired lower-bound rate w / tile, to
tolerance ε.

The protocol has an array of tiles I, each with its own re-siting by an
isometry, and a kernel taking the array of tiles with contents Y to a
resource of guaranteed value val (Ready at val in Flat.Upgrade, i.e.
upgradable to a robust target).

There must be a witness for low amplification of energy-small errors:
a factorization of the kernel through separation kernel queries
(queries summing over sets meeting each coset of the support subgroup at
most once), then a matrix of low ℓ¹ mass.
-/
structure Protocol (L : Layout Plane X) (Y : X → ℂ) (w ε : ℝ) where
  I : Type
  [fin : Fintype I]
  [deq : DecidableEq I]
  [ne : Nonempty I]
  pos : I → Plane → Plane
  place i : Isometry (pos i)
  A : Reso
  val : ℝ
  ready : A.Ready val (ε * Fintype.card I)
  k : (I → X) × A.X → ℂ
  int p : ∃ z : ℤ, k p = (z : ℂ)
  paid : FTP ((Layout.pi fun i => L.map (pos i)).prod A.L) k
    (val - Fintype.card I * (w - ε))
  send (y) : ∑ x, tpi (fun _ => Y) x * k (x, y) = A.T y
  B : Type
  [fB : Fintype B]
  j : (I → X) × B → ℂ
  binary p : j p = 0 ∨ j p = 1
  sep {x x' b} : j (x, b) ≠ 0 → j (x', b) ≠ 0 → (∀ i, Y (x i - x' i) ≠ 0) → x = x'
  m : B × A.X → ℂ
  factor (x y) : k (x, y) = ∑ b, j (x, b) * m (b, y)
  small : ∑ y, ∑ b, ‖m (b, y)‖ ≤ (2 : ℝ) ^ (ε * Fintype.card I)

attribute [instance] Protocol.fin Protocol.deq Protocol.ne Protocol.fB

def Sound : Prop :=
  ∀ {X : Type} [Fintype X] [AddCommGroup X]
    (L : Layout Plane X) (S : Finset Plane) (Y : X → ℂ) (w : ℝ)
    (_ : Spin.Shift L) (_ : L.supp ⊆ S)
    (H : AddSubgroup X) (_ : ∀ x, Y x = if x ∈ H then 1 else 0),
    (∀ ε : ℝ, 0 < ε → Nonempty (Protocol L Y w ε)) →
      Modular L S Y w

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost
