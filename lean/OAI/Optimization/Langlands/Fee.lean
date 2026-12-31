module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Fees

A normalized Lipschitz cost surrogate, cheap on the bottom and top.
Used to control trimming through metric error. The main example is
the infimal convolution of scaled cost with rank distance.
-/

@[expose] public section
noncomputable section
namespace OAI.Optimization.Langlands

open NumberTheory.Langlands

structure Fee (L : Type*) [Lattice L] [BoundedOrder L] [Ranked L] where
  toFun : L → ℝ
  nonneg (x) : 0 ≤ toFun x
  submod (x y) : toFun (x ⊔ y) + toFun (x ⊓ y) ≤ toFun x + toFun y
  lip (x y) : toFun x ≤ toFun y + rdist x y
  bot : toFun ⊥ = 0
  top : toFun ⊤ = 0

namespace Fee

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]

instance : CoeFun (Fee L) (fun _ ↦ L → ℝ) := ⟨toFun⟩

attribute [simp] bot top

variable (f : Fee L)

lemma abs_sub_le (x y) : |f x - f y| ≤ rdist x y := by
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add, add_comm]
  · exact f.lip x y
  · rw [rdist_comm]; exact f.lip y x

lemma lipschitzWith [MetricSpace L] [RankMetric L] : LipschitzWith 1 f := by
  apply LipschitzWith.of_dist_le_mul
  simpa only [Real.dist_eq, dist_eq_rdist, NNReal.coe_one, one_mul] using f.abs_sub_le

lemma le_rk (h : rk (⊥ : L) = 0) (x : L) : f x ≤ rk x := by
  simpa [rdist_eq, h] using f.lip x ⊥

lemma sup_le (x y) : f (x ⊔ y) ≤ f x + f y :=
  (le_add_of_nonneg_right (f.nonneg _)).trans (f.submod ..)

lemma inf_le (x y) : f (x ⊓ y) ≤ f x + f y :=
  (le_add_of_nonneg_left (f.nonneg _)).trans (f.submod ..)

lemma sup_eq_zero {x y} (hx : f x = 0) (hy : f y = 0) : f (x ⊔ y) = 0 :=
  le_antisymm (by simpa [hx, hy] using f.sup_le x y) (f.nonneg _)

lemma inf_eq_zero {x y} (hx : f x = 0) (hy : f y = 0) : f (x ⊓ y) = 0 :=
  le_antisymm (by simpa [hx, hy] using f.inf_le x y) (f.nonneg _)

end Fee
end OAI.Optimization.Langlands
