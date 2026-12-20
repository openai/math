module
-- OAI.NumberTheory.EllipticRank: sparse legality.

public import OAI.NumberTheory.RankCircuits.Ramp.Boil

/-!
TV matching for Gibbs. Untagged.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

variable {P A : Obj.{0}} {G : Scale}
open HChannel

theorem appendUnit (K : HChannel P) (t : P ⟶ᵢ fixed Unit) :
    Relates G K (prod K (delta t)) := by
  refine ⟨0,by trop, ?_⟩
  standardize
  exact ⟨(Equiv.prodPUnit K.Out).symm, fun _ => le_of_eq (Prob.tv_self _)⟩

variable [Testable P] [Testable A] [HFinite P] [Nonempty P] [HFinite A] [Nonempty A]

theorem relates_plain
    (big : 1 ≺ G.v) (size : G.Mod (info A))
    (C D : P → A → ℝˢ) (lc : Legal C) (ld : Legal D) (e : HPerm A)
    (c : ∀ p, ∃ y, C p y ≤ 0)
    (d : ∀ p, ∃ y, D p y ≤ 0)
    (h : ∀ p y M, G.Mod M → min (C p y) (D p (e y)) ≤ M → G.Tiny (D p (e y) - C p y)) :
    Relates G (boil C) (boil D) := by
  obtain ⟨C,rfl⟩ := getArray lc
  obtain ⟨D,rfl⟩ := getArray ld
  have eq (C : P ⟶ᵢ A ⟶ᵢ ℝˢ) : boil (fun p y => C p y) = hot C := by standardize; rfl
  rw [eq,eq]
  let t : P ⟶ᵢ fixed Unit := ★(fun _ => ())
  let move : fixed Unit ⟶ᵢ HPerm A := ★(fun _ => e)
  refine (appendUnit _ t).trans ((relates_tagged big size C D t move c d ?_).trans
    (appendUnit _ t).symm)
  intro p y
  rw [show move (t p) = e by standardize; rfl]
  exact h p y

theorem relates_scale
    (big : 1 ≺ G.v) (size : G.Mod (info A))
    (C D : P → A → ℝˢ) (lc : Legal C) (ld : Legal D)
    (c : ∀ p, ∃ y, C p y = 0)
    (nn : ∀ p y, 0 ≤ C p y)
    (δ : ℝˢ) (small : G.Tiny δ)
    (k : ∀ p y, D p y = hexp δ * C p y) :
    Relates G (boil C) (boil D) := by
  refine relates_plain big size C D lc ld 1
    (fun p => let ⟨y,z⟩ := c p; ⟨y,z.le⟩)
    (fun p => let ⟨y,z⟩ := c p; ⟨y,by rw [k,z,mul_zero]⟩) ?_
  have low : δ+1 ≤ hexp δ := by standardize; exact Real.add_one_le_exp _
  have high : hexp δ - hexp δ * δ ≤ 1 := by
    standardize
    rw [show Real.exp δ - Real.exp δ * δ = Real.exp δ * (-δ+1) by ring]
    exact (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero])
  intro p y
  rw [show (1:HPerm A) y = y by standardize; rfl,k]
  intro M g h
  rw [← sub_one_mul]
  trop [nn p y]

end OAI.NumberTheory.RankCircuits.Ramp
