module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Book
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Wing
import OAI.NumberTheory.Langlands.KeepsOpt

/-!
# Section rank for book capacity

Highlights a method hinge: when we use `Fabric.Cloud.integral_gap` via
`vane_integral`, we encounter the capacity of `x` (argument there of
the capacity), at `c`, in the primal degree (`book`). This lemma
identifies that number as the section rank. I.e. the very proof
of the positive vane estimate passes through a deficit expression,
and that passes literally (up to the equality here,
not itself invoked by the estimate) through double section rank (even at
`c` a critical width).

This file is to aid interpretation; not needed as new dependency.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.Valid] [B.R.Ambient]
  {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
  {A : T.Atlas} [A.Valid] [A.Unit]
  (r : Reed A) [r.M.R.Coherent] [r.e.Valid]
  [(duo T).Complete] [ActiveAPI] [GammaAPI]
  {X : B.R.N}

theorem rk_sec_book (w : NNReal) (z : (duo T).pred X) :
    rk (r.sec w z) = (r.book X).capacity z w := by
  rw [rk_sec]
  refine le_antisymm ?_ ?_
  · have k : (r.M.bundle X).KeepsOpt (Set.range r.M.cut) := r.e.regular.keepsOpt X
    have u : (r.M.bundle X).d ⊥ ≠ ⊥ := by
      change (r.M.bundle X).degree ⊥ ≠ ⊥
      rw [Degree.bot]
      exact EReal.coe_ne_bot _
    have b := (k.charged_mem k.bot ⟨z,rfl⟩ bot_le u [] (by simp [CutTilt.Uses]) w).2
    rw [CutTilt.charges_nil, add_zero] at b
    obtain ⟨y,hy⟩ := b
    have s : y ≤ z := r.e.cut_le_cut.mp (hy.le.trans (Cloud.le ..))
    rw [← EReal.coe_le_coe_iff, ← Cloud.reward]
    calc _ = (r.book X).reward w y := by rw [reward_cut,hy]
         _ ≤ _ := Degree.reward_le_capacity _ _ s
  · refine Degree.capacity_le _ fun y hy => ?_
    rw [reward_cut]
    exact Degree.reward_le_capacity _ _ (r.e.cut_le_cut.mpr hy)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
