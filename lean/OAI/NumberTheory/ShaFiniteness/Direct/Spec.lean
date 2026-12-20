module

public import OAI.NumberTheory.ShaFiniteness.FS.Spec
public import OAI.NumberTheory.ShaFiniteness.Direct.Ortho
public import OAI.NumberTheory.ShaFiniteness.Direct.Mix
public import OAI.NumberTheory.ShaFiniteness.Op.Block

/-!
# Blocks from spectator action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.SpecAction

open OAI.NumberTheory.RankCircuits NSA Op Stage Obj OAI.NumberTheory.HeckeWeil.AR

variable {S : NSA.Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
  [NumberField K] {C : Stage} {V : C.Obj}
  {n : ℕˢ} {act : Op S K G → (V ⟶ₒ V)} (h : SpecAction n act)
  {ι : Type} (b : S ⟶ᵢ fixed ι)

include h

lemma ortho : Ortho (fun i => act (block b i)) where
  sq i := by rw [← h.mul (rat_block ..) (rat_block ..), block_idem]
  mul hij := by
    classical
    rw [← h.mul (rat_block ..) (rat_block ..), block_mul, ite_eq_right hij, h.zero]

variable [Fits S n] [Fintype ι]

lemma sum_block : ∑ i, act (block b i) = 1 := by
  rw [← h.sum (fun _ _ => rat_block ..), Op.sum_block, h.one]

variable [C.Full]

def blocks : Blocks V.Cut ι :=
  (h.ortho b).blocks (h.sum_block b)

lemma blocks_block (i : ι) :
    (h.blocks b).block i = (act (block b i)).range := rfl

lemma blocks_split (U) :
    (h.blocks b).Split U ↔ ∀ i, (act (block b i)).Stable U :=
  (h.ortho b).blocks_split _ U


lemma blocks_mask (s : Set ι) :
    (h.blocks b).mask s = (act (Op.blocks b s)).range := by
  classical
  rw [← s.coe_toFinset, blocks, Ortho.blocks_mask,
    ← h.sum (fun _ _ => rat_block ..), finset_sum_block]

variable {ι' : Type} [Fintype ι']

lemma blocks_coarsen (f : ι → ι') :
    (h.blocks b).coarsen f = h.blocks (★(fun x => f (b x)) : S ⟶ᵢ fixed ι') := by
  apply Blocks.ext
  funext i
  change (h.blocks b).mask {j | f j = i} = _
  rw [blocks_mask, blocks_block]
  congr 2
  standardize; rfl

variable [FlagTheory.{1}]

lemma cut_blocks_flag (s : ι → ℝ) (t : ℝ) :
    cut ((h.blocks b).flag s) t = (act (Op.blocks b {i | t ≤ s i})).range := by
  rw [Blocks.cut_flag, blocks_mask]

end OAI.NumberTheory.ShaFiniteness.SpecAction
