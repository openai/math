module
public import OAI.NumberTheory.ShaFiniteness.Op.Block
public import OAI.NumberTheory.ShaFiniteness.FS.BAction
public import OAI.NumberTheory.ShaFiniteness.FS.RankOp

/-!
# Spectator blocks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.BAction
open Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits NSA

set_option synthInstance.maxSize 4096

variable {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)
variable {ι : Type} (b : D.S ⟶ᵢ fixed ι)

abbrev block (i : ι) : V ⟶ₒ V := P.vert (Op.block b i)

theorem block_ortho : Ortho (P.block b) where
  sq i := by
    unfold block
    rw [← P.vert_mul (Op.rat_block ..) (Op.rat_block ..),Op.block_idem]
  mul {i j} h := by
    classical
    unfold block
    rw [← P.vert_mul (Op.rat_block ..) (Op.rat_block ..),Op.block_mul,ite_eq_right h,P.vert_zero]

theorem sum_block [Fintype ι] : ∑ i, P.block b i = 1 := by
  unfold block vert
  rw [← P.act_sum _ (fun i _ => D.rat_lift (Op.rat_block ..)),
    ← map_sum, Op.sum_block, map_one, act_one]

end OAI.NumberTheory.ShaFiniteness.BAction

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {ι : Type} (b : S ⟶ᵢ fixed ι)

theorem rank_blocks (s : Finset ι) :
    (blocks b ↑s : Op S K G).rank = ∑ i ∈ s, (block b i : Op S K G).rank := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Finset.sum_empty]
    have h : blocks b ∅ * (blocks b ∅ : Op S K G) = 0 := by simp
    have := mask_rank_add _ _ h
    change (blocks b ∅ + (blocks b ∅ : Op S K G)).rank = (blocks b ∅ : Op S K G).rank +
      (blocks b ∅ : Op S K G).rank at this
    simpa using this
  | @insert i s h ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,
      blocks_union _ (by simpa), blocks_singleton, Finset.sum_insert h, ← ih]
    have hp : block b i * (blocks b ↑s : Op S K G) = 0 := by
      rw [block_mul_blocks,ite_eq_right (by simpa)]
    exact mask_rank_add _ _ hp

theorem sum_rank_block [Fintype ι] [Nonempty S] :
    ∑ i, (block b i : Op S K G).rank = 1 := by
  rw [← rank_blocks, Finset.coe_univ, blocks_univ, rank_one]

end OAI.NumberTheory.ShaFiniteness.Op
